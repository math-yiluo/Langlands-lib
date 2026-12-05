import Langlands.AbelianScheme.RegularModel.ClosedFibreGenusBoundsStatement
import Langlands.AbelianScheme.RegularModel.ClosedFibreGenusUpper
import Langlands.AbelianScheme.RegularModel.CurveGeometricGenusComponentsProof
import Langlands.AbelianScheme.RegularModel.ModelComponentIntersections
import Langlands.AbelianScheme.RegularModel.NumericalTypeGenusInequality
import Langlands.AbelianScheme.RegularModel.PointedNumericalComponent
import Langlands.AlgebraicGeometry.GeometricallyReducedImage
import Langlands.AlgebraicGeometry.Morphisms.FiniteCoproduct
import Langlands.AlgebraicGeometry.NoetherianValuativeCriterion
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! # The genus inequalities and their equality case on the special fibre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TopologicalSpace IsLocalRing
open scoped BigOperators AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

private theorem image_mem_irreducibleComponents_of_homeomorph
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B)
    {Z : Set A} (hz : Z ∈ irreducibleComponents A) : e '' Z ∈ irreducibleComponents B := by
  rw [← e.preimage_symm]
  obtain ⟨z, hz'⟩ := hz.1.nonempty
  exact preimage_mem_irreducibleComponents hz e.symm.isOpenEmbedding
    ⟨z, hz', ⟨e z, e.symm_apply_apply z⟩⟩

private def irreducibleComponentsEquivOfHomeomorph
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    ↥(irreducibleComponents A) ≃ ↥(irreducibleComponents B) where
  toFun Z := ⟨e '' Z.1, image_mem_irreducibleComponents_of_homeomorph e Z.2⟩
  invFun Z := ⟨e.symm '' Z.1, image_mem_irreducibleComponents_of_homeomorph e.symm Z.2⟩
  left_inv Z := Subtype.ext (by simp [Set.image_image])
  right_inv Z := Subtype.ext (by simp [Set.image_image])

section Components

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (x : X ⟶ Spec (.of R))

local notation "k" => ResidueField R
local notation "Y" => modelClosedFibre x
local notation "p" => modelClosedFibreHom x
local notation "Z" => Scheme.IdealSheafData.subscheme (Scheme.nilradical Y)
local notation "r" => Scheme.IdealSheafData.subschemeι (Scheme.nilradical Y) ≫ p

private theorem modelComponent_regularPoint_over_constants [IsProper x] (s : ModelComponentIndex x)
    (hs : modelComponentConstantDegree x s = 1)
    (t : Spec (.of k) ⟶ modelComponent x s) (ht : t ≫ modelComponentHom x s = 𝟙 _)
    (hreg : IsRegularLocalRing ((modelComponent x s).presheaf.stalk (t (closedPoint k)))) :
    let C := modelComponent x s
    let : Field Γ(C, ⊤) := (isField_modelComponent_globalSections x s).toField
    ∃ t' : Spec Γ(C, ⊤) ⟶ C, t' ≫ C.toSpecΓ = 𝟙 _ ∧
      IsRegularLocalRing (C.presheaf.stalk (t' (closedPoint Γ(C, ⊤)))) := by
  let C := modelComponent x s
  let p' := modelComponentHom x s
  let A := Γ(C, ⊤)
  let : Field A := (isField_modelComponent_globalSections x s).toField
  let : Algebra k A := p'.ΓAlgebra
  have hd : Module.finrank k A = 1 := hs
  let : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ p'.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)
  let a := p'.steinFactorizationBase
  let : IsIso a := by unfold a Scheme.Hom.steinFactorizationBase; infer_instance
  have he : C.toSpecΓ ≫ a = p' := Scheme.toSpecΓ_steinFactorizationBase p'
  refine ⟨a ≫ t, ?_, ?_⟩
  · apply (cancel_mono a).mp
    rw [Category.assoc, Category.assoc, he, ht, Category.comp_id, Category.id_comp]
  · change IsRegularLocalRing (C.presheaf.stalk (t (a (closedPoint A))))
    rw [Subsingleton.elim (a (closedPoint A)) (closedPoint k)]
    exact hreg

private theorem modelClosedFibre_geometricallyReduced_of_smooth_components [IsProper x] [IsReduced Y]
    (D : RegularModelNumericalData x) (hS : ∀ j, Smooth (modelComponentHom x (D.components j))) :
    GeometricallyReduced p := by
  let C (j : Fin D.type.n) := modelComponent x (D.components j)
  let f (j : Fin D.type.n) : C j ⟶ Y := (modelComponentIdeal x (D.components j)).subschemeι
  let a : (∐ C) ⟶ Y := Sigma.desc f
  let : IsProper a := by
    apply Langlands.AlgebraicGeometry.FiniteCoproduct.isProper_sigmaDesc
    intro j
    exact inferInstanceAs (IsProper ((modelComponentIdeal x (D.components j)).subschemeι))
  let : Surjective a := ⟨fun y ↦ by
    obtain ⟨W, hW, hy⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {y} isIrreducible_singleton
    let j := D.components.symm ⟨W, hW⟩
    obtain ⟨z, hz⟩ : y ∈ Set.range (f j) := by
      change y ∈ Set.range ((modelComponentIdeal x (D.components j)).subschemeι)
      rw [modelComponentIdeal, Langlands.AlgebraicGeometry.ReducedSubscheme.range_subschemeι_vanishingIdeal]
      simp only [j, Equiv.apply_symm_apply]
      exact hy (Set.mem_singleton y)
    exact ⟨Sigma.ι C j z, by change (Sigma.ι C j ≫ a) z = y; simpa [a] using hz⟩⟩
  let : IsSchemeTheoreticallyDominant a := IsSchemeTheoreticallyDominant.of_isDominant a
  have : LocallyOfFinitePresentation (a ≫ p) :=
    Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing
      (a ≫ p)
  let : Smooth (a ≫ p) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]
    intro z _
    obtain ⟨j, w, rfl⟩ := (sigmaOpenCover C).exists_eq z
    have hcomp : Sigma.ι C j ≫ a ≫ p = f j ≫ p :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (Sigma.ι_comp_desc f j))
    have hj : Smooth (Sigma.ι C j ≫ a ≫ p) := hcomp ▸ hS j
    have h1 : (Sigma.ι C j ≫ a ≫ p).smoothLocus = ⊤ := Scheme.Hom.smoothLocus_eq_top_iff.mpr hj
    have h2 : Sigma.ι C j ⁻¹ᵁ (a ≫ p).smoothLocus = ⊤ :=
      (Scheme.Hom.preimage_smoothLocus_eq _ _).trans h1
    have hw : w ∈ Sigma.ι C j ⁻¹ᵁ (a ≫ p).smoothLocus := h2 ▸ trivial
    exact hw
  exact Langlands.SchemeImageGeometry.geometricallyReduced_of_schematicallyDominant a p

private theorem curveGeometricGenus_congr {F : Type u} [Field F] {C : Scheme.{u}}
    {p₁ q₁ : C ⟶ Spec (.of F)} [IsProper p₁] [IsProper q₁] (h : p₁ = q₁) :
    curveGeometricGenus p₁ = curveGeometricGenus q₁ := by
  subst q₁
  rfl

private theorem curveGeometricGenus_reducedClosedFibre_eq_sum
    (hGeom : CurveGeometricGenusComponentsStatement.{u}) [IsProper x]
    (D : RegularModelNumericalData x) (hD : ∀ j, topologicalKrullDim (modelComponent x (D.components j)) = 1) :
    let : IsProper r := inferInstanceAs (IsProper ((Y).nilradical.subschemeι ≫ p))
    curveGeometricGenus r = ∑ j : Fin D.type.n, curveGeometricGenus (modelComponentHom x (D.components j)) := by
  intro _
  let c (j : Fin D.type.n) := modelComponent x (D.components j)
  let g (j : Fin D.type.n) : c j ⟶ Y := (modelComponentIdeal x (D.components j)).subschemeι
  let : ∀ j, IsIntegral (c j) := fun j ↦ isIntegral_modelComponent x (D.components j)
  let f (j : Fin D.type.n) : c j ⟶ Z := (g j).liftNilradical
  let : IsProper r := inferInstanceAs (IsProper ((Y).nilradical.subschemeι ≫ p))
  let e := D.components.trans
    (irreducibleComponentsEquivOfHomeomorph (nilradicalSubschemeHomeomorph Y).symm)
  have hf (j : Fin D.type.n) : IsClosedImmersion (f j) := by
    let : IsClosedImmersion (f j ≫ (Y).nilradical.subschemeι) := by simp [f, g]; infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion (f j) (Y).nilradical.subschemeι
  have hR (j : Fin D.type.n) : Set.range (f j) = (e j).1 := by
    let a := nilradicalSubschemeHomeomorph Y
    apply a.injective.image_injective
    have he : a '' (e j).1 = (D.components j).1 := by
      change a '' (a.symm '' (D.components j).1) = _
      rw [Set.image_image]
      simp
    rw [he, ← Set.range_comp]
    change Set.range (f j ≫ (Y).nilradical.subschemeι) = _
    rw [Scheme.Hom.liftNilradical_subschemeι]
    exact Langlands.AlgebraicGeometry.ReducedSubscheme.range_subschemeι_vanishingIdeal _
  rw [hGeom.1 k Z r D.type.n e c f hf (fun j ↦ inferInstance) hD hR]
  apply Finset.sum_congr rfl
  intro j _
  apply curveGeometricGenus_congr
  change f j ≫ (Y).nilradical.subschemeι ≫ p = g j ≫ p
  rw [← Category.assoc, Scheme.Hom.liftNilradical_subschemeι]

end Components

/-- The two genus inequalities follow from the reduced Euler formula and the
componentwise geometric-genus comparison. If both are sharp, the closed
fibre and each reduced component have the required geometric regularity. -/
theorem regularModelClosedFibreGenusBounds_of_componentComparisons
    (hGeom : CurveGeometricGenusComponentsStatement.{u}) :
    RegularModelClosedFibreGenusBoundsStatement.{u} := by
  intro R K _ _ _ _ _ _ C X c x i hc hmodel hpoint D hgen hmin
  classical
  let k := ResidueField R
  let Y := modelClosedFibre x
  let p := modelClosedFibreHom x
  let Z := Y.nilradical.subscheme
  let r := Y.nilradical.subschemeι ≫ p
  let : IsProper x := hmodel.2.1
  let : IsProper r := inferInstanceAs (IsProper (Y.nilradical.subschemeι ≫ p))
  let : Z.Over (Spec (.of k)) := ⟨r⟩
  let h := Scheme.arithmeticGenus k Z
  let V := Fin D.type.n
  let E (j : V) := modelComponent x (D.components j)
  let a (j : V) := modelComponentHom x (D.components j)
  let A (j : V) := Γ(E j, ⊤)
  let : ∀ j, IsIntegral (E j) := fun j ↦ isIntegral_modelComponent x (D.components j)
  let : ∀ j, IsProper (a j) := fun j ↦ inferInstanceAs (IsProper (modelComponentHom x (D.components j)))
  let : ∀ j, Field (A j) := fun j ↦ (isField_modelComponent_globalSections x (D.components j)).toField
  let : ∀ j, Algebra k (A j) := fun j ↦ (a j).ΓAlgebra
  let q (j : V) := curveGeometricGenus (a j)
  let H (j : V) := modelComponentH1Dimension x (D.components j)
  let P (j : V) := Algebra.IsSeparable k (A j)
  let regularPoint (j : V) := ∃ z : Spec (A j) ⟶ E j, z ≫ (E j).toSpecΓ = 𝟙 _ ∧
    IsRegularLocalRing ((E j).presheaf.stalk (z (closedPoint (A j))))
  have hD (j : V) : topologicalKrullDim (E j) = 1 :=
    topologicalKrullDim_modelComponent c x i hc hmodel (D.components j)
  have hcomparison (j : V) :
      q j ≤ H j ∧ (¬P j → 0 < H j → q j < H j) ∧
        (q j = H j → P j → regularPoint j → Smooth (a j)) :=
    hGeom.2 k (E j) (a j) (hD j)
  have hH (j : V) :
      (H j : ℤ) = D.type.constantDegree j * (D.type.componentGenus j : ℤ) := by
    change (modelComponentH1Dimension x (D.components j) : ℤ) = _
    rw [← D.componentGenus_eq, Nat.cast_mul, Int.toNat_of_nonneg (D.type.constantDegree_pos j).le, mul_comm]
  obtain ⟨s, hms, hws, t, ht, htreg⟩ :=
    exists_regular_rationalPoint_multiplicity_one_component c x i hmodel hpoint
  let j₀ := D.components.symm s
  have hm₀ : D.type.multiplicity j₀ = 1 := by
    have h := D.multiplicity_eq j₀
    rw [show D.components j₀ = s from D.components.apply_symm_apply _, hms] at h
    have hn : (D.type.multiplicity j₀).toNat = 1 := ENat.natCast_inj.mp h.symm
    exact (Int.toNat_of_nonneg (D.type.multiplicity_pos j₀).le).symm.trans (by rw [hn]; rfl)
  have hw₀ : D.type.constantDegree j₀ = 1 := by rw [D.constantDegree_eq, D.components.apply_symm_apply, hws]; rfl
  obtain ⟨hform, hupper, hmul⟩ := numericalData_reducedClosedFibre_genus c x i hc hmodel D hgen hmin j₀ hm₀ hpoint
  obtain ⟨hY, hZ, hconn⟩ := regularProperModel_closedFibre_dim_and_connected c x i hc hmodel
  have hsum : curveGeometricGenus r = ∑ j : V, q j := curveGeometricGenus_reducedClosedFibre_eq_sum x hGeom D hD
  have hq (j : V) : (q j : ℤ) ≤ D.type.constantDegree j * (D.type.componentGenus j : ℤ) :=
    (by exact_mod_cast (hcomparison j).1 : (q j : ℤ) ≤ (H j : ℤ)).trans_eq (hH j)
  obtain ⟨hlower, hsharp⟩ := D.type.reducedGenus_ge_and_eq j₀ hw₀ q hq (h : ℤ) hform
  have hlower' : D.type.topologicalGenus + curveGeometricGenus r ≤ h := by
    rw [hsum]
    exact_mod_cast hlower
  change topologicalKrullDim Y = 1 ∧ topologicalKrullDim Z = 1 ∧ GeometricallyConnected p ∧
    h ≤ c.genus ∧ D.type.topologicalGenus + curveGeometricGenus r ≤ h ∧
    (h = c.genus → D.type.topologicalGenus + curveGeometricGenus r = h →
      GeometricallyReduced p ∧ ∀ j : V, Smooth (a j))
  refine ⟨hY, hZ, hconn, hupper, hlower', ?_⟩
  intro hg htop
  have hm := hmul hg
  rw [hsum] at htop
  have hsh := hsharp (by exact_mod_cast htop)
  have hqeq (j : V) : q j = H j := by
    have hj := (hsh j).1.trans (hH j).symm
    exact_mod_cast hj
  have hOne (j : V) (hj : D.type.constantDegree j = 1) : P j := by
    have hdim : Module.finrank k (A j) = 1 := by
      rw [D.constantDegree_eq] at hj
      exact_mod_cast hj
    let e := AlgEquiv.ofBijective (Algebra.ofId k (A j))
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdim)
    exact Algebra.IsSeparable.of_algHom (F := k) (f := e.symm.toAlgHom)
  have hdegree (j : V) (hj : ¬P j) : 1 < D.type.constantDegree j := by
    have hpos := D.type.constantDegree_pos j
    have hne : D.type.constantDegree j ≠ 1 := fun h ↦ hj (hOne j h)
    omega
  have hzero (j : V) (hj : ¬P j) : D.type.componentGenus j = 0 := by
    by_contra hn
    have hpos : 0 < H j := by
      change 0 < modelComponentH1Dimension x (D.components j)
      rw [← D.componentGenus_eq]
      exact Nat.mul_pos (Nat.pos_of_ne_zero hn)
        (by have := D.type.constantDegree_pos j; omega)
    exact ((hcomparison j).2.1 hj hpos).ne (hqeq j)
  have hmeet (j l : V) (hl : l ∈ D.type.earlierNeighbors j₀ j)
      (heq : D.type.intersection j l = D.type.constantDegree j) :
      Nonempty (A l →ₐ[k] A j) ∧ regularPoint j := by
    have hjl := (D.type.mem_earlierNeighbors_iff.mp hl).2.1
    rw [D.intersection_eq, D.constantDegree_eq] at heq
    exact modelComponent_regularPoint_and_constants_of_intersection_eq x (D.components j)
      (D.components l) (D.components.injective.ne hjl) (D.ideal_invertible l) (hD j).le heq
  have hdesc (j l : V) (hl : l ∈ D.type.earlierNeighbors j₀ j)
      (heq : D.type.intersection j l = D.type.constantDegree j) (hj : P j) : P l := by
    let : Algebra.IsSeparable k (A j) := hj
    obtain ⟨f⟩ := (hmeet j l hl heq).1
    exact Algebra.IsSeparable.of_algHom (F := k) (f := f)
  have hsep := D.type.property_of_preceding_intersections_eq j₀ P (hOne j₀ hw₀)
    hdegree hzero hdesc (fun j ↦ (hsh j).2) hm hmin
  have hsmooth (j : V) : Smooth (a j) := by
    apply (hcomparison j).2.2 (hqeq j) (hsep j)
    by_cases hj : j = j₀
    · subst j
      have key := modelComponent_regularPoint_over_constants x s hws t ht htreg
      rw [← D.components.apply_symm_apply s] at key
      exact key
    · obtain ⟨l, hl⟩ := D.type.earlierNeighbors_nonempty hj
      exact (hmeet j l hl (D.type.intersection_eq_of_sum_earlierNeighbors_eq hl (hsh j).2)).2
  let : IsReduced Y := numericalData_isReduced_of_multiplicity_eq_one c x i hc hmodel D hm
  exact ⟨modelClosedFibre_geometricallyReduced_of_smooth_components x D hsmooth, hsmooth⟩

/-- The genus bounds for the reduced closed fibre of a pointed minimal regular model,
with the geometric genus comparison supplied by `curveGeometricGenusComponents`. -/
theorem regularModelClosedFibreGenusBounds : RegularModelClosedFibreGenusBoundsStatement.{u} :=
  regularModelClosedFibreGenusBounds_of_componentComparisons curveGeometricGenusComponents

end Langlands.AbelianScheme
