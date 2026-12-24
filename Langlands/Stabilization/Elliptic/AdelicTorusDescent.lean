import Langlands.Stabilization.Elliptic.AdelicTorusFinite
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GaloisCohomology.Local.FiniteLevelCoboundary

/-! # Descent of geometric adelic cocycles to a finite Galois level -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic.AdelicLocalization

open GroupScheme GroupScheme.TorusPointsTensorGalois GroupScheme.TensorGaloisPoint Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable (F : Type) [Field F] [NumberField F]

abbrev AC := AlgebraicClosure F
abbrev Abs := Gal(AC F/F)
abbrev Level := FiniteGaloisIntermediateField F (AC F)

section

variable (E : Type) [Field E] [Algebra F E] [Algebra E (AC F)] [IsScalarTower F E (AC F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

def upRing : E ⊗[F] Adeles F →ₐ[F] AC F ⊗[F] Adeles F :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom F E (AC F)) (AlgHom.id F (Adeles F))

theorem upRing_injective : Function.Injective (upRing F E) :=
  TensorProduct.map_injective_of_flat_flat (IsScalarTower.toAlgHom F E (AC F)).toLinearMap
    (AlgHom.id F (Adeles F)).toLinearMap (algebraMap E (AC F)).injective Function.injective_id

private theorem fixed_tensor (x : AC F ⊗[F] Adeles F)
    (h : ∀ σ : Gal(AC F/E), coefficientConjugate F (AC F) (Adeles F) (σ.restrictScalars F) x = x) :
    x ∈ (upRing F E).range := by
  classical
  have : IsGalois E (AC F) := IsGalois.tower_top_of_isGalois F E _
  let b := Module.Free.chooseBasis F (Adeles F)
  let c := (b.baseChange (AC F)).repr x
  have hc (i) : c i ∈ Set.range (algebraMap E (AC F)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    change (σ.restrictScalars F) ((b.baseChange (AC F)).repr x i) = _
    rw [← repr_coefficientConjugate, h]
  choose y hy using hc
  refine ⟨∑ i ∈ c.support, y i ⊗ₜ[F] b i, ?_⟩
  change upRing F E _ = x
  calc
    _ = ∑ i ∈ c.support, c i • (b.baseChange (AC F)) i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hy i, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    _ = x := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
        (b.baseChange (AC F)).linearCombination_repr x

/-- Extension in the first tensor factor. -/
def up : AP F E T →* OverAdeles F T.toGrp := Lie.affineMap T.toGrp (upRing F E)

theorem up_injective [IsAffine T.toGrp.X.left] : Function.Injective (up F E T) :=
  CocharacterDatum.affineMap_injective _ (upRing_injective F E)

theorem fixed_point [IsAffine T.toGrp.X.left] (x : OverAdeles F T.toGrp)
    (h : ∀ σ : Gal(AC F/E), conj F (AC F) T (σ.restrictScalars F) x = x) :
    ∃ y, up F E T y = x := by
  apply CocharacterDatum.exists_affineMap_eq _ (upRing_injective F E)
  intro c
  apply fixed_tensor F E
  intro σ
  have he := congrArg (fun z => (CocharacterDatum.coord z).hom c) (h σ)
  rw [conj, conjugate, CocharacterDatum.coord_affineMap] at he
  exact he

abbrev absProj (p : Pl F) := localPoint F (K F p) T (project F p) (emb F p)

theorem absProj_up (p : Pl F) (x : AP F E T) :
    absProj F T p (up F E T x) = proj F E T p 1 x := by
  let f := localProjection F (K F p) (project F p) (emb F p)
  have he : f.comp (upRing F E) = atPlace F E p 1 := by
    apply AlgHom.ext
    intro z
    induction z with
    | tmul a b => rfl
    | add _ _ hx hy => rw [map_add, hx, hy, map_add]
  exact (Lie.affineMap_comp T.toGrp (upRing F E) f x).symm.trans
    (congrArg (fun u => Lie.affineMap T.toGrp u x) he)

variable [IsGalois F E]

abbrev res : Abs F →* Gal(E/F) := AlgEquiv.restrictNormalHom E

theorem conj_up (σ : Abs F) (x : AP F E T) :
    conj F (AC F) T σ (up F E T x) = up F E T (conj F E T (res F E σ) x) := by
  have he : (coefficientConjugate F (AC F) (Adeles F) σ).comp (upRing F E) =
      (upRing F E).comp (coefficientConjugate F E (Adeles F) (res F E σ)) := by
    apply AlgHom.ext
    intro z
    induction z with
    | tmul a b =>
      change σ (algebraMap E (AC F) a) ⊗ₜ[F] b = algebraMap E (AC F) (σ.restrictNormal E a) ⊗ₜ[F] b
      rw [AlgEquiv.restrictNormal_commutes]
    | add _ _ hx hy => rw [map_add, hx, hy, map_add]
  rw [up, conj, conj, conjugate, conjugate, ← Lie.affineMap_comp, ← Lie.affineMap_comp, he]

/-- Inflation followed by coefficient extension. -/
def inflate (b : Gal(E/F) → AP F E T) (σ : Abs F) : OverAdeles F T.toGrp :=
  up F E T (b (res F E σ))

theorem absProj_inflate (b : Gal(E/F) → AP F E T) (p : Pl F) (τ : Γ F p) :
    absProj F T p (inflate F E T b (down F p τ)) = loc F E T b p τ :=
  absProj_up F E T p _

end

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Enlarge a finite Galois subfield to split the torus. -/
theorem split_larger (hT : IsTorus T.toGrp) (D : Level F) :
    ∃ E : Level F, D.1 ≤ E.1 ∧ IsSplitTorus (baseChanged F E T).toGrp := by
  obtain ⟨L, _, _, _, _, hs⟩ := torusFiniteGaloisSplitting F T.toGrp hT
  let i : L →ₐ[F] AC F := IsAlgClosed.lift
  have : FiniteDimensional F i.fieldRange := i.equivFieldRange.toLinearEquiv.finiteDimensional
  have : IsGalois F i.fieldRange := IsGalois.of_algEquiv i.equivFieldRange
  let E : Level F := .mk (D.1 ⊔ i.fieldRange)
  have hle : i.fieldRange ≤ E.1 := le_sup_right
  let j : L →ₐ[F] E := (IntermediateField.inclusion hle).comp i.equivFieldRange.toAlgHom
  let := j.toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  exact ⟨E, le_sup_left, hs.baseChange_fieldTower F L E T.toGrp⟩

theorem inflate_cocycle (E : Level F) (b : Gal(E/F) → AP F E T) (hb : FinCoc F E T b) :
    IsAdelicCocycle F T (inflate F E T b) := by
  constructor
  · exact (IsLocallyConstant.of_discrete (fun g => up F E T (b g))).comp_continuous
      (InfiniteGalois.restrictNormalHom_continuous E.1)
  · intro σ τ
    unfold inflate
    rw [map_mul, hb, map_mul, ← conj_up]

/-- Every locally constant adelic cocycle arises from a finite Galois splitting field. -/
theorem finite_level (hT : IsTorus T.toGrp) (b : Abs F → OverAdeles F T.toGrp)
    (hb : IsAdelicCocycle F T b) :
    ∃ E : Level F, IsSplitTorus (baseChanged F E T).toGrp ∧
      ∃ c, FinCoc F E T c ∧ b = inflate F E T c := by
  classical
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  obtain ⟨D, hD⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant F (AC F) hb.1
  obtain ⟨E, hle, hs⟩ := split_larger F T hT D
  have hres (σ τ : Abs F) (h : res F E σ = res F E τ) : b σ = b τ := by
    have hm := GaloisCohomology.Local.inv_mul_mem_fixingSubgroup F (AC F) (E := E.1) h
    simpa using (hD σ _ (IntermediateField.fixingSubgroup_le hle hm)).symm
  have h1 : b 1 = 1 := by
    have h := hb.2 1 1
    rw [one_mul, conjugate_one] at h
    exact mul_eq_left.mp h.symm
  have hfix (σ : Abs F) (n : Gal(AC F/E)) : conj F (AC F) T (n.restrictScalars F) (b σ) = b σ := by
    have hn : res F E (n.restrictScalars F) = 1 := by
      apply AlgEquiv.ext
      intro a
      apply (algebraMap E (AC F)).injective
      change algebraMap E (AC F) ((n.restrictScalars F).restrictNormal E a) = algebraMap E (AC F) a
      rw [AlgEquiv.restrictNormal_commutes]
      exact n.commutes a
    have h := hres (n.restrictScalars F * σ) σ (by rw [map_mul, hn, one_mul])
    rw [hb.2, hres _ 1 (hn.trans (map_one _).symm), h1, one_mul] at h
    exact h
  have hsur : Function.Surjective (res F E) := AlgEquiv.restrictNormalHom_surjective (AC F)
  choose s hsec using fun g => hsur g
  choose c hc using fun g => fixed_point F E T (b (s g)) (hfix (s g))
  have hc' (σ : Abs F) : up F E T (c (res F E σ)) = b σ :=
    (hc _).trans (hres _ _ (hsec _))
  refine ⟨E, hs, c, ?_, funext fun σ => (hc' σ).symm⟩
  intro g h
  obtain ⟨σ, rfl⟩ := hsur g
  obtain ⟨τ, rfl⟩ := hsur h
  apply up_injective F E T
  rw [← map_mul, hc', hb.2, map_mul, hc', ← conj_up, hc']

end Langlands.Stabilization.Elliptic.AdelicLocalization
