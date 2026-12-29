import Langlands.Endoscopy.Weighted.FacetSubsystemMotion
import Langlands.Endoscopy.Weighted.FacetApartmentParabolic
import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.FacetRationalDirection
import Langlands.Endoscopy.Weighted.FacetRechart
import Langlands.Endoscopy.Weighted.FacetCharacter
import Langlands.Endoscopy.Weighted.FacetDenominatorProof
import Langlands.Endoscopy.Weighted.FacetGaloisBound
import Langlands.Endoscopy.Weighted.FacetBoundVolume
import Langlands.GroupScheme.Torus.SplitCharacterPoint
import Langlands.GroupScheme.Dynamic.CommonCentralizerDeterminantBalance
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.Geometry.Building.KPZeroNormKernel

/-! # Detecting a displacement by the adjoint determinant on a radical -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.SubsystemMotion

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard Plancherel
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : Chart S P} {h : S ⊆ R} {i : M.G ⟶ C.G}

local notation "K" => SeparableClosure F
local notation "base" => Spec (CommRingCat.of F)
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))
local notation "ord" => LocalField.algebraicExtensionAddValuation F K
local notation "ev" => Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of (CommRingCat.of F) K)

variable {ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G}
  {l : D.X →ₗ[ℤ] ℤ}

local notation "PosRoots" => {a : R // 0 < l (D.datum.root a)}
local notation "extLie" => lieKernelMapLinear C.G (Algebra.ofId F K)

section Radical

variable {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom U.X.hom]
  [LocallyOfFiniteType U.X.hom]
  {j : U ⟶ C.G}

set_option maxHeartbeats 1800000 in
/-- The complementary projection to the nonpositive weights has image the
geometric Lie algebra of the unipotent radical. -/
private theorem radical_range (hν : C.InApartment ν l)
    (hj : (Dynamic.unipotent ν).IsRepresentedBy j) (X : Additive (lieKernel C.G K)) :
    X ∈ LinearMap.range (Lie.targetMapLinear j K) ↔ C.weightProjection l (Set.Iic 0) X = 0 := by
  classical
  let p := C.weightProjection l (Set.Iic 0)
  have hs : 0 ∈ Set.Iic (0 : ℤ) := Set.mem_Iic.mpr le_rfl
  have hr : LinearMap.range (Lie.targetMapLinear j F) =
      ⨆ n : ℕ, weightSpace ν (Gm.powerHom base ((n : ℤ) + 1)) := by
    ext Y
    rw [mem_range_of_represented_iff hj]
    exact (dynamicLie F C.G ν Y.toMul).2.2
  constructor
  · intro hX
    have hspan := Lie.range_targetMapLinear_le_span K j _ hr.le hX
    clear hX
    change p X = 0
    induction hspan using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨Y, hY, rfl⟩ := hY
      refine Submodule.iSup_induction _ (motive := fun Z => p (extLie Z) = 0) hY ?_ ?_ ?_
      · intro n Z hZ
        exact (hν.project_weight hs hZ).trans (ite_eq_right (by rw [Set.mem_Iic]; omega))
      · rw [map_zero, map_zero]
      · intro Y Z hY hZ
        rw [map_add, map_add, hY, hZ, add_zero]
    | zero => exact map_zero _
    | add Y Z _ _ hY hZ => rw [map_add, hY, hZ, add_zero]
    | smul c Y _ hY => rw [map_smul, hY, smul_zero]
  · intro hX
    suffices X - p X ∈ LinearMap.range (Lie.targetMapLinear j K) by
      rwa [show p X = 0 from hX, sub_zero] at this
    clear hX
    have hspan := Lie.mem_span_range_lieKernelMapLinear C.G K X
    induction hspan using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨Y, rfl⟩ := hY
      have ht : Y ∈ ⨆ n : ℤ, weightSpace ν (Gm.powerHom base n) := by
        rw [Lie.iSup_weightSpace_powerHom_eq_top]
        exact Submodule.mem_top
      refine Submodule.iSup_induction _ (motive := fun Z => extLie Z - p (extLie Z) ∈
        LinearMap.range (Lie.targetMapLinear j K)) ht ?_ ?_ ?_
      · intro n Z hZ
        change extLie Z - C.weightProjection l (Set.Iic 0) (extLie Z) ∈ _
        rw [hν.project_weight hs hZ]
        split
        · rw [sub_self]; exact Submodule.zero_mem _
        · next hn =>
          rw [Set.mem_Iic] at hn
          rw [sub_zero]
          apply Lie.lieKernelMapLinear_mem_range_targetMapLinear
          rw [hr]
          refine Submodule.mem_iSup_of_mem (n - 1).toNat ?_
          rw [show ((n - 1).toNat : ℤ) + 1 = n by omega]
          exact hZ
      · rw [map_zero, map_zero, sub_zero]; exact Submodule.zero_mem _
      · intro Y Z hY hZ
        rw [map_add, map_add, add_sub_add_comm]
        exact Submodule.add_mem _ hY hZ
    | zero => rw [map_zero, sub_zero]; exact Submodule.zero_mem _
    | add Y Z _ _ hY hZ =>
      rw [map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hY hZ
    | smul c Y _ hY =>
      rw [map_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ hY

private theorem radical_support (hν : C.InApartment ν l)
    (hj : (Dynamic.unipotent ν).IsRepresentedBy j) (X : Additive (lieKernel C.G K)) :
    X ∈ LinearMap.range (Lie.targetMapLinear j K) ↔
      (C.expand.symm X).1 = 0 ∧ ∀ a : R, l (D.datum.root a) ≤ 0 → (C.expand.symm X).2 a = 0 := by
  classical
  obtain ⟨⟨H, z⟩, rfl⟩ := C.expand.surjective X
  rw [radical_range hν hj, C.weightProjection_expand, LinearEquiv.symm_apply_apply,
    ← map_zero C.expand, C.expand.injective.eq_iff]
  constructor
  · intro he
    refine ⟨congrArg Prod.fst he, fun a ha => ?_⟩
    exact (ite_eq_left (show l (D.datum.root a) ∈ Set.Iic 0 from ha)).symm.trans
      (congrArg (fun v : ToralPoint D K × (R → K) => v.2 a) he)
  · rintro ⟨hH, hz⟩
    refine Prod.ext hH (funext fun a => ?_)
    by_cases ha : l (D.datum.root a) ∈ Set.Iic 0
    · exact (ite_eq_left ha).trans (hz a ha)
    · exact ite_eq_right ha

/-- The coordinates at positive roots form a full coordinate system on the radical. -/
private theorem radical_basis (hν : C.InApartment ν l)
    (hj : (Dynamic.unipotent ν).IsRepresentedBy j) :
    ∃ b : Module.Basis PosRoots K (Additive (lieKernel U K)),
      ∀ (X : Additive (lieKernel U K)) (a : PosRoots),
        b.repr X a = (C.expand.symm (Lie.targetMapLinear j K X)).2 a.val := by
  classical
  have : Mono j.hom.hom := hj.1
  let e : Additive (lieKernel U K) →ₗ[K] (PosRoots → K) := {
    toFun X a := (C.expand.symm (Lie.targetMapLinear j K X)).2 a.val
    map_add' X Y := by simp only [map_add]; rfl
    map_smul' c X := by simp only [map_smul, RingHom.id_apply]; rfl }
  have hinj : Function.Injective e := by
    intro X Y he
    apply Lie.targetMapLinear_injective j K
    apply C.expand.symm.injective
    obtain ⟨hX, hx⟩ := (radical_support hν hj _).mp ⟨X, rfl⟩
    obtain ⟨hY, hy⟩ := (radical_support hν hj _).mp ⟨Y, rfl⟩
    refine Prod.ext (hX.trans hY.symm) (funext fun a => ?_)
    rcases lt_or_ge 0 (l (D.datum.root a)) with ha | ha
    · exact congrFun he ⟨a, ha⟩
    · exact (hx a ha).trans (hy a ha).symm
  have hsurj : Function.Surjective e := by
    intro z
    let z' : R → K := fun a => if ha : 0 < l (D.datum.root a) then z ⟨a, ha⟩ else 0
    have hz : C.expand (0, z') ∈ LinearMap.range (Lie.targetMapLinear j K) := by
      rw [radical_support hν hj, C.expand.symm_apply_apply]
      exact ⟨rfl, fun a ha => dite_eq_right (not_lt.mpr ha)⟩
    obtain ⟨X, hX⟩ := hz
    refine ⟨X, funext fun a => ?_⟩
    change (C.expand.symm (Lie.targetMapLinear j K X)).2 a.val = z a
    rw [hX, C.expand.symm_apply_apply]
    exact dite_eq_left a.property
  let E := LinearEquiv.ofBijective e ⟨hinj, hsurj⟩
  exact ⟨Module.Basis.ofEquivFun E, Module.Basis.ofEquivFun_repr_apply E⟩

omit [LocallyOfFiniteType U.X.hom] in
/-- Differentiating the restricted conjugation action gives ambient conjugation
on the image in the ambient Lie algebra. -/
private theorem differential_inclusion (hi : SubgroupFunctor.range i ≤ Dynamic.centralizer ν)
    (hj : (Dynamic.unipotent ν).IsRepresentedBy j) (x : Lie.AffinePoints M.G K)
    (X : Additive (lieKernel U K)) :
    Lie.targetMapLinear j K ((Dynamic.centralizingUnipotentAction ν i hi hj).differential x X) =
      adjoint C.G K (x ≫ i.hom.hom) (Lie.targetMapLinear j K X) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  have hx : Lie.constant M.G x ≫ i.hom.hom = Lie.constant C.G (x ≫ i.hom.hom) :=
    Category.assoc _ _ _
  change (Dynamic.centralizingUnipotentAction ν i hi hj).act (Lie.constant M.G x)
    X.toMul.val ≫ j.hom.hom = (adjoint C.G K (x ≫ i.hom.hom)
      (Lie.targetMapLinear j K X)).toMul.val
  rw [Dynamic.centralizingUnipotentAction_act_comp, hx, adjoint_val]
  rfl

private theorem basis_image (hν : C.InApartment ν l)
    (hj : (Dynamic.unipotent ν).IsRepresentedBy j)
    (b : Module.Basis PosRoots K (Additive (lieKernel U K)))
    (hb : ∀ (X : Additive (lieKernel U K)) (a : PosRoots),
      b.repr X a = (C.expand.symm (Lie.targetMapLinear j K X)).2 a.val)
    (a : PosRoots) : Lie.targetMapLinear j K (b a) = C.root a.val := by
  classical
  have hz := (radical_support hν hj _).mp ⟨b a, rfl⟩
  apply C.expand.symm.injective
  rw [Denominator.expand_symm_root C]
  refine Prod.ext hz.1 (funext fun r => ?_)
  change (C.expand.symm (Lie.targetMapLinear j K (b a))).2 r = (Pi.single a.val 1 : R → K) r
  by_cases hr : r = a.val
  · subst r
    rw [Pi.single_eq_same]
    exact (hb (b a) a).symm.trans (by simp)
  rw [Pi.single_eq_of_ne hr]
  rcases lt_or_ge 0 (l (D.datum.root r)) with hp | hp
  · let c : PosRoots := ⟨r, hp⟩
    have hne : a ≠ c := fun e => hr (congrArg Subtype.val e.symm)
    exact (hb (b a) c).symm.trans (by rw [b.repr_self_apply, ite_eq_right hne])
  · exact hz.2 r hp

omit [LocallyOfFiniteType U.X.hom] in
/-- On the common torus, the action in positive-root coordinates is diagonal. -/
private theorem torus_coordinate (hi : C.Restricts M h i)
    (hz : SubgroupFunctor.range i ≤ Dynamic.centralizer ν)
    (hj : (Dynamic.unipotent ν).IsRepresentedBy j)
    (b : Module.Basis PosRoots K (Additive (lieKernel U K)))
    (hb : ∀ (X : Additive (lieKernel U K)) (a : PosRoots),
      b.repr X a = (C.expand.symm (Lie.targetMapLinear j K X)).2 a.val)
    (z : Lie.AffinePoints M.p.toSplitPinning.torus.toGrp K)
    (X : Additive (lieKernel U K)) (a : PosRoots) :
    b.repr ((Dynamic.centralizingUnipotentAction ν i hz hj).differential (M.point z) X) a =
      (Lie.characterValue (M.L.weight (D.datum.root a.val)) z : K) * b.repr X a := by
  obtain ⟨t, ht, he⟩ := hi.torus_reverse z
  rw [hb, differential_inclusion, ht, hb]
  obtain ⟨⟨H, y⟩, hy⟩ := C.expand.surjective (Lie.targetMapLinear j K X)
  rw [← hy, C.adjoint_point_expand, C.expand.symm_apply_apply, C.expand.symm_apply_apply]
  exact congrArg (fun u : Kˣ => (u : K) * y a.val) (he _)

private theorem determinant_eval (act : AutomorphicAction M.G U)
    (x : Lie.AffinePoints M.G K) :
    ev (x ≫ (act.determinantCharacter (Lie.finiteCoordinates U)).toMul.hom.hom) =
      LinearEquiv.det (act.differential x) :=
  act.determinantCharacter_affinePoints (Lie.finiteCoordinates U)
    (CommAlgCat.of (CommRingCat.of F) K) x

/-- The rational determinant character restricts to the sum of the positive roots. -/
private theorem determinant_weight [Fintype PosRoots] (hi : C.Restricts M h i)
    (hz : SubgroupFunctor.range i ≤ Dynamic.centralizer ν)
    (hj : (Dynamic.unipotent ν).IsRepresentedBy j)
    (b : Module.Basis PosRoots K (Additive (lieKernel U K)))
    (hb : ∀ (X : Additive (lieKernel U K)) (a : PosRoots),
      b.repr X a = (C.expand.symm (Lie.targetMapLinear j K X)).2 a.val) :
    LeviHeight.restrict M.p M.L
      ((Dynamic.centralizingUnipotentAction ν i hz hj).determinantCharacter
        (Lie.finiteCoordinates U)) = ∑ a : PosRoots, D.datum.root a.val := by
  classical
  let act := Dynamic.centralizingUnipotentAction ν i hz hj
  apply M.L.weight.injective
  apply Chart.character_ext M.p.isSplitTorus
  intro z
  rw [M.character_point, map_sum]
  let f := act.differential (M.point z)
  let v := fun a : PosRoots => Lie.characterValue (M.L.weight (D.datum.root a.val)) z
  have hd : LinearMap.toMatrix b b f.toLinearMap =
      Matrix.diagonal (fun a => (v a : K)) := by
    ext a c
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, Matrix.diagonal_apply]
    rw [show f = (Dynamic.centralizingUnipotentAction ν i hz hj).differential (M.point z)
      from rfl, torus_coordinate hi hz hj b hb, b.repr_self_apply]
    by_cases e : a = c
    · subst c
      simp [v]
    · simp [e, Ne.symm e]
  have hprod : Lie.characterValue
      (∑ a : PosRoots, M.L.weight (D.datum.root a.val)) z = ∏ a, v a := by
    change SplitCharacterPoint.valueHom z
      (Multiplicative.ofAdd (∑ a : PosRoots, M.L.weight (D.datum.root a.val))) = _
    rw [ofAdd_sum, map_prod]
    rfl
  rw [hprod, Lie.characterValue,
    show (CommGroupScheme.groupHom (𝟙 GmF)).hom.hom = 𝟙 _ from rfl, Category.comp_id]
  refine (determinant_eval act (M.point z)).trans ?_
  apply Units.ext
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix b, Units.coe_prod]
  exact (congrArg Matrix.det hd).trans Matrix.det_diagonal

/-- Testing the transported bounds on the positive root vectors bounds the
valuation of the determinant. Its value is already prescribed by the height
of the acting point, leaving a sign constraint on the displacement. -/
private theorem sum_nonpos [Fintype PosRoots] (hi : C.Restricts M h i)
    (hν : C.InApartment ν l) (hz : SubgroupFunctor.range i ≤ Dynamic.centralizer ν)
    (hj : (Dynamic.unipotent ν).IsRepresentedBy j)
    (x : Lie.AffinePoints M.G K) (v w c : ToralPoint D ℚ)
    (hx : ∀ χ : rationalCharacters M.G, ord (ev (x ≫ χ.toMul.hom.hom)).val =
      (((w - v) (LeviHeight.restrict M.p M.L χ) : ℚ) : ℝ))
    (hbnd : ∀ d X, C.splitBound (w + c) d X →
      C.splitBound v d (adjoint C.G K (x ≫ i.hom.hom) X)) :
    ∑ a : PosRoots, c (D.datum.root a.val) ≤ 0 := by
  classical
  obtain ⟨b, hb⟩ := radical_basis hν hj
  let act := Dynamic.centralizingUnipotentAction ν i hz hj
  let f := act.differential x
  have hdet := hx (act.determinantCharacter (Lie.finiteCoordinates U))
  rw [determinant_eval, LinearEquiv.coe_det,
    determinant_weight hi hz hj b hb, map_sum] at hdet
  have hvol := det_bound ord b f.toLinearMap
    (fun a => (w + c) (D.datum.root a.val)) (fun a => v (D.datum.root a.val))
    (by
      intro a r
      have ha := (C.splitBound_root_iff (w + c) ((w + c) (D.datum.root a.val)) a.val).mpr le_rfl
      rw [LinearEquiv.coe_coe, hb]
      dsimp only [f, act]
      rw [differential_inclusion, basis_image hν hj b hb]
      exact (hbnd _ _ ha).2 r.val)
  rw [hdet, WithTop.coe_le_coe, Rat.cast_le] at hvol
  simp only [LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sub_le_sub_iff_right, add_le_iff_nonpos_right] at hvol
  exact hvol

end Radical

private theorem vanish_of_signs (hi : C.Restricts M h i)
    (hν : C.InApartment ν l) (x : Lie.AffinePoints M.G K) (v w c : ToralPoint D ℚ)
    (hzero : ∀ a : S, l (D.datum.root a) = 0)
    (hpos : ∀ a : R, 0 < l (D.datum.root a) ↔ 0 < c (D.datum.root a))
    (hx : ∀ χ : rationalCharacters M.G, ord (ev (x ≫ χ.toMul.hom.hom)).val =
      (((w - v) (LeviHeight.restrict M.p M.L χ) : ℚ) : ℝ))
    (hbnd : ∀ d X, C.splitBound (w + c) d X →
      C.splitBound v d (adjoint C.G K (x ≫ i.hom.hom) X)) :
    ∀ a : R, c (D.datum.root a) = 0 := by
  classical
  let : Fintype PosRoots := Fintype.ofFinite _
  let : IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom :=
    (Dynamic.Affine.isClosedSubgroup_unipotentHom ν).isAffineHom
  let : LocallyOfFiniteType (Dynamic.Affine.unipotentScheme ν).X.hom :=
    (Dynamic.Affine.isClosedSubgroup_unipotentHom ν).locallyOfFiniteType
  have hsum := sum_nonpos hi hν (hi.le_centralizer hν hzero)
    (Dynamic.Affine.isRepresentedBy_unipotentHom ν) x v w c hx hbnd
  have hle (a : R) : c (D.datum.root a) ≤ 0 := by
    by_contra! ha
    have ht : (Finset.univ : Finset PosRoots).Nonempty :=
      ⟨⟨a, (hpos a).mpr ha⟩, Finset.mem_univ _⟩
    exact (not_lt.mpr hsum) (Finset.sum_pos (fun r _ => (hpos r.val).mp r.property) ht)
  intro a
  obtain ⟨b, hb⟩ := C.exists_neg_root a
  have hn := hle b
  rw [hb, map_neg, neg_nonpos] at hn
  exact le_antisymm (hle a) hn

/-- Detect the signs of a rational displacement by a rational cocharacter.
Its radical is normalized by the subgroup because the cocharacter pairs
trivially with all the subgroup roots. -/
private theorem vanish_of_bound {s : Transport R k} (hi : C.Restricts M h i)
    (hs : C.Realizes s) (x : Lie.AffinePoints M.G K) (v w c : ToralPoint D ℚ)
    (hcfix : ∀ τ χ, c (s.weight τ χ) = c χ)
    (hcS : ∀ a : S, c (D.datum.root a) = 0)
    (hx : ∀ χ : rationalCharacters M.G, ord (ev (x ≫ χ.toMul.hom.hom)).val =
      (((w - v) (LeviHeight.restrict M.p M.L χ) : ℚ) : ℝ))
    (hbnd : ∀ d X, C.splitBound (w + c) d X →
      C.splitBound v d (adjoint C.G K (x ≫ i.hom.hom) X)) :
    ∀ a : R, c (D.datum.root a) = 0 := by
  classical
  let linear : D.X →ₗ[ℤ] ℝ := (Rat.castHom ℝ).toAddMonoidHom.toIntLinearMap.comp c
  let := Fintype.ofFinite D.I
  obtain ⟨l, hinv, hsign⟩ := exists_integral_signs linear
    (Finset.univ.image fun a : D.I => D.datum.root a)
  have hl (τ) (χ : D.X) : l (s.weight τ χ) = l χ := by
    have hμ : linear ∘ₗ (s.weight τ).toLinearMap = linear := by
      apply LinearMap.ext
      intro y
      change (c (s.weight τ y) : ℝ) = (c y : ℝ)
      rw [hcfix]
    exact congrArg (· χ) (hinv _ hμ)
  obtain ⟨ν, hν⟩ := hs.exists_inApartment l hl
  have hsign' (a : D.I) := hsign _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  refine vanish_of_signs hi hν x v w c ?_ ?_ hx hbnd
  · intro a
    apply (hsign' a).2.mpr
    change (c (D.datum.root a) : ℝ) = 0
    rw [hcS a, Rat.cast_zero]
  · intro a
    exact (hsign' a).1.trans Rat.cast_pos

/-- Inverting the coefficient point of a rational element contributes precisely
its valuation height to the valuation of a character. -/
private theorem inverse_height (m : rationalPoints M.G) (χ : rationalCharacters M.G) :
    -ord (ev (Lie.affineMap M.G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F M.G m) ≫
      χ.toMul.hom.hom)).val = (valuationHeight M.G m χ : WithTop ℝ) := by
  have he : (ev (Lie.affineMap M.G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F M.G m) ≫
      χ.toMul.hom.hom)).val = algebraMap F K (rationalCharacterEval χ m : F) := by
    rw [Lie.affineMap_apply, Category.assoc,
      GaloisPointComparison.rationalCharacterEval_coeff F M.G χ m]
    exact congrArg Units.val (Gm.affineUnitsEquiv_naturality (CommRingCat.of F)
      (CommAlgCat.ofHom (Algebra.ofId F K))
      (AffineWeil.sectionsCoeffEquiv F M.G m ≫ χ.toMul.hom.hom))
  rw [he, LocalField.algebraicExtensionAddValuation_base_of_ord_eq F K
    (rationalCharacterValuation_ord M.G m χ)]
  rfl

/-- If the subgroup motion and the ambient motion agree up to an invariant
shift vanishing on the subgroup roots, this shift vanishes on all ambient
roots. The comparison takes place in the target chart. -/
theorem displacement_zero {s : Transport R k} {g : Lie.AffinePoints M.G K}
    {m : rationalPoints M.G} {v w c : ToralPoint D ℚ}
    (hi : C.Restricts M h i) (hs : (C.rechart (g ≫ i.hom.hom)).Realizes s)
    (hm : M.CarriesTo g v w m) (hcfix : ∀ τ χ, c (s.weight τ χ) = c χ)
    (hcS : ∀ a : S, c (D.datum.root a) = 0)
    (hb : ∀ d X, (C.rechart (g ≫ i.hom.hom)).splitBound (w + c) d
        (C.geometricAdjoint (rationalPoints.map i m) X) ↔ C.splitBound v d X) :
    ∀ a : R, c (D.datum.root a) = 0 := by
  let y := Lie.affineMap M.G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F M.G m)
  refine vanish_of_bound (hi.rechart g) hs (g * y⁻¹) v w c hcfix hcS ?_ ?_
  · intro χ
    change rationalCharacters M.G at χ
    change ord (ev ((g * y⁻¹) ≫ χ.toMul.hom.hom)).val =
      (((w - v) (LeviHeight.restrict M.p M.L χ) : ℚ) : ℝ)
    rw [MonObj.mul_comp, GrpObj.inv_comp, map_mul, map_inv, Units.val_mul,
      Units.val_inv_eq_inv_val, AddValuation.map_mul, AddValuation.map_inv]
    exact (congrArg (_ + ·) (inverse_height (M := M) m χ)).trans (hm.height χ)
  · intro d X hX
    have he (Y) : C.geometricAdjoint (rationalPoints.map i m) Y =
        adjoint C.G K (y ≫ i.hom.hom) Y := by
      change adjoint C.G K (Lie.affineMap C.G (Algebra.ofId F K)
        (AffineWeil.sectionsCoeffEquiv F C.G (rationalPoints.map i m))) Y = _
      unfold y
      rw [AffineWeil.sectionsCoeffEquiv_target, Lie.affineMap_apply, Lie.affineMap_apply,
        Category.assoc]
    have hY := hb d (adjoint C.G K (y ≫ i.hom.hom)⁻¹ X)
    rw [he, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply] at hY
    change (C.rechart (g ≫ i.hom.hom)).splitBound v d
      (adjoint C.G K ((g * y⁻¹) ≫ i.hom.hom) X)
    rw [Chart.rechart_bound, ← Module.End.mul_apply, ← map_mul, MonObj.mul_comp,
      GrpObj.inv_comp, inv_mul_cancel_left]
    exact hY.mp hX

end Langlands.Endoscopy.Weighted.Facet.SubsystemMotion
