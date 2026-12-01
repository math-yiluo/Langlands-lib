import Langlands.AbelianScheme.PolarizedFiniteLevel.PoincareFunctionFormBlock
import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianPoincareTensorFamily
import Langlands.AbelianScheme.CrossCupFunctionBlock
import Langlands.AbelianScheme.ArtinianHodgeSymmetry
import Langlands.Algebra.SkewTensorPerfect

/-! # Perfectness and Hodge compatibility of the Poincaré tensor -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.Algebra

section Hodge

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
/-- The degree-one Hodge sequence is exact. -/
theorem closedFormClass_exact (A : AbelianScheme (Spec (CommRingCat.of R)))
    (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀] :
    Function.Exact (closedFormClass A.X.hom U) (toStructureH1 A.X.hom U) := by
  rw [LinearMap.exact_iff, ker_toStructureH1]
  rfl

/-- The closed-form classes are a direct summand of degree-one de Rham cohomology. -/
theorem exists_closedFormClass_retraction (A : AbelianScheme (Spec (CommRingCat.of R)))
    (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀] :
    ∃ p : H1 A.X.hom U →ₗ[R] closedForms A.X.hom U,
      p ∘ₗ closedFormClass A.X.hom U = LinearMap.id := by
  have : Module.Free R (structureH1 A.X.hom U) := structureH1_free_artinian A U
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (toStructureH1 A.X.hom U) LinearMap.id
    (toStructureH1_surjective_artinian A U)
  obtain ⟨e, he, -⟩ := (closedFormClass_exact A U).splitSurjectiveEquiv
    (closedFormClass_injective A U) ⟨s, hs⟩
  refine ⟨LinearMap.fst R _ _ ∘ₗ e.toLinearMap, LinearMap.ext fun x => ?_⟩
  rw [he]
  simp

set_option maxHeartbeats 1000000 in
/-- A tensor of degree-one classes with vanishing function block is a sum of a
tensor with closed forms in the first factor and one with closed forms in the second. -/
theorem exists_hodge_decomposition {A B : AbelianScheme (Spec (CommRingCat.of R))}
    (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
    [Finite U.I₀] [Finite V.I₀] (t : H1 A.X.hom U ⊗[R] H1 B.X.hom V)
    (ht : TensorProduct.map (toStructureH1 A.X.hom U) (toStructureH1 B.X.hom V) t = 0) :
    ∃ (u : closedForms A.X.hom U ⊗[R] H1 B.X.hom V)
      (v : H1 A.X.hom U ⊗[R] closedForms B.X.hom V),
      t = (closedFormClass A.X.hom U).rTensor _ u + (closedFormClass B.X.hom V).lTensor _ v := by
  have hk := TensorProduct.map_ker (hfg := closedFormClass_exact A U)
    (hg := toStructureH1_surjective_artinian A U) (hfg' := closedFormClass_exact B V)
    (hg' := toStructureH1_surjective_artinian B V)
  have hmem : t ∈ LinearMap.ker
      (TensorProduct.map (toStructureH1 A.X.hom U) (toStructureH1 B.X.hom V)) :=
    LinearMap.mem_ker.mpr ht
  rw [hk] at hmem
  obtain ⟨y, ⟨v, rfl⟩, z, ⟨u, rfl⟩, hyz⟩ := Submodule.mem_sup.mp hmem
  exact ⟨u, v, hyz.symm.trans (add_comm _ _)⟩

variable {I : Ideal R} [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)

include hI in
/-- A class whose reduction lies in the quotient Hodge step differs from a
closed-form class by a multiple of the ideal. -/
theorem exists_closedFormClass_sub_mem_of_scalarPullbackH1
    (A : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} A.X.left)
    [Finite U.I₀] (z : H1 A.X.hom U)
    (hz : scalarPullbackH1 A.X.hom (R ⧸ I) U z ∈
      hodgeF1 (scalarStructure A.X.hom (R ⧸ I)) (scalarAffineCover A.X.hom (R ⧸ I) U)) :
    ∃ g : closedForms A.X.hom U,
      z - closedFormClass A.X.hom U g ∈ I • (⊤ : Submodule R (H1 A.X.hom U)) := by
  obtain ⟨b, hb⟩ := hz
  obtain ⟨a, ha⟩ := quotientPullClosedForms_surjective A U I b
  refine ⟨a, ?_⟩
  have hh : scalarPullbackH1 A.X.hom (R ⧸ I) U (z - closedFormClass A.X.hom U a) = 0 := by
    rw [map_sub, scalarPullbackH1_closedFormClass, ha, hb, sub_self]
  rw [← deRhamH1QuotientEquiv_one_tmul hI A U, LinearEquiv.map_eq_zero_iff] at hh
  exact (Langlands.Algebra.IdealTensorRelation.one_tmul_eq_zero_iff I _).mp hh

/-- Pullback by a reduced isogeny reaches every closed-form class from a
closed-form class, modulo multiples of the square-zero ideal. -/
theorem exists_closedFormClass_sub_deRhamPullbackH1_mem
    {A B : AbelianScheme (Spec (CommRingCat.of R))}
    (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
    [Finite U.I₀] [Finite V.I₀] {a : quotientBaseChange I A ⟶ quotientBaseChange I B}
    (ha : IsIsogeny a) (f : closedForms A.X.hom U) :
    ∃ g : closedForms B.X.hom V, closedFormClass A.X.hom U f -
      deRhamPullbackH1 hI U V a (closedFormClass B.X.hom V g) ∈
        I • (⊤ : Submodule R (H1 A.X.hom U)) := by
  let e := deRhamPullbackIsoOfIsogeny hI U V ha
  let z := closedFormClass A.X.hom U f
  have hz : scalarPullbackH1 A.X.hom (R ⧸ I) U z ∈
      hodgeF1 (scalarStructure A.X.hom (R ⧸ I)) (scalarAffineCover A.X.hom (R ⧸ I) U) := by
    rw [scalarPullbackH1_closedFormClass]
    exact ⟨_, rfl⟩
  have hw := deRhamRationalPullback_maps_reducedHodge (A := B) (B := A) hI V U
    (localIsogenyInverse ha) z hz
  obtain ⟨g, hg⟩ := exists_closedFormClass_sub_mem_of_scalarPullbackH1 hI B V _ hw
  refine ⟨g, ?_⟩
  have h := Submodule.smul_top_le_comap_smul_top I e.toLinearMap hg
  rw [Submodule.mem_comap, map_sub] at h
  have hzs : e.toLinearMap
      (deRhamRationalPullback (A := B) (B := A) hI V U (localIsogenyInverse ha) z) = z :=
    e.apply_symm_apply z
  rw [hzs] at h
  exact h

include hI in
/-- Across a reduced isogeny, the closed forms of the target have the rank of the
function cohomology of the source. -/
theorem finrank_closedForms_eq_of_isogeny {A B : AbelianScheme (Spec (CommRingCat.of R))}
    (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
    [Finite U.I₀] [Finite V.I₀] {a : quotientBaseChange I A ⟶ quotientBaseChange I B}
    (ha : IsIsogeny a) :
    Module.finrank R (closedForms B.X.hom V) = Module.finrank R (structureH1 A.X.hom U) := by
  have e := (deRhamPullbackIsoOfIsogeny hI U V ha).finrank_eq
  have hA := finrank_H1_eq_two_mul_structureH1 A U
  have hB := (deRhamH1_finite_free_and_rank B V).2.2
  have hB' := finrank_closedForms_eq_finrank_structureH1 B V
  omega

end Hodge

variable (P : Prerequisites.{u}) {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [Algebra ℚ R] (dual : ArtinianPoincareDualFamily (R := R) P)
  (I : Ideal R) [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)

set_option maxHeartbeats 4000000 in
include hI in
/-- For an abelian scheme whose reduction is polarized, the block of the Poincaré
tensor pairing function classes with closed forms on the dual is perfect. -/
theorem poincareTensorOf_functionBlock (A : AbelianScheme (Spec (CommRingCat.of R)))
    (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
    (W : DualWitness (quotientBaseChange I A)) (lam : quotientBaseChange I A ⟶ W.dual P)
    (hp : W.IsPolarization P lam) :
    ∃ β : structureH1 A.X.hom U ⊗[R] closedForms (dual A).abelian.X.hom (dual A).cover,
      TensorProduct.map (toStructureH1 A.X.hom U) LinearMap.id (poincareTensorOf dual A U) =
        TensorProduct.map LinearMap.id (closedFormClass (dual A).abelian.X.hom (dual A).cover) β ∧
      Function.Bijective (tensorContraction β) := by
  let D := dual A
  let t := poincareTensorOf dual A U
  have ht := poincareTensorOf_spec dual A U
  have h0 := toStructureH1_map_eq_zero_of_refinesToFirstChern A D.abelian U D.cover
    (D.witness.poincare P) t ht
  obtain ⟨u, v, hdec⟩ := exists_hodge_decomposition U D.cover t h0
  have ha := D.quotientPolarization_isIsogeny I W lam hp
  have hrank := finrank_closedForms_eq_of_isogeny hI U D.cover ha
  refine ⟨(toStructureH1 A.X.hom U).rTensor _ v, ?_,
    tensorContraction_bijective_functionFormBlock P A D.witness U D.cover t ht u v hdec hrank⟩
  have h₁ : TensorProduct.map (toStructureH1 A.X.hom U) LinearMap.id
      ((closedFormClass A.X.hom U).rTensor _ u) = 0 := by
    rw [LinearMap.rTensor, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      (closedFormClass_exact A U).linearMap_comp_eq_zero, TensorProduct.map_zero_left,
      LinearMap.zero_apply]
  have h₂ : TensorProduct.map (toStructureH1 A.X.hom U) LinearMap.id
      ((closedFormClass D.abelian.X.hom D.cover).lTensor _ v) =
      TensorProduct.map LinearMap.id (closedFormClass D.abelian.X.hom D.cover)
        ((toStructureH1 A.X.hom U).rTensor _ v) := by
    rw [LinearMap.lTensor, LinearMap.rTensor, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    simp only [LinearMap.comp_id, LinearMap.id_comp]
  have h₃ : TensorProduct.map (toStructureH1 A.X.hom U) LinearMap.id t =
      TensorProduct.map (toStructureH1 A.X.hom U) LinearMap.id
        ((closedFormClass A.X.hom U).rTensor _ u) +
      TensorProduct.map (toStructureH1 A.X.hom U) LinearMap.id
        ((closedFormClass D.abelian.X.hom D.cover).lTensor _ v) :=
    (congrArg _ hdec).trans (map_add _ _ _)
  exact h₃.trans ((congrArg₂ (· + ·) h₁ h₂).trans (zero_add _))

set_option maxHeartbeats 4000000 in
include hI in
/-- The Poincaré tensor is perfect for abelian schemes whose reduction is polarized. -/
theorem poincareTensorOf_perfect : (poincareTensorOf dual).Perfect I := by
  intro A U _ W lam hp
  let D := dual A
  let t := poincareTensorOf dual A U
  obtain ⟨β, h₁, hβ⟩ := poincareTensorOf_functionBlock P dual I hI A U W lam hp
  have ha := D.quotientPolarization_isIsogeny I W lam hp
  have hswap := poincareTensorOf_polarizationSwap dual I hI A U W lam hp
  obtain ⟨hMf, hMfree, -⟩ := deRhamH1_finite_free_and_rank A U
  obtain ⟨hNf, hNfree, -⟩ := deRhamH1_finite_free_and_rank D.abelian D.cover
  obtain ⟨p, hp'⟩ := exists_closedFormClass_retraction A U
  obtain ⟨q, hq'⟩ := exists_closedFormClass_retraction D.abelian D.cover
  have hIm : I ≤ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp inferInstance)
  have hrankMN : Module.finrank R (H1 A.X.hom U) = Module.finrank R D.cohomology :=
    (deRhamPullbackIsoOfIsogeny hI U D.cover ha).finrank_eq.symm
  refine tensorContraction_bijective_of_skew t β
    (deRhamPullbackH1 hI U D.cover (D.quotientPolarization I W lam)) hrankMN
    (toStructureH1_surjective_artinian A U) (ker_toStructureH1 A.X.hom U).le
    p hp' q hq' h₁ hβ hswap fun f => ?_
  obtain ⟨g, hg⟩ := exists_closedFormClass_sub_deRhamPullbackH1_mem hI U D.cover ha f
  exact ⟨g, Submodule.smul_mono_left hIm hg⟩

set_option maxHeartbeats 4000000 in
include hI in
/-- The Poincaré tensor identifies the annihilator of the Hodge step with the Hodge
step of the dual, for abelian schemes whose reduction is polarized. -/
theorem poincareTensorOf_hodgeCompatible : (poincareTensorOf dual).HodgeCompatible I := by
  intro A U _ W lam hp φ
  obtain ⟨β, h₁, hβ⟩ := poincareTensorOf_functionBlock P dual I hI A U W lam hp
  have hC := poincareTensorOf_perfect P dual I hI A U W lam hp
  exact tensorContraction_mem_range_iff (poincareTensorOf dual A U) β hC.1
    (toStructureH1_surjective_artinian A U) (ker_toStructureH1 A.X.hom U).le
    (closedFormClass_exact A U).linearMap_comp_eq_zero h₁ hβ.2 φ

end Langlands.AbelianScheme.PolarizedFiniteLevel
