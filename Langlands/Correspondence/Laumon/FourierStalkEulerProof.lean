import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierRanks
import Langlands.Correspondence.Laumon.FourierWeilComparisonProof
import Langlands.Correspondence.Laumon.FourierFibreProof
import Langlands.Correspondence.Laumon.FourierFiniteBaseChangeProof
import Langlands.Correspondence.Laumon.ArtinSchreierWeilPullback
import WeilConjectures.WeilSheaf.FourierStalk
import WeilConjectures.WeilSheaf.CohomologyShift
import Langlands.Correspondence.Laumon.StalkDimensionBaseChange

/-!
# The stalk ranks of the arithmetic Fourier transform

This module proves `FourierStalkEulerCharacteristicStatement` (Laumon 1987, proof of Proposition
(2.3.1.1), p. 158): for `K' = FTψ(K)` on the affine line over a finite field `k`,

1. `r_a(K') = -χ_c(A_k̄, K ⊗ Lψ(a x))` at the closed point `a ∈ k`;
2. `r_0(K') = -χ_c(A_k̄, K)` at the origin;
3. `r_z(K') = -χ_c(A_k̄, K_{k₁} ⊗ L_{ψ∘Tr}(a₁ x))` at the closed point `z` under a rational point
   `a₁` of `A_{k₁}`, for a finite extension `k₁` of `k`.

At a rational point `a`, the stalk of the `i`-th cohomology sheaf of the Weil realization of `K'`
is `H_c^{i+1}(A_k̄, K ⊗ ℒ_{ψ(a x)})` (weil-conjectures'
`nonempty_equiv_stalk_homologySheaf_fourierTransform_rationalPoint`, by proper base change), and
the shift by one turns the alternating sum into minus the Euler characteristic. At the origin the
fibre kernel is the unit. A point of higher degree is reduced to a rational point of `A_{k₁}` by
the compatibility of the transform with finite base change and the invariance of stalk dimensions
under base change of the module `StalkDimensionBaseChange`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

-- Two global instances of weil-conjectures are not the ones its six operations are stated with:
-- the monoidal structure `sfbRegularAbMonoidal` on abelian sheaves and the derived category
-- instance `CompletedCoefficientPushforward.hasDerived`.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Invariance

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- Isomorphic complexes have the same compactly supported cohomology dimensions. -/
theorem compactCohomologyDimension_congr {K K' : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (e : K ≅ K') (n : ℤ) :
    compactCohomologyDimension k ℓ X K n = compactCohomologyDimension k ℓ X K' n := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated X.hom)
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  have : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  exact LinearEquiv.finrank_eq (WeilComplex.compactlySupportedCohomologyEquivOfIso
    ((weilRealization k ℓ X).mapIso e) n).toLinearEquiv

/-- Isomorphic complexes have the same compact-support Euler characteristic. -/
theorem compactEulerCharacteristic_congr {K K' : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (e : K ≅ K') :
    compactEulerCharacteristic k ℓ X K = compactEulerCharacteristic k ℓ X K' := by
  simp only [compactEulerCharacteristic, compactCohomologyDimension_congr k ℓ X e]

end Invariance

section RationalPoint

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

omit [Fact (ringChar k ≠ ℓ)] in
/-- The Artin–Schreier sheaf of `a x` is flat: the inverse character gives its tensor inverse. -/
theorem condensedArtinSchreierSheafOf_linearFunction_flat (ψ : AddChar k (PadicAlgCl ℓ))
    (a : k) :
    ObjectProperty.flat (condensedArtinSchreierSheafOf Λ k (affineLine k)
      (condensedFourierCharacter k ℓ ψ) (linearFunction k a)) := by
  have hcard : IsUnit (Fintype.card k : MonObj.Γ Λ) := by
    have hn : (Fintype.card k : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simpa using (isUnit_iff_ne_zero.2 hn).map (Profinite.PadicAlgCl.constRingHom.{u} ℓ)
  have hΛ : CondensedRing.IsAdmissibleCoefficient Λ :=
    ⟨ℓ, inferInstance, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Iso.refl _⟩))))⟩
  let χ := condensedFourierCharacter k ℓ ψ
  obtain ⟨e⟩ := (Etale.prop_kernel_lisse.2.2.2 Λ k hcard hΛ (affineLine k)
    χ χ (linearFunction k a)).2.2.2.1
  exact ObjectProperty.flat_of_tensorIso e

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Tensoring with the fibre kernel `Lψ(a x)` commutes with Weil realization, the Weil side being
tensoring with weil-conjectures' Artin–Schreier sheaf `ℒ_{ψ(a x)}`: the fibre kernel is the
Artin–Schreier sheaf of `a x` in degree `0`, which is flat and whose descent to the geometric
fibre is compared with `ℒ_{ψ(a x)}`. -/
def fourierFibreWeilTensorIso (ψ : AddChar k (PadicAlgCl ℓ)) (a : k)
    (eK : (fourierFibreKernel k ℓ ψ a).obj ≅ (DerivedCategory.singleFunctor _ 0).obj
      (condensedArtinSchreierSheafOf Λ k (affineLine k) (condensedFourierCharacter k ℓ ψ)
        (linearFunction k a)))
    (eKernel : (geometricFiberWeilLowerStar Λ (fourierLine k).hom).obj
        (condensedArtinSchreierSheafOf Λ k (affineLine k) (condensedFourierCharacter k ℓ ψ)
          (linearFunction k a)) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ (fourierLine k).left).obj (artinSchreier ψ a).obj) :
    tensorRight (fourierFibreKernel k ℓ ψ a) ⋙ weilRealization k ℓ (fourierLine k) ≅
      weilRealization k ℓ (fourierLine k) ⋙
        WeilComplex.tensorLisse (artinSchreier ψ a) (isLisse_artinSchreier ψ a) := by
  letI := geometricGaloisFrobeniusLowerStarMonoidal Λ (fourierLine k).hom
  let fibre := geometricFiberWeilLowerStar Λ (fourierLine k).hom
  let B := condensedArtinSchreierSheafOf Λ k (affineLine k) (condensedFourierCharacter k ℓ ψ)
    (linearFunction k a)
  exact weilRealizationLisseTensorIsoOfSheafComparison (X := fourierLine k)
    B (condensedArtinSchreierSheafOf_linearFunction_flat ψ a) (fourierFibreKernel k ℓ ψ a) eK
    (artinSchreier ψ a) (isLisse_artinSchreier ψ a)
    (tensorRightCompGeometricFiberWeilLowerStarIso Λ (fourierLine k).hom B ≪≫
      Functor.isoWhiskerLeft fibre (Endofunctor.IsoAlgebra.tensorWithIsoOfIso
        (lowerStar Λ (fourierLine k).hom.geometricGaloisFrobenius.asIso.inv) eKernel))
    (ProEtaleWeilSheaf.tensorFunctorCompToCondensedIso k ℓ (fourierLine k).left
      (artinSchreier ψ a).obj)

/-- A condensed sheaf on a scheme over `k` together with a Weil sheaf on it: the data of a
comparison of the descent of the condensed sheaf to the geometric fibre with the Weil sheaf. -/
private structure SheafComparisonData (k : Type u) [Field k] [Fintype k] (ℓ : ℕ)
    [Fact ℓ.Prime] where
  X : Scheme.{u}
  base : X ⟶ Spec (.of k)
  B : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)
  L : @ProEtaleWeilSheaf k _ _ ℓ _ X ⟨base⟩

private def SheafComparisonData.IsCompared : SheafComparisonData k ℓ → Prop
  | ⟨X, π, B, L⟩ =>
    letI : X.Over (Spec (.of k)) := ⟨π⟩
    Nonempty ((geometricFiberWeilLowerStar Λ π).obj B ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ X).obj L)

omit [Fact (ringChar k ≠ ℓ)] in
private theorem SheafComparisonData.isCompared_mk {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    {B : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    {L : @ProEtaleWeilSheaf k _ _ ℓ _ X ⟨π⟩} :
    letI : X.Over (Spec (.of k)) := ⟨π⟩
    (SheafComparisonData.mk X π B L : SheafComparisonData k ℓ).IsCompared ↔
      Nonempty ((geometricFiberWeilLowerStar Λ π).obj B ≅
        (ProEtaleWeilSheaf.toCondensed k ℓ X).obj L) := Iff.rfl

/-- The comparison of the Artin–Schreier sheaf of `a x` (`arithmeticArtinSchreierWeilComparison`),
in the form used by `fourierFibreWeilTensorIso`. -/
theorem nonempty_fourierFibreKernelSheaf_comparison (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) :
    Nonempty ((geometricFiberWeilLowerStar Λ (fourierLine k).hom).obj
        (condensedArtinSchreierSheafOf Λ k (affineLine k) (condensedFourierCharacter k ℓ ψ)
          (linearFunction k a)) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ (fourierLine k).left).obj (artinSchreier ψ a).obj) := by
  let B := condensedArtinSchreierSheafOf Λ k (affineLine k) (condensedFourierCharacter k ℓ ψ)
    (linearFunction k a)
  have h : (SheafComparisonData.mk (affineLine k) (affineLine k ↘ Spec (.of k)) B
      ((WeilSheaf.objectProperty k ℓ (affineLine k)).ι.obj (artinSchreier ψ a)) :
        SheafComparisonData k ℓ) =
      SheafComparisonData.mk (fourierLine k).left (fourierLine k).hom B
        (artinSchreier ψ a).obj := rfl
  exact (SheafComparisonData.isCompared_mk (fourierLine k).hom).mp
    ((congrArg SheafComparisonData.IsCompared h).mp
      ((SheafComparisonData.isCompared_mk (affineLine k ↘ Spec (.of k))).mpr
        (arithmeticArtinSchreierWeilComparison k ℓ ψ a)))

/-- The closed point `a` of the line is weil-conjectures' rational point `a`. -/
theorem fourierPoint_eq_rationalPoint (a : k) :
    fourierPoint k a = (affineLine.rationalPoint k a).1 :=
  rfl

/-- At the closed point `a`, the `i`-th stalk dimension of the transform is the dimension of
`H_c^{i+1}(A_k̄, K ⊗ Lψ(a x))`. -/
theorem stalkDimension_arithmeticFourier_rationalPoint (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (a : k)
    (z : (fourierLine k).left.finitePoints) (hz : z.1 = fourierPoint k a) (i : ℤ) :
    stalkDimension k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) i z =
      compactCohomologyDimension k ℓ (fourierLine k) (K ⊗ fourierFibreKernel k ℓ ψ a) (i + 1) := by
  obtain ⟨e, -, -⟩ := arithmeticFourierWeilComparison k ℓ ψ
  obtain ⟨-, ⟨eK⟩, -⟩ := arithmeticFourierFibre k ℓ ψ a
  obtain ⟨eKernel⟩ := nonempty_fourierFibreKernelSheaf_comparison (ℓ := ℓ) ψ a
  have hz' : z = affineLine.rationalPoint k a := Subtype.ext hz
  subst hz'
  let T := fourierFibreWeilTensorIso ψ a eK eKernel
  obtain ⟨E⟩ := nonempty_equiv_stalk_homologySheaf_fourierTransform_rationalPoint ψ
    ((weilRealization k ℓ (fourierLine k)).obj K) a i
  let s₁ := stalkLinearEquivOfIso ((WeilComplex.homologySheaf i).mapIso (e.app K))
    (affineLine.rationalPoint k a)
  have : IsSeparated ((fourierLine k).left ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated (fourierLine k).hom)
  let c := WeilComplex.compactlySupportedCohomologyEquivOfIso (T.app K).symm (i + 1)
  exact (s₁.trans (E.toLinearEquiv.trans c.toLinearEquiv)).finrank_eq

/-- Reindexing a signed sum by one step changes its sign:
`Σ_i (-1)^i d_{i+1} = -Σ_n (-1)^n d_n`. -/
theorem finsum_negOnePow_mul_add_one (d : ℤ → ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * d (i + 1) = -∑ᶠ n : ℤ, (n.negOnePow : ℤ) * d n := by
  rw [← finsum_neg_distrib]
  refine Eq.trans ?_ (finsum_comp_equiv (Equiv.addRight (1 : ℤ))
    (f := fun n : ℤ => -((n.negOnePow : ℤ) * d n)))
  refine finsum_congr fun i => ?_
  simp [Int.negOnePow_succ]

/-- **The stalk rank of the transform at a rational point** (Laumon, proof of (2.3.1.1), p. 158):
`r_a(FTψ K) = -χ_c(A_k̄, K ⊗ Lψ(a x))`. -/
theorem stalkRank_arithmeticFourier_rationalPoint (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (a : k)
    (z : (fourierLine k).left.finitePoints) (hz : z.1 = fourierPoint k a) :
    stalkRank k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) z =
      -compactEulerCharacteristic k ℓ (fourierLine k) (K ⊗ fourierFibreKernel k ℓ ψ a) := by
  simp only [stalkRank, compactEulerCharacteristic,
    stalkDimension_arithmeticFourier_rationalPoint ψ K a z hz]
  exact finsum_negOnePow_mul_add_one fun n ↦
    (compactCohomologyDimension k ℓ (fourierLine k) (K ⊗ fourierFibreKernel k ℓ ψ a) n : ℤ)

/-- **The stalk rank of the transform at the origin**: `r_0(FTψ K) = -χ_c(A_k̄, K)`, the fibre
kernel at the origin being the unit. -/
theorem stalkRank_arithmeticFourier_origin (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (z : (fourierLine k).left.finitePoints) (hz : z.1 = fourierPoint k 0) :
    stalkRank k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) z =
      -compactEulerCharacteristic k ℓ (fourierLine k) K := by
  obtain ⟨-, -, ⟨e₀⟩⟩ := arithmeticFourierFibre k ℓ ψ 0
  rw [stalkRank_arithmeticFourier_rationalPoint ψ K 0 z hz,
    compactEulerCharacteristic_congr k ℓ (fourierLine k) (whiskerLeftIso K e₀ ≪≫ ρ_ K)]

end RationalPoint

section FiniteExtension

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

omit [Fintype k] in
/-- The base change map `A_{k₁} ⟶ A` of the line lies over `Spec k₁ ⟶ Spec k`. -/
theorem fourierLineBaseChange_comp_hom (k₁ : Type u) [Field k₁] [Algebra k k₁] :
    fourierLineBaseChange k k₁ ≫ (fourierLine k).hom =
      (fourierLine k₁).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k₁)) :=
  AffineSpace.map_over _

/-- **The stalk rank of the transform at the point under a rational point of a finite
extension** (Laumon, proof of (2.3.1.1), p. 158): for a finite extension `k₁` of `k` and
`a₁ ∈ k₁`, at the closed point `z` of `A` under the rational point `a₁` of `A_{k₁}`,
`r_z(FTψ K) = -χ_c(A_k̄, K_{k₁} ⊗ L_{ψ∘Tr}(a₁ x))`: the stalk rank is computed after base change to
`k₁`, where the transform of `K_{k₁}` for the character `ψ ∘ Tr_{k₁/k}` is the base change of the
transform of `K`, and `a₁` is a rational point. -/
theorem stalkRank_arithmeticFourier_baseChangePoint (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (k₁ : Type u) [Field k₁]
    [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)] (a₁ : k₁)
    (z : (fourierLine k).left.finitePoints) (hz : z.1 = fourierBaseChangePoint k k₁ a₁) :
    stalkRank k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) z =
      -compactEulerCharacteristic k₁ ℓ (fourierLine k₁)
        (fourierBaseChange k ℓ k₁ K ⊗ fourierFibreKernel k₁ ℓ (traceCharacter k ψ k₁) a₁) := by
  obtain ⟨e⟩ := fourierCommutesWithFiniteBaseChange k k₁ ℓ ψ
  let z₁ : (fourierLine k₁).left.finitePoints := affineLine.rationalPoint k₁ a₁
  refine (stalkRank_schemeUpperStar k k₁ ℓ (fourierLineBaseChange k k₁)
    (fourierLineBaseChange_comp_hom k₁) _ z₁ z (by rw [hz]; rfl)).symm.trans ?_
  refine (stalkRank_congr k₁ ℓ (fourierLine k₁) (e.app K) z₁).trans ?_
  exact stalkRank_arithmeticFourier_rationalPoint (traceCharacter k ψ k₁)
    (fourierBaseChange k ℓ k₁ K) a₁ z₁ rfl

end FiniteExtension

/-- **The stalk ranks of the transform are Euler characteristics** (Laumon, proof of Proposition
(2.3.1.1), p. 158). -/
theorem fourierStalkEulerCharacteristic : FourierStalkEulerCharacteristicStatement.{u} := by
  intro k _ _ ℓ _ _ ψ K
  exact ⟨fun a z hz ↦ stalkRank_arithmeticFourier_rationalPoint ψ K a z hz,
    fun z hz ↦ stalkRank_arithmeticFourier_origin ψ K z hz,
    fun k₁ _ _ _ _ a₁ z hz ↦ stalkRank_arithmeticFourier_baseChangePoint ψ K k₁ a₁ z hz⟩

end Langlands.Henniart.Laumon
