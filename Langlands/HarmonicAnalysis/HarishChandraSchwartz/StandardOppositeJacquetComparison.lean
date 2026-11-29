import Langlands.Representation.Exponents.NormalizedIwahoriEigenCoefficient
import Langlands.Representation.Jacquet.StandardDynamicConstantTerm
import Langlands.Representation.Jacquet.StandardGeneralizedJacquetLift
import Langlands.Representation.Aubert.General.RationalOppositeHaarReciprocityProof
import Langlands.Representation.Parabolic.NaturalJacquetDualityProof
import Langlands.Representation.Plancherel.DynamicOppositeStandardIntertwining

/-! # The opposite normalized Jacquet action for the standard Casselman pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz

open RationalPointFamily DynamicOppositeStandardIntertwining Langlands.Jacquet

universe u uV

private def ordinaryJacquetEquiv_of_subgroupEq
    {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {N M N' M' : Subgroup H}
    (hN : IsClosed (N : Set H)) (hMN : M ≤ Subgroup.normalizer N)
    (hN' : IsClosed (N' : Set H)) (hMN' : M' ≤ Subgroup.normalizer N')
    (eN : N = N') (eM : M = M')
    (c : M →* ℂˣ) (hc : HaarModulus.closedInverseHalfCharacter N hN M hMN = c)
    (ρ : SmoothRep.{0, u, uV} ℂ H) :
    (characterTwistedAction ρ.representation N M hMN c).Equiv
      (((normalizedJacquetFunctor N' M' hN' hMN').obj ρ).representation.comp
        (MulEquiv.subgroupCongr eM).toMonoidHom) := by
  cases eN
  cases eM
  subst c
  exact (normalizedJacquetOrdinaryEquiv N M hN hMN ρ).symm

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] standardCasselmanIsAffine standardCasselmanTopology
  standardCasselmanTopologicalGroup standardConstantTermT2Field standardConstantTermLocallyCompact
  standardConstantTermNonarchimedean

local instance : T2Space (rationalPoints G) := rationalPoint_t2Space F G

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (J : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν J) ζ)

set_option hygiene false in
local notation "roots" => rootSet i ν J
set_option hygiene false in
local notation "θ" => CommGroupScheme.groupHom ζ ≫ i
set_option hygiene false in
local notation "θbar" => Dynamic.inverseCocharacter θ
set_option hygiene false in
local notation "Nbar" => standardOppositeUnipotentPoints i ν roots
set_option hygiene false in
local notation "Mstd" => standardLeviPoints i ν roots
set_option hygiene false in
local notation "hN" => standardOppositeUnipotentPoints_eq_dynamic i ν hG hi hν hζ
set_option hygiene false in
local notation "hMN" => standardLeviPoints_le_normalizer_standardOppositeUnipotentPoints hG hi hν hζ
set_option hygiene false in
local notation "δ" => standardRadicalModulus i ν roots

omit [LocallyOfFiniteType G.X.hom] in
include hG hi hν hζ in
private theorem oppositeStandardIsClosed : IsClosed (Nbar : Set (rationalPoints G)) :=
  (hN).symm ▸ radical_isClosed θbar

set_option hygiene false in
local notation "hNclosed" => oppositeStandardIsClosed hG hi hν J hζ

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
include hG hi hν hζ in
private theorem standardLevi_eq_inverseCentralizer : standardLevi i ν roots = Dynamic.centralizer θbar :=
  (standardLevi_eq_dynamic hG hi hν hζ).1.trans (Dynamic.centralizer_inverseCocharacter θ).symm

set_option hygiene false in
local notation "hM" => standardLevi_eq_inverseCentralizer hG hi hν J hζ

set_option maxHeartbeats 900000 in
/-- The opposite radical of a standard parabolic has the reciprocal Haar modulus on its Levi. -/
theorem standardOppositeRadicalModulus_eq_inv :
    HaarModulus.closedRestrictCharacter Nbar (hNclosed) Mstd hMN = δ⁻¹ := by
  apply MonoidHom.ext
  intro m
  have h := rationalOppositeHaarReciprocity F G hG T i hi ν hν standardCocharacter J
    (isClosed_standardUnipotentPoints i ν roots) ζ hζ m
  have he : HaarModulus.closedRestrictCharacter Nbar (hNclosed) Mstd hMN m =
      HaarModulus.closedRestrictCharacter (oppositeUnipotent i ζ)
        (isClosed_oppositeUnipotent_localField i ζ) (levi i ν J)
        (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν J ζ hζ).levi_le_normalizer m :=
    closedRestrictCharacter_congr hN _ _ _ _ rfl
  simp only [MonoidHom.inv_apply, he]
  exact eq_inv_of_mul_eq_one_right h

set_option maxHeartbeats 1800000 in
private theorem inverseHalfCharacter_inv_eq_inv {H : Type*} [Group H] (d : H →* ℝ≥0ˣ) :
    inverseHalfCharacter d⁻¹ = (inverseHalfCharacter d)⁻¹ := by
  apply MonoidHom.ext
  intro m
  apply Units.ext
  rw [MonoidHom.inv_apply]
  exact Units.eq_inv_of_mul_eq_one_left (Parabolic.inverseHalfCharacter_mul_inverseHalfCharacter_inv d m)

set_option maxHeartbeats 900000 in
private theorem standardOppositeInverseHalfCharacter_eq :
    HaarModulus.closedInverseHalfCharacter Nbar (hNclosed) Mstd hMN = (inverseHalfCharacter δ)⁻¹ :=
  (congrArg inverseHalfCharacter (standardOppositeRadicalModulus_eq_inv hG hi hν J hζ)).trans
    (inverseHalfCharacter_inv_eq_inv δ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
include hG hi hν hζ in
private theorem standardLeviPoints_eq_inverseCentralizer :
    Mstd = DynamicOppositeStandardIntertwining.levi θbar :=
  congrArg (fun H : SubgroupFunctor G => H.carrier (Over.mk (𝟙 _))) hM

set_option maxHeartbeats 2000000 in
/-- The opposite action used for the smooth dual in the Casselman pairing is the
normalized Jacquet action of the inverse-cocharacter parabolic, pulled back to the
same literal standard Levi. -/
def standardOppositeJacquetEquivDynamic (ρ : SmoothRep.{0, u, uV} ℂ (rationalPoints G)) :=
  ordinaryJacquetEquiv_of_subgroupEq (hNclosed) hMN (radical_isClosed θbar)
    (decomposition θbar).levi_le_normalizer hN
    (standardLeviPoints_eq_inverseCentralizer hG hi hν J hζ) (inverseHalfCharacter δ)⁻¹
    (standardOppositeInverseHalfCharacter_eq hG hi hν J hζ) ρ

end Langlands.HarishChandraSchwartz
