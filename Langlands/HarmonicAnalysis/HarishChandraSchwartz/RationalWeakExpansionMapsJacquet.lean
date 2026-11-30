import Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardOppositeJacquetComparison
import Langlands.Representation.Jacquet.StandardCasselmanConstantTerm

/-! # The ordinary Jacquet module of a standard parabolic in the dynamic model -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

universe u uV

namespace Langlands.Aubert.General

variable {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
  [NonarchimedeanGroup H]

/-- **Ordinary and localized normalized Jacquet modules along equal subgroups.** For closed
subgroups `N = N'` normalized by `M = M'`, the coinvariants along `N` twisted by the inverse
half modulus are equivalent, as representations of `M`, to the normalized Jacquet module along
`N'` pulled back along `M ≃* M'`. -/
def ordinaryNormalizedJacquetEquivOfEq {N M N' M' : Subgroup H}
    (hN : IsClosed (N : Set H)) (hMN : M ≤ Subgroup.normalizer N)
    (hN' : IsClosed (N' : Set H)) (hMN' : M' ≤ Subgroup.normalizer N')
    (eN : N = N') (eM : M = M') (ρ : SmoothRep.{0, u, uV} ℂ H) :
    (Jacquet.characterTwistedAction ρ.representation N M hMN
        (HaarModulus.closedInverseHalfCharacter N hN M hMN)).Equiv
      (((normalizedJacquetFunctor N' M' hN' hMN').obj ρ).representation.comp
        (MulEquiv.subgroupCongr eM).toMonoidHom) := by
  subst eN eM
  exact (normalizedJacquetOrdinaryEquiv N M hN hMN ρ).symm

/-- The equivalence `ordinaryNormalizedJacquetEquivOfEq` sends the class of `v` along `N` to
the class of `v` along `N'`. -/
theorem ordinaryNormalizedJacquetEquivOfEq_mk {N M N' M' : Subgroup H}
    (hN : IsClosed (N : Set H)) (hMN : M ≤ Subgroup.normalizer N)
    (hN' : IsClosed (N' : Set H)) (hMN' : M' ≤ Subgroup.normalizer N')
    (eN : N = N') (eM : M = M') (ρ : SmoothRep.{0, u, uV} ℂ H) (v : ρ) :
    ordinaryNormalizedJacquetEquivOfEq hN hMN hN' hMN' eN eM ρ
        (Jacquet.mk ρ.representation N v) =
      Jacquet.Localization.mk ρ.representation N' 1 v := by
  subst eN eM
  apply (normalizedJacquetOrdinaryEquiv N M hN hMN ρ).injective
  change (normalizedJacquetOrdinaryEquiv N M hN hMN ρ)
      ((normalizedJacquetOrdinaryEquiv N M hN hMN ρ).symm (Jacquet.mk ρ.representation N v)) = _
  rw [Representation.Equiv.apply_symm_apply]
  rfl

end Langlands.Aubert.General

namespace Langlands.HarishChandraSchwartz

open RationalPointFamily DynamicOppositeStandardIntertwining Langlands.Jacquet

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
local notation "θ" => CommGroupScheme.groupHom ζ ≫ i

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
include hG hi hν hζ in
/-- The rational points of the standard unipotent radical of `J` are those of the dynamic radical
of a standard cocharacter of `J`. -/
theorem standardUnipotentPoints_eq_radical :
    standardUnipotentPoints i ν (rootSet i ν J) = radical θ :=
  congrArg (fun H : SubgroupFunctor G => H.carrier (Over.mk (𝟙 _)))
    (standardLevi_eq_dynamic hG hi hν hζ).2

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
include hG hi hν hζ in
/-- The rational points of the standard Levi of `J` are those of the dynamic Levi of a standard
cocharacter of `J`. -/
theorem standardLeviPoints_eq_levi :
    standardLeviPoints i ν (rootSet i ν J) = DynamicOppositeStandardIntertwining.levi θ :=
  congrArg (fun H : SubgroupFunctor G => H.carrier (Over.mk (𝟙 _)))
    (standardLevi_eq_dynamic hG hi hν hζ).1

set_option maxHeartbeats 1000000 in
/-- **The ordinary normalized Jacquet action in the dynamic model.** For a standard cocharacter
`ζ` of `J`, the coinvariants of `ρ` along `U_J(F)` with the action of `M_J(F)` normalized by the
radical modulus are equivalent to the normalized Jacquet module along the dynamic radical of
`ζ`, pulled back from the dynamic Levi to `M_J(F)`. -/
def standardOrdinaryJacquetEquivDynamic (ρ : SmoothRep.{0, u, uV} ℂ (rationalPoints G)) :
    (normalizedActionOfModulus ρ.representation (standardUnipotentPoints i ν (rootSet i ν J))
        (standardLeviPoints i ν (rootSet i ν J))
        (standardLeviPoints_le_normalizer_standardUnipotentPoints i ν (rootSet i ν J))
        (standardRadicalModulus i ν (rootSet i ν J))).Equiv
      (((jacquetFunctor (decomposition θ) (radical_isClosed θ)).obj ρ).representation.comp
        (MulEquiv.subgroupCongr (standardLeviPoints_eq_levi hG hi hν J hζ)).toMonoidHom) :=
  ordinaryNormalizedJacquetEquivOfEq (isClosed_standardUnipotentPoints i ν (rootSet i ν J))
    (standardLeviPoints_le_normalizer_standardUnipotentPoints i ν (rootSet i ν J))
    (radical_isClosed θ) (decomposition θ).levi_le_normalizer
    (standardUnipotentPoints_eq_radical hG hi hν J hζ)
    (standardLeviPoints_eq_levi hG hi hν J hζ) ρ

set_option maxHeartbeats 1000000 in
/-- `standardOrdinaryJacquetEquivDynamic` sends the class of `v` along `U_J(F)` to its class
along the dynamic radical. -/
theorem standardOrdinaryJacquetEquivDynamic_mk (ρ : SmoothRep.{0, u, uV} ℂ (rationalPoints G))
    (v : ρ) :
    standardOrdinaryJacquetEquivDynamic hG hi hν J hζ ρ
        (Jacquet.mk ρ.representation (standardUnipotentPoints i ν (rootSet i ν J)) v) =
      Jacquet.Localization.mk ρ.representation (radical θ) 1 v :=
  ordinaryNormalizedJacquetEquivOfEq_mk _ _ _ _ _ _ ρ v

end Langlands.HarishChandraSchwartz
