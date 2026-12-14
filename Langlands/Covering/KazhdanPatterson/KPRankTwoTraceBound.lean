import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalFunctional
import Langlands.Covering.KazhdanPatterson.KPRankTwoSatakeMoments
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa
open NormalizedTwoCocycle.Extension (projection)
open CoverSphericalModel Multiplicative ValuativeRel
attribute [local instance] trivialCoefficientAction

/-- A bound for the trace of the rank-two power parameters depending only on the
local field and the covering degree. -/
def rankTwoTraceBound (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) : ℝ :=
  1 / ‖rankTwoScale n (LocalFieldData.ofInstances F).uniformizerUnit‖

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

section Transfer
variable {E C V W : Type} [Group E] [Group C] [TopologicalSpace E] [IsTopologicalGroup E]
  (M : CoverSphericalModel (ValuativeRel.valuation F) 1 E C)
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ E V} {τ : Representation ℂ E W}

private theorem transfer (hr : M.HasSphericalRecursion) (ho : FML.ord F (M.ϖ : F) = 1)
    (J : Subgroup E) (hj : M.κ.range = J) (hc : IsCompact (J : Set E)) (hop : IsOpen (J : Set E))
    (z : Multiplicative (Fin 2 → ℤ) →* ℂˣ) (hz : z (ofAdd 1) = M.χ M.tC)
    (b : InvariantPositiveForm ρ) (x : V) (hx : x ≠ 0) (hk : x ∈ fixedVectors ρ J)
    (f : V →ₗ[ℂ] W) (hf : Function.Injective f) (hi : ∀ g y, f (ρ g y) = τ g (f y))
    (hl : ∀ w y : fixedVectors τ J, w ≠ 0 → ∃ a : ℂ, y = a • w)
    (p : W →ₗ[ℂ] ℂ) (hp : p (f x) ≠ 0)
    (hs : M.IsSemiSpherical (fun g => p (τ g (f x))))
    (ht : ∀ a g, p (τ (M.t a * g) (f x)) = ((z * M.latticeModulus) a : ℂ) * p (τ g (f x))) :
    kpUnitaryCoefficient b x (M.t (ofAdd rankTwoFirst.val)) = rankTwoScale M.n M.ϖ *
      ((z (ofAdd (Pi.single 0 1)) : ℂ) + z (ofAdd (Pi.single 1 1))) := by
  have hfixed (y : V) (hy : y ∈ fixedVectors ρ J) : f y ∈ fixedVectors τ J :=
    fun g => (hi g.val y).symm.trans (congrArg f (hy g))
  have he : (fun g => (p.comp f) (ρ g x)) = fun g => p (τ g (f x)) := funext fun g => congrArg p (hi g x)
  refine M.rankTwo_cartanCoefficient hr ho (hj.symm ▸ hc) (hj.symm ▸ hop) z hz b x hx
    (hj.symm ▸ hk) ?_ (p.comp f) hp (he.symm ▸ hs) ?_
  · intro y hy
    rw [hj] at hy
    obtain ⟨a, ha⟩ := hl ⟨_, hfixed x hk⟩ ⟨_, hfixed y hy⟩ (fun h =>
      hx (hf ((congrArg Subtype.val h).trans (map_zero f).symm)))
    exact ⟨a, hf ((congrArg Subtype.val ha).trans (map_smul f a x).symm)⟩
  · intro a g
    simp only [LinearMap.comp_apply, hi]
    exact ht a g

end Transfer

namespace KPPrincipalSeriesCharacter

variable {n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter σ D ε)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty) (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (htame : (n : 𝓀[F]) ≠ 0)

local notation "ϖ" => (LocalFieldData.ofInstances F).uniformizerUnit
local notation "A" => (P.principalSeries hn).obj
local notation "z" => P.rankTwoSphericalPair H hσ hA

include hD hζ hn1 hH htame in
set_option maxHeartbeats 1500000 in
/-- Unitary spherical subrepresentations have Hermitian rank-two parameters and
uniformly bounded parameter sum at a tame place. -/
theorem rankTwoSphericalPair_bounds (L : KPGenuineSmoothRep.{0,0} σ D.topology ε)
    (he : letI := D.topology; SmoothRep.IsSubrepresentation L.obj (A))
    (hb : letI := D.topology; IsUnitarizable L.obj.representation) :
    letI := D.topology
    ∀ x : L.obj, x ≠ 0 → x ∈ fixedVectors L.obj.representation D.lift.range →
      RankTwoMoments.Hermitian (z) ∧ ‖RankTwoMoments.trace (z)‖ ≤ rankTwoTraceBound F n := by
  let := D.topology
  let := D.isTopologicalGroup
  intro x hx hk
  obtain ⟨b⟩ := hb
  obtain ⟨hd, hc, hsym⟩ := P.rankTwoSphericalPair_coefficient H hσ hA hD L he b x hx hk
  obtain ⟨f, hf⟩ := he
  let y := SmoothRep.hom f x
  have hy : y ≠ 0 := fun h => hx (hf (h.trans (map_zero (SmoothRep.hom f)).symm))
  have hky : y ∈ fixedVectors (A).representation D.lift.range := fun g =>
    ((SmoothRep.hom f).isIntertwining _ _ g.val x).symm.trans (congrArg (SmoothRep.hom f) (hk g))
  have hunr (a : Subgroup.center σ.Extension) (ha : a.val ∈ D.lift.range) :
      P.rankTwoAmbientCharacter a = 1 := by
    apply Units.ext
    apply smul_left_injective ℂ hy
    exact ((P.rankTwoAmbientCharacter_action hn a y).symm.trans (hky ⟨_, ha⟩)).trans (one_smul ℂ y).symm
  have ho : FML.ord F (ϖ : F) = 1 := by
    rw [FML.ord_of_ne_zero F (Units.ne_zero _)]
    change ((LocalFieldData.ofInstances F).ord _ : WithTop ℤ) = 1
    rw [LocalFieldData.uniformizerUnit_val, LocalFieldData.ord_uniformizer]; rfl
  have hϖ := PositiveSpherical.isUniformizingElement_of_ord_eq_one ho
  let M := kpCoverSphericalModel hD hζ hn1 hA H 0 hH hσ hϖ ε P.rankTwoAmbientCharacter P.coefficient hunr
  have hr := kpCover_recursion hD hζ hn1 hA H 0 hH hσ hϖ ε P.rankTwoAmbientCharacter P.coefficient hunr
  have hmax := isMaximalCommutative_kpTameInducingSubgroup σ H 0 hσ hζ hH htame
  have hl := eq_smul_of_fixed_normalizedIntegral σ D hn H 0 hA hσ
    (hilbertNormResiduePairing_skew hζ hH) (hilbertNormResiduePairing_radical hζ hH)
    hmax (by decide) hD ε P
  obtain ⟨p, hp, hs, ht⟩ := P.exists_rankTwoPrincipalFunctional H hσ hA hD hζ hn1 hH hϖ hunr y hy hky
  have hv := transfer M hr ho D.lift.range (range_kpSphericalIntegralLift hD) hD.compact_open.1
    D.isOpenEmbedding_lift.isOpen_range (P.rankTwoPowerLattice H hσ hA) (P.rankTwoPowerLattice_scalar H hσ hA)
    b x hx hk (SmoothRep.hom f).toLinearMap hf ((SmoothRep.hom f).isIntertwining _ _) hl p hp hs ht
  rw [P.rankTwoPowerLattice_axis, P.rankTwoPowerLattice_axis] at hv
  have hu := rankTwoScale_bounds n ϖ hv hc hsym
  exact ⟨⟨hd, hu.2⟩, hu.1⟩

end KPPrincipalSeriesCharacter
end Langlands.KazhdanPatterson
