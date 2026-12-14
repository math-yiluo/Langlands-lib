import Langlands.Covering.KazhdanPatterson.KPRankTwoSphericalJacquet
import Langlands.Covering.KazhdanPatterson.KPTorusModel
import Langlands.Covering.KazhdanPatterson.KPRankTwoTorusDegree
import Langlands.Representation.CuspidalSupport.JacquetVanishingSubgroups

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "T" => LocalFieldData.ofInstances F

/-- The uniformizer values of the power characters on the two coordinate axes. -/
def KPPrincipalSeriesCharacter.rankTwoSphericalPair (P : KPPrincipalSeriesCharacter σ D ε)
    (i : Fin 2) : ℂˣ := P.rankTwoParameter H hσ hA i (T).uniformizerUnit

private theorem unit_part (a : Fˣ) : a / (T).uniformizerUnit ^ (T).ord (a : F) ∈ FML.unitGroup F := by
  let t := T
  rw [FML.mem_unitGroup_iff_ord_eq_zero, FML.ord_of_ne_zero F (Units.ne_zero _)]
  change (t.ord _ : WithTop ℤ) = 0
  rw [← t.ordUnits_apply, map_div, map_zpow, toAdd_div,
    toAdd_zpow, t.ordUnits_apply, t.ordUnits_apply,
    t.uniformizerUnit_val, t.ord_uniformizer]
  simp [t]

set_option maxHeartbeats 600000 in
/-- A spherical vector in the induction forces the two power characters to be unramified. -/
theorem KPPrincipalSeriesCharacter.rankTwoParameter_eq_sphericalPair
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (P : KPPrincipalSeriesCharacter σ D ε)
    (hs : letI := D.topology; ∃ x : (P.principalSeries hn).obj, x ≠ 0 ∧
      x ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    (i : Fin 2) (a : Fˣ) :
    P.rankTwoParameter H hσ hA i a = P.rankTwoSphericalPair H hσ hA i ^ (T).ord (a : F) := by
  let := D.topology
  obtain ⟨x, hx, hfix⟩ := hs
  let e := kpPrincipalSeriesFixedVectorsEquiv σ D hn ε hD (by decide) P
  let u := e ⟨x, hfix⟩
  have hu : u.val ≠ 0 := fun h => hx (congrArg Subtype.val
    (e.injective ((Subtype.ext h).trans (map_zero e).symm)))
  have hcenter (z : Subgroup.center (leviPreimage (singletons 2) σ))
      (hz : z.val.val ∈ D.lift.range) : P.centralCharacter z = 1 := by
    have he : P.torusRepresentation.obj.representation z u.val = u.val := u.property ⟨z.val, hz⟩
    refine Units.ext (smul_left_injective ℂ hu ?_)
    exact ((P.torusRepresentation_apply_center z u.val).symm.trans he).trans
      (one_smul ℂ u.val).symm
  rw [rankTwoSphericalPair, ← map_zpow, ← div_eq_one, ← map_div,
    rankTwoParameter, kpCoordinatePowerCharacter_apply]
  apply hcenter
  rw [kpTorusPowerSection_apply_coe]
  exact hD.sectionMap_diagonalUnits_mem fun j =>
    (FML.unitGroup F).pow_mem (mulSingle_mem_unitGroup i (unit_part a) j) n

set_option maxHeartbeats 900000 in
/-- Spherical irreducibles embed even when the principal series is reducible. -/
theorem exists_rankTwo_spherical_embedding (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (L : KPGenuineSmoothRep.{0,0} σ D.topology ε)
    (hi : letI := D.topology; L.obj.IsIrreducible)
    (hs : letI := D.topology; ∃ x : L.obj, x ≠ 0 ∧ x ∈ fixedVectors L.obj.representation D.lift.range) :
    letI := D.topology
    ∃ P : KPPrincipalSeriesCharacter σ D ε,
      SmoothRep.IsSubrepresentation L.obj (P.principalSeries hn).obj ∧
      ∀ i (a : Fˣ), P.rankTwoParameter H hσ hA i a =
        P.rankTwoSphericalPair H hσ hA i ^ (T).ord (a : F) := by
  let := D.topology
  obtain ⟨x, hx, hk⟩ := hs
  have hq : ¬ IsKPQuasicuspidal σ D hn L.obj.representation := by
    intro h
    have hp : (singletons 2).parabolic F ≠ ⊤ := by
      intro he
      have hs : Subsingleton (Fin 2) :=
        CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top _ he
      exact not_subsingleton (Fin 2) hs
    have := h _ hp
    exact rankTwo_spherical_jacquet_ne_zero hD _ L.obj.isSmooth x hx hk (Subsingleton.elim _ _)
  obtain ⟨P, he⟩ := exists_rankTwo_principal_embedding hn σ D L hi hq
  refine ⟨P, he, P.rankTwoParameter_eq_sphericalPair H hσ hA hD ?_⟩
  obtain ⟨f, hf⟩ := he
  refine ⟨SmoothRep.hom f x, fun hz => hx (hf (hz.trans (map_zero _).symm)), ?_⟩
  intro k
  exact ((SmoothRep.hom f).isIntertwining _ _ k.val x).symm.trans
    (congrArg (SmoothRep.hom f) (hk k))

end Langlands.KazhdanPatterson
