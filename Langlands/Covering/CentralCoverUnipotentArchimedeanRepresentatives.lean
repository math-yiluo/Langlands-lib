import Langlands.Covering.CentralCoverLocalFinitenessStatement
import Langlands.Covering.CentralCoverRationalQuotient
import Langlands.Covering.CentralCoverUnipotentConjugation
import Langlands.Global.AdelicUnipotentArchimedeanRepresentatives

/-! # Archimedean representatives of unipotent translates on a covering -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine U.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)

include hπ in
private theorem commute_liftedFinite_of_power_surjective {H : Type w} [Group H]
    (l : H →* E) (hl : ∀ a, infinite F G (π (l a)) = 1)
    (hp : Function.Surjective fun a : H => a ^ Nat.card π.ker)
    (x : E) (hx : finite F G (π x) = 1) (a : H) :
    Commute (l a) x := by
  have hl' (a) : π (l a) = ofFinite F G (finite F G (π (l a))) := by
    apply (split F G).injective
    simp only [split_apply, hl, infinite_ofFinite, finite_ofFinite]
  have hx' : π x = ofInfinite F G (infinite F G (π x)) := by
    apply (split F G).injective
    simp only [split_apply, hx, infinite_ofInfinite, finite_ofInfinite]
  let c := (MulAut.conj x).toMonoidHom
  have heq : π.comp (c.comp l) = π.comp l := by
    apply MonoidHom.ext
    intro a
    change π (x * l a * x⁻¹) = π (l a)
    have hc : Commute (π (l a)) (π x) := by
      rw [hl', hx']
      exact (factors_commute F G _ _).symm
    rw [map_mul, map_mul, map_inv, ← hc.eq, mul_inv_cancel_right]
  have ha := DFunLike.congr_fun (hπ.eq_of_comp_eq_of_power_surjective hp heq) a
  change x * l a * x⁻¹ = l a at ha
  change l a * x = x * l a
  calc
    _ = (x * l a * x⁻¹) * x := congrArg (· * x) ha.symm
    _ = _ := by group

variable (i : U ⟶ G) {σ : AdelicGroupPoints.rationalSubgroup F G →* E}

local notation "A" => AdelicGroupPoints F G
local notation "Uf" => FiniteAdelicGroupPoints F U
local notation "U∞" => InfiniteAdelicGroupPoints F U
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "H" => adelicPoints F G (SubgroupFunctor.range i)

/-- In a compact finite slice, finite-level unipotent translates can be
represented by a fixed compact set of archimedean unipotent points. -/
def CoverUnipotentArchimedeanRepresentativesStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  have := ‹LocallyOfFiniteType G.X.hom›;
  IsFiniteCentralCovering π → IsClosedSubgroup i →
    Smooth U.X.hom → ConnectedSpace U.X.left → IsUnipotent U →
    ∀ (l : H →* E), IsUnipotentLift π σ H l →
    ∀ (Yf : Set Gf), IsCompact Yf →
    ∀ (L : Subgroup E), IsFiniteLevelSubgroup π L →
    let m := l.comp (adelicRangeMap F i)
    ∃ B : Set U∞, IsCompact B ∧
      ∀ a : AdelicGroupPoints F U, ∃ v ∈ B, ∃ q : RationalGroupPoints F U,
        ∀ x : E, finite F G (π x) ∈ Yf → ∃ k : L,
          m (AdelicGroupPoints.rational F U q) * (m a * x) = m (ofInfinite F U v) * x * k.val

set_option maxHeartbeats 850000 in
theorem coverUnipotentArchimedeanRepresentatives :
    CoverUnipotentArchimedeanRepresentativesStatement i (π := π) (σ := σ) := by
  intro hπ hi hUs hconn hu l hl Yf hYf L hL m
  let : Smooth U.X.hom := hUs
  let : Finite π.ker := hπ.finite_ker.to_subtype
  let lf := m.comp (ofFinite F U).toMonoidHom
  have hlf : Continuous lf :=
    (hl.continuous.comp (continuous_adelicRangeMap F i)).comp (ofFinite F U).continuous
  have hlfπ (u : Uf) : infinite F G (π (lf u)) = 1 := by
    change infinite F G (π (l (adelicRangeMap F i (ofFinite F U u)))) = 1
    rw [hl.lift]
    change infinite F G (map F U G i (ofFinite F U u)) = 1
    rw [infinite_map', infinite_ofFinite, map_one]
  have hpow : Function.Surjective fun a : Uf => a ^ Nat.card π.ker := by
    obtain ⟨q, hq⟩ := unipotentPointPowers F U hu (isAffineHom_of_isAffine _) inferInstance
      (Nat.card π.ker) Nat.card_pos
    intro a
    exact ⟨a ≫ q, (hq (CommAlgCat.of F (FiniteAdeles F)) a).1⟩
  let Y := π ⁻¹' (ofFinite F G '' Yf)
  have hY : IsCompact Y := hπ.isProperMap.isCompact_preimage (hYf.image (ofFinite F G).continuous)
  obtain ⟨N, hN, hNL⟩ := hL.2
  let f (z : Uf × E) := z.2⁻¹ * lf z.1 * z.2
  have hf : Continuous f := (continuous_snd.inv.mul (hlf.comp continuous_fst)).mul continuous_snd
  have hnear : ∀ᶠ u in 𝓝 (1 : Uf), ∀ y ∈ Y, f (u, y) ∈ L := by
    apply hY.eventually_forall_of_forall_eventually
    intro y _
    have hn : ∀ᶠ z in 𝓝 ((1 : Uf), y), f z ∈ N :=
      hf.continuousAt.eventually_mem (by simpa only [f, map_one, mul_one, inv_mul_cancel] using hN)
    filter_upwards [hn] with z hz
    apply hNL _ hz
    simp only [f, map_mul, map_inv, hlfπ, mul_one, inv_mul_cancel]
  obtain ⟨O, hO, hOo, hO1⟩ := mem_nhds_iff.mp hnear
  have hfinite (x : E) (hx : finite F G (π x) ∈ Yf) {a : Uf} (ha : a ∈ O) :
      x⁻¹ * lf a * x ∈ L := by
    obtain ⟨y, hy⟩ := hπ.surjective (ofFinite F G (finite F G (π x)))
    have hyY : y ∈ Y := ⟨_, hx, hy.symm⟩
    let z := x * y⁻¹
    have hz : finite F G (π z) = 1 := by
      simp only [z, map_mul, map_inv, hy, finite_ofFinite, mul_inv_cancel]
    have hc := (commute_liftedFinite_of_power_surjective hπ lf hlfπ hpow z hz a).eq
    have heq : x = z * y := by simp [z]
    have hcomp : x⁻¹ * lf a * x = y⁻¹ * lf a * y := by
      calc
        _ = y⁻¹ * (z⁻¹ * (lf a * z)) * y := by rw [heq]; group
        _ = _ := by rw [hc, inv_mul_cancel_left]
    rw [hcomp]
    exact hO ha y hyY
  have hd := adelicUnipotentStrongApproximation F U hconn hu
  obtain ⟨C, hC, hcov⟩ := exists_isCompact_rational_mul_mem_of_split
    perfectFieldUnipotentSplit splitUnipotentAffineTorsorStatement F U inferInstance hconn hu
  let S (q : RationalGroupPoints F U) : Set (AdelicGroupPoints F U) :=
    {a | finite F U (AdelicGroupPoints.rational F U q * a) ∈ O}
  have hSo (q : RationalGroupPoints F U) : IsOpen (S q) :=
    hOo.preimage ((finite F U).continuous.comp (continuous_const.mul continuous_id))
  have hSc : C ⊆ ⋃ q, S q := by
    intro a _
    have ho : IsOpen ((fun v : Uf => v * finite F U a) ⁻¹' O) :=
      hOo.preimage (continuous_id.mul continuous_const)
    have hn : ((fun v : Uf => v * finite F U a) ⁻¹' O).Nonempty :=
      ⟨(finite F U a)⁻¹, by simpa only [mem_preimage, inv_mul_cancel] using hO1⟩
    obtain ⟨q, hq⟩ := hd.exists_mem_open ho hn
    exact mem_iUnion.mpr ⟨q, by simpa only [S, mem_ofPred_eq, mem_preimage, map_mul] using hq⟩
  obtain ⟨R, hR⟩ := hC.elim_finite_subcover S hSo hSc
  let B : Set U∞ := ⋃ q ∈ R, (fun a => infinite F U (AdelicGroupPoints.rational F U q * a)) '' C
  have hB : IsCompact B := R.isCompact_biUnion fun q _ =>
    hC.image ((infinite F U).continuous.comp (continuous_const.mul continuous_id))
  refine ⟨B, hB, fun a => ?_⟩
  obtain ⟨_, ⟨q₀, rfl⟩, hq₀⟩ := hcov a
  obtain ⟨q, hqR, hq⟩ := mem_iUnion₂.mp (hR hq₀)
  let s := AdelicGroupPoints.rational F U q * (AdelicGroupPoints.rational F U q₀ * a)
  let v := infinite F U s
  let w := finite F U s
  have hv : v ∈ B := mem_iUnion₂.mpr ⟨q, hqR, _, hq₀, rfl⟩
  have hw : w ∈ O := hq
  refine ⟨v, hv, q * q₀, fun x hx => ?_⟩
  let k : L := ⟨x⁻¹ * lf w * x, hfinite x hx hw⟩
  have hsplit : s = ofInfinite F U v * ofFinite F U w := by
    rw [ofInfinite_eq_pair, ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one, one_mul]
    exact (pair_projections F U s).symm
  refine ⟨k, ?_⟩
  calc
    _ = m s * x := by simp [s, map_mul, mul_assoc]
    _ = m (ofInfinite F U v) * x * k.val := by
      rw [hsplit, map_mul]
      change m (ofInfinite F U v) * lf w * x =
        m (ofInfinite F U v) * x * (x⁻¹ * lf w * x)
      group

end Langlands.Covering.CentralCover
