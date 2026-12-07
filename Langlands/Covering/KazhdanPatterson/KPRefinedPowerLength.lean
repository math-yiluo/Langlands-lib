import Langlands.Covering.KazhdanPatterson.KPPowerIndexEquality
import Langlands.Covering.KazhdanPatterson.KPRefinedInductionEndCount
import Langlands.Representation.Clifford.CentralCoinductionLength

/-! # Length after central coinduction from the refined power tuples

The central coinduction of a compatible, restricted tensor product of irreducible genuine
representations of the refined Levis has finite length. Its square is the product of the
centre-power indices in the covered coarse Levi and in the product of the block covers.
The comparison data must send the refined power tuples onto a subgroup containing the
fine determinant-power subgroup. The torus law and the Hilbert-pairing hypotheses give
the twist invariance used in the length calculation.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)
open Representation

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "C" => B.flatten S
local notation "L" => leviPreimage C ((G) r)
local notation "Z" => coveredLeviAmbientCenter C ((G) r)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "M" => Subgroup.pi Set.univ Mᵢ
local notation "N̂" => blockCoverPowerSubgroup B n (fun i => K (B.size i)) H c
local notation "Q" => (N̂).subgroupOf M
local notation "Ẑ" => Subgroup.pi Set.univ fun i => Subgroup.center ((G) (B.size i)).Extension

variable (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)
  (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)

local notation "φ" => fineLeviPowerMap B S K H c m hB
local notation "ωZ" => coveredLeviCenterCharacter C ((G) r) ω

/-- The ambient centre of a covered Levi acts by central operators in the Levi. -/
theorem coveredLeviAmbientCenter_le_center (B : BlockShape r)
    {A : Type*} [CommGroup A] (σ : CentralTwoCocycle (GeneralLinear r F) A) :
    coveredLeviAmbientCenter B σ ≤ Subgroup.center (leviPreimage B σ) :=
  fun _ hz => Subgroup.mem_center_iff.mpr fun g =>
    Subtype.ext (Subgroup.mem_center_iff.mp (Subgroup.mem_subgroupOf.mp hz) g.val)

/-- Extend a compatible representation of the refined power tuples through the ambient centre
and coinduce to the covered fine Levi. -/
abbrev refinedPowerCentralCoinduction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Q V) (hρ : Clifford.CentralDescentCompatible Z φ ωZ ρ) :=
  Clifford.centralCoind Z φ (coveredLeviAmbientCenter_le_center C ((G) r)) ωZ ρ hρ

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (hn : (n : F) ≠ 0) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))

variable (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
    (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits u) =
    torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
  (hpower : coveredLeviPowerSubgroup (B.flatten S) n
    ((K r).pointwiseMul (determinantTwist H c)) ≤ (fineLeviPowerMap B S K H c m hB).range)

include hn m₀ hG hskew hrad hpower in
/-- A representation with the specified ambient central character is isomorphic to its twists
by the characters trivial on the ambient centre and the image of the refined power tuples,
when the ambient character restricts to the genuine coefficient character. -/
theorem nonempty_equiv_twist_fineLevi_of_center (hr : 0 < r)
    (hωε : ∀ a, ω ⟨inl ((G) r) a, ((G) r).inl_mem_center a⟩ = ε.val a)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ L V)
    (hρ : ∀ (z : Z) (v : V), ρ z v = (ωZ z : ℂ) • v)
    (χ : L →* ℂˣ) (hχ : Z ⊔ (φ).range ≤ χ.ker) :
    Nonempty (ρ.Equiv (Langlands.twist χ ρ)) := by
  refine nonempty_equiv_twist_of_le_ker C K H c hn ε m₀ hr hG hskew hrad ρ ?_ χ
    ((sup_le_sup_left hpower _).trans hχ)
  intro a v
  have ha : leviPreimageCoefficientInclusion C ((G) r) a ∈ Z := ((G) r).inl_mem_center a
  exact (hρ ⟨_, ha⟩ v).trans (congrArg (fun z : ℂˣ => (z : ℂ) • v) (hωε a))

variable (P : ∀ i : Fin B.length,
  KPGenuineLeviSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
    (D (B.size i)).topology ε (S i))

local notation "ρ" =>
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  (FiniteTensor.external fun i => (P i).obj.representation).comp
    (FiniteTensor.productSubgroupCoordinates Mᵢ)

set_option maxHeartbeats 800000 in
include hn mᵢ m₀ hG hskew hrad hpower in
/-- For an external product of irreducible genuine refined Levi representations with
compatible central action on the power tuples, its central coinduction has length `k`.
The square of `k` is the coarse Levi centre-power index times the centre-power index in the
product of the block covers. -/
theorem exists_repLength_refinedPowerCentralCoinduction_eq (hr : 0 < r)
    (hωε : ∀ a, ω ⟨inl ((G) r) a, ((G) r).inl_mem_center a⟩ = ε.val a)
    (hP : ∀ i, letI := (D (B.size i)).topology; (P i).obj.IsIrreducible)
    (ωᵢ : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hωᵢ : ∀ i (z : Subgroup.center ((G) (B.size i)).Extension) (v : (P i).obj),
      letI := (D (B.size i)).topology
      (P i).obj.representation ⟨z, center_le_leviPreimage (S i) _ z.property⟩ v = (ωᵢ i z : ℂ) • v)
    (hcompat : Clifford.CentralDescentCompatible Z φ ωZ ((ρ).comp (Q).subtype)) :
    ∃ k : ℕ, repLength (refinedPowerCentralCoinduction B S K H c m hB ω
        ((ρ).comp (Q).subtype) hcompat) = k ∧
      k * k = (coveredLeviAmbientCenter B ((G) r) ⊔ coveredLeviPowerSubgroup B n ((G) r)).index *
        ((Ẑ) ⊔ N̂).index := by
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  have := finiteIndex_refinedPowerSubgroup B S K H c hn
  have : (coveredLeviPowerSubgroup C n ((G) r)).FiniteIndex :=
    coveredLeviPowerSubgroup_finiteIndex C n ((G) r) hn
  have : (Z ⊔ (φ).range).FiniteIndex := Subgroup.finiteIndex_of_le (hpower.trans le_sup_right)
  have hcomm : ∀ x y : L, x * y * x⁻¹ * y⁻¹ ∈ Z ⊔ (φ).range := fun x y =>
    Subgroup.mem_sup_right (hpower (commutatorElement_mem_coveredLeviPowerSubgroup C n ((G) r) x y))
  have hend := finiteDimensional_finrank_end_refinedExternal_eq B S K H c hn ε D mᵢ P
    hG hskew hrad hP ωᵢ hωᵢ
  have : FiniteDimensional ℂ (IntertwiningMap ((ρ).comp (Q).subtype) ((ρ).comp (Q).subtype)) := hend.1
  have hPirr : Representation.IsIrreducible (ρ) :=
    isIrreducible_refinedExternal B S K H c hn ε D P hP
  have htw (V : Type u) [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ L V)
      (_ : σ.IsIrreducible) (hσ : ∀ (z : Z) (v : V), σ z v = (ωZ z : ℂ) • v)
      (χ : L →* ℂˣ) (hχ : Z ⊔ (φ).range ≤ χ.ker) :
      Nonempty (σ.Equiv (Langlands.twist χ σ)) :=
    nonempty_equiv_twist_fineLevi_of_center B S K H c m hB ω hn ε m₀
      hG hskew hrad hpower hr hωε σ hσ χ hχ
  have hcount := Clifford.exists_repLength_centralCoind_eq (H := M) Z φ
    (coveredLeviAmbientCenter_le_center C ((G) r)) ωZ (ρ) (fineLeviLift B S K H c m)
    (fineLeviLift_conj B S K H c m hB) (exists_fineLeviLift_inv_mul_mem B S K H c m)
    hPirr hcompat hcomm htw
  exact hcount.imp fun _ hk =>
    ⟨hk.1, hk.2.trans (congrArg₂ (· * ·) (index_sup_range_fineLeviPowerMap_eq B S K H c m hB)
      (hend.2.trans (index_sup_blockCoverPowerSubgroup_eq B S K H c)))⟩

end Langlands.KazhdanPatterson
