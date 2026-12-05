import Langlands.Covering.KazhdanPatterson.KPRefinedPowerCentral
import Langlands.Covering.KazhdanPatterson.KPPowerInducingComparison

/-! # Powers of the relative induction and of the block inductions on the power subgroups

Let `B` be a block shape of `r`, `S` a refinement of its blocks and `C = B.flatten S`. The
homomorphism `blockPowerLeviToRefinedPower` regards a tuple of `blockPowerLevi` (the tuples of
determinant-power block elements lying in the covered refined Levis) as a power tuple of the
product of the covered refined Levis. Composed with `fineLeviPowerMap` it is the map
`blockPowerLeviQuotient` into the covered fine Levi
(`fineLeviPowerMap_comp_blockPowerLeviToRefinedPower`, by definition).

`exists_refinedInduction_piEquiv_blockInduction` pulls the equivalence of
`exists_piRepresentation_equiv_metaplecticTensor_comp` back along this homomorphism and induces
it with `Induction.smoothInducedTwistCompPiEquiv`. With `refinedInductionPowerTwistEquiv` and
`blockInductionPowerTwistEquiv`, this gives, for some `k > 0`, an equivalence between `k` copies
of the relative normalized induction `R` of `τB`, restricted to the determinant-power subgroup
and pulled back to the product of the blockwise determinant-power preimages, and
`[L : Z ⊔ φ(Q)]` copies of the external tensor product of the restrictions of the normalized
block inductions of the `τS i`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Clifford (piRepresentation)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : Geometric.BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "C" => B.flatten S
local notation "κ" => fun i => K (B.size i)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "Q" => (blockCoverPowerSubgroup B n κ H c).subgroupOf (Subgroup.pi Set.univ Mᵢ)

/-- A tuple of `blockPowerLevi` as a power tuple of refined Levi elements. -/
def blockPowerLeviToRefinedPower : blockPowerLevi B S (n := n) κ H c →* Q where
  toFun x := ⟨⟨fun i => ((x : ∀ i, powerFactorPreimage B n κ H c i) i : ((G) (B.size i)).Extension),
      fun i _ => x.property i (Set.mem_univ i)⟩,
    (mem_blockCoverPowerSubgroup_iff B n κ H c _).mpr fun i =>
      ((x : ∀ i, powerFactorPreimage B n κ H c i) i).property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The power tuples of `blockPowerLevi`, mapped to the covered fine Levi, give
`blockPowerLeviQuotient`. -/
theorem fineLeviPowerMap_comp_blockPowerLeviToRefinedPower :
    (fineLeviPowerMap B S K H c m hB).comp (blockPowerLeviToRefinedPower B S K H c) =
      blockPowerLeviQuotient B S σ κ H c m hB :=
  rfl

variable (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))
  (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
  (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1) (hm₀ : ∀ g, m₀.cochain g = 1)
  (τS : ∀ i : Fin B.length,
    KPGenuineLeviSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
      (D (B.size i)).topology ε (S i))
  (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))

local notation "η" => fun i j => K ((S i).size j)
local notation "η₀" => fun k => K ((C).size k)
local notation "αᵢ" => nestedRankRep B S K H c ε D α
local notation "φQ" => fineLeviPowerMap B S K H c m hB
local notation "ρS" =>
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  (FiniteTensor.external fun i => (τS i).obj.representation).comp
    (FiniteTensor.productSubgroupCoordinates Mᵢ)

include hm hmᵢ hm₀ in
set_option maxHeartbeats 400000 in
/-- **Powers of the relative induction and of the block inductions.** Under the hypotheses of
`exists_piRepresentation_equiv_metaplecticTensor_comp`, for some `k > 0` the product of `k`
copies of the relative normalized induction of `τB`, restricted to the determinant-power
subgroup and pulled back to the product of the blockwise determinant-power preimages, is
equivalent to the product of `[L : Z ⊔ φ(Q)]` copies of the external tensor product of the
restrictions of the normalized block inductions of the `τS i`. -/
theorem exists_refinedInduction_piEquiv_blockInduction (hr : 0 < r)
    (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
      (G) s (GeneralLinear.Iwasawa.diagonalUnits t, GeneralLinear.Iwasawa.diagonalUnits u) =
        torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hτS : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i)) hn (D (B.size i)) ε
      ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) ((αᵢ) i) (ωS i) (τS i))
    (hα : ∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τB : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε C)
    (hτB : IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε η₀ H c m₀ hA
      (fun k => D ((C).size k)) hC α ω τB)
    (hcompat : RefinedPowerCentralCompatible B S K H c m hB ε D τS ω) :
    letI : TopologicalSpace (σ).Extension := (D r).topology
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    ∃ k : ℕ, 0 < k ∧ Nonempty (Representation.Equiv
      (piRepresentation fun _ : Fin k =>
        ((((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation.comp
          (coveredLeviPowerOpenSubgroup B n σ hn (D r)).toSubgroup.subtype).comp
            (coarsePowerQuotient B σ (D r) hn κ H c m hB)))
      (piRepresentation fun _ : Fin (coveredLeviAmbientCenter C σ ⊔ (φQ).range).index =>
        FiniteTensor.external fun i =>
          ((kpNormalizedInduction ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj
            (τS i)).obj.representation.comp (powerFactorPreimage B n κ H c i).subtype)) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  obtain ⟨k, ⟨e⟩⟩ := exists_piRepresentation_equiv_metaplecticTensor_comp B S K H c m hB hn ε D
    mᵢ m₀ hS hC hm hmᵢ hm₀ τS α hr hG hskew hrad ωS hτS hα ω τB hτB hcompat
  let : IsTopologicalGroup (σ).Extension := (D r).isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup (σ).Extension := (D r).nonarchimedeanGroup
  let : ∀ i, IsTopologicalGroup ((G) (B.size i)).Extension := fun i => (D (B.size i)).isTopologicalGroup
  let : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  let : ∀ i, LocallyCompactSpace ((G) (B.size i)).Extension :=
    fun i => (D (B.size i)).locallyCompactSpace
  let e' : (piRepresentation fun _ : Fin k =>
      τB.obj.representation.comp (blockPowerLeviQuotient B S σ κ H c m hB)).Equiv
      (piRepresentation fun _ : Fin (coveredLeviAmbientCenter C σ ⊔ (φQ).range).index =>
        (FiniteTensor.external fun i => (τS i).obj.representation).comp
          (blockPowerLeviCoordinates B S κ H c)) :=
    Clifford.equivComp e (blockPowerLeviToRefinedPower B S K H c)
  let e'' := Induction.smoothInducedTwistCompPiEquiv
    ((blockPowerHalfModulus B S hn κ H c (fun i => D (B.size i))).comp
      (blockPowerLeviProjection B S hn κ H c (fun i => D (B.size i))))
    (blockPowerLeviProjection B S hn κ H c (fun i => D (B.size i))) e'
  refine ⟨k, ?_, ⟨(Clifford.piRepresentationCongr fun _ =>
    refinedInductionPowerTwistEquiv B S σ (D r) hn κ H c m (fun i => D (B.size i)) hB
      τB.obj).trans (e''.trans (Clifford.piRepresentationCongr fun _ =>
        (blockInductionPowerTwistEquiv B S hn κ H c (fun i => D (B.size i)) ε B.positive
          τS).symm))⟩⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exfalso
    subst hk
    have hirr := isIrreducible_refinedExternal B S K H c hn ε D τS (fun i => (hτS i).1)
    have hnt : Nontrivial (PiTensorProduct ℂ fun i => (τS i).obj) :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ (Subgroup.pi Set.univ Mᵢ))
        (Representation.asModule (ρS))
    have := finiteIndex_sup_range_fineLeviPowerMap B S K H c m hB hn mᵢ m₀ hS hC hm hmᵢ hm₀
    obtain ⟨v, hv⟩ := exists_ne (0 : PiTensorProduct ℂ fun i => (τS i).obj)
    have hc0 := Subgroup.FiniteIndex.index_ne_zero
      (H := coveredLeviAmbientCenter C σ ⊔ (φQ).range)
    have h0 : e.toLinearEquiv.symm (fun _ => v) = e.toLinearEquiv.symm 0 := Subsingleton.elim _ _
    exact hv (congrFun (e.toLinearEquiv.symm.injective h0) ⟨0, Nat.pos_of_ne_zero hc0⟩)
  · exact hk

end Langlands.KazhdanPatterson
