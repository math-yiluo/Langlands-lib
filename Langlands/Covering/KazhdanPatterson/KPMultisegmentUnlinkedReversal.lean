import Langlands.Covering.KazhdanPatterson.KPMultisegmentEnumerationIndependence
import Langlands.Covering.KazhdanPatterson.KPProductExchangeStep
import Langlands.Covering.KazhdanPatterson.KPSegmentWeakLinkOrientation

/-! # Reversing products of pairwise weakly unlinked segments -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- Reversing irreducible inducing factors preserves the existence of an induced
product at the same central character. -/
theorem IsKPInducedProduct.exists_reverse [NeZero n]
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {r : ℕ} (hr : 0 < r) {B : BlockShape r} {hB : 0 < B.length}
    {π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ}
    {P : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε}
    (hP : IsKPInducedProduct hn hA K H c D ε B hB π ω P)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible) :
    ∃ Q, IsKPInducedProduct hn hA K H c D ε B.reverse hB (fun i => π i.rev) ω Q := by
  obtain ⟨m, hm⟩ := hcalc.mapData r hr B
  obtain ⟨hgen, hscalar⟩ := hP.blockScalar m hm hr hπ hcalc.skew hcalc.radical (hcalc.torus r)
  refine hcalc.exists_isKPInducedProduct hr B.reverse hB (fun i => hπ i.rev) hgen (fun a => ?_)
  refine (hscalar a).trans (Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_)
  exact congrArg (kpBlockScalar B π a) (Fin.rev_rev i).symm

namespace KPMultisegmentOrdering

variable {r : ℕ} {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}

/-- The segments in any two distinct positions of the enumeration are weakly unlinked. -/
def IsPairwiseWeaklyUnlinked (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) : Prop :=
  ∀ i j, i ≠ j → ¬ KPCuspidalSegment.IsWeaklyLinked (d.segments i) (d.segments j)

theorem IsPairwiseWeaklyUnlinked.isPrecedenceOrdered (h : d.IsPairwiseWeaklyUnlinked) :
    d.IsPrecedenceOrdered :=
  fun i j hij hp => h i j hij.ne hp.isWeaklyLinked

theorem IsPairwiseWeaklyUnlinked.reverse (h : d.IsPairwiseWeaklyUnlinked) :
    d.reverse.IsPairwiseWeaklyUnlinked :=
  fun i j hij => h i.rev j.rev (fun heq => hij (Fin.revPerm.injective heq))

theorem sameSegments_reverse (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    d.multisegment.SameSegments d.reverse.multisegment := by
  unfold KPMultisegment.SameSegments multisegment
  rw [ofFn_reverse, Multiset.coe_reverse]

/-- A product of chosen representations of pairwise weakly unlinked segments
also realizes the reverse product of its inducing factors, provided the chosen
representations have irreducible products in the unlinked two-segment case. -/
theorem IsPairwiseWeaklyUnlinked.isKPInducedProduct_reverse [NeZero n]
    {R : KPSegmentRepresentationChoice hn hA K H c D ε}
    (h : d.IsPairwiseWeaklyUnlinked) (hR : R.IsCoherent) (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε) (hr : 0 < r)
    {hd : 0 < d.length}
    {π : ∀ i : Fin d.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (d.shape.size i)) (D (d.shape.size i)).topology ε}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ}
    {P : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε}
    (hπ : ∀ i, R (d.segments i) (π i))
    (hP : IsKPInducedProduct hn hA K H c D ε d.shape hd π ω P) :
    IsKPInducedProduct hn hA K H c D ε d.shape.reverse hd (fun i => π i.rev) ω P := by
  obtain ⟨Q, hQ⟩ := hP.exists_reverse hcalc hr fun i => hR.isIrreducible _ _ (hπ i)
  have hP' : d.IsProductOf R ω P := by
    obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
    exact Or.inl ⟨hd, π, hπ, m, τ, hτ, ⟨e.symm⟩⟩
  have hQ' : d.reverse.IsProductOf R ω Q := by
    obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hQ
    exact Or.inl ⟨hd, fun i => π i.rev, fun i => hπ i.rev, m, τ, hτ, ⟨e.symm⟩⟩
  have hassoc : KPProductAssociativityProperty hn hA K H c D ε := by
    intro s C hC S hS φ hφ X hX mS ωS τS hτS mC hB mB ω₀ τC τB hτC hτB hXS
    exact (hcalc.assoc s C hC S hS φ hφ X hX mS ωS τS hτS mC hB mB ω₀ τC τB hτC hτB).2.2 hXS
  obtain ⟨e⟩ := hP'.nonempty_iso_of_sameSegments hR hassoc hcalc.oneBlockProduct hcomm hpair
    (fun hs B => hcalc.mapData _ hs B) hcalc.skew hcalc.radical hcalc.torus hlink hr
    h.isPrecedenceOrdered h.reverse.isPrecedenceOrdered d.sameSegments_reverse hQ'
  exact hQ.of_iso e.symm

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
