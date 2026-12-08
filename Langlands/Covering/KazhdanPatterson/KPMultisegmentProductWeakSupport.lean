import Langlands.Covering.KazhdanPatterson.KPSegmentCosocleHeadSupport
import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupportUnique
import Langlands.Covering.KazhdanPatterson.KPMultisegmentSelectedProducts

/-! # Weak cuspidal supports of irreducible constituents of ordered products -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Generic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection
    ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c)
local notation "𝓡" s:max => KPGenuineSmoothRep (𝒢 s) (LocalSplitData.topology (D s)) ε

/-- The multiset of the weak classes of the members of a cuspidal segment. -/
def KPCuspidalSegment.weakSupportMultiset (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Multiset (KPWeakClass hn K H c D ε) :=
  Multiset.map (fun i : Fin Δ.val.length => Δ.memberWeakClass i) Finset.univ.val

/-- A socle of a segment of either sign with irreducible quasicuspidal base has a weak cuspidal
support given by the weak classes of the inducing word. -/
theorem IsKPSegmentSocle.has_weakCuspidalSupport_of_quasicuspidal_base
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (𝒢 Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    {ω : Subgroup.center (𝒢 Δ.degree).Extension →* ℂˣ} {Z : 𝓡 Δ.degree}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z) :
    IsKPWeakCuspidalSupport hn hA K H c D ε Z
      (kpWeakClassMultiset hn K H c D ε Δ.shape Δ.factors (fun i => Δ.member_isIrreducible i hbase)) := by
  let : TopologicalSpace (𝒢 Δ.degree).Extension := (D Δ.degree).topology
  obtain ⟨m, τ, hτ, hSoc⟩ := hZ
  have hτq := isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct _ (D Δ.degree) hn
    ε Δ.shape Δ.length_pos _ H c m hA _ _ (Δ.factors_quasicuspidal hn hquasi) ω τ hτ
  exact isKPWeakCuspidalSupport_of_datum hn hA K H c D ε Δ.shape Δ.length_pos Z m ω Δ.factors
    (fun i => Δ.member_isIrreducible i hbase) τ hτ hτq
    (SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hSoc)

/-- A cuspidal segment socle has the multiset of its members as weak cuspidal support. -/
theorem IsKPSegmentSocle.has_weakCuspidalSupport
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ} {Z : 𝓡 Δ.val.degree}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) :
    IsKPWeakCuspidalSupport hn hA K H c D ε Z Δ.weakSupportMultiset :=
  hZ.has_weakCuspidalSupport_of_quasicuspidal_base Δ.val Δ.property.1.1 Δ.property.1.2

variable [NeZero n]

/-- With the product calculus in positive total rank, a supplied weak cuspidal support
of an irreducible subrepresentation equals the sum of the supplied weak cuspidal
supports of the irreducible inducing factors. -/
theorem IsKPInducedProduct.weakCuspidalSupport_eq_sum_of_subrepresentation
    (hcalc : KPProductCalculus hn hA K H c D ε) {r : ℕ} (hr : 0 < r)
    {B : BlockShape r} {hB : 0 < B.length}
    {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    {S : Fin B.length → Multiset (KPWeakClass hn K H c D ε)}
    (hS : ∀ i, IsKPWeakCuspidalSupport hn hA K H c D ε (π i) (S i))
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P X : 𝓡 r}
    (hP : IsKPInducedProduct hn hA K H c D ε B hB π ω P)
    (hX : letI := (D r).topology; X.obj.IsIrreducible)
    (hXP : letI := (D r).topology; X.obj.IsSubrepresentation P.obj)
    {T : Multiset (KPWeakClass hn K H c D ε)}
    (hT : IsKPWeakCuspidalSupport hn hA K H c D ε X T) :
    T = ∑ i, S i := by
  choose C hC m ωC ρ hρ τ hτ hτq hEmb hEq using hS
  let Z (i : Fin B.length) := (kpNormalizedInduction (𝒢 (B.size i)) (D (B.size i)) hn ε
    (C i)).obj (τ i)
  have hInd (i : Fin B.length) :
      IsKPInducedProduct hn hA K H c D ε (C i) (hC i) (ρ i) (ωC i) (Z i) :=
    IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct (hτ i)
  have hρq (i : Fin B.length) (j : Fin (C i).length) :
      letI := (D ((C i).size j)).topology
      IsKPQuasicuspidal (𝒢 ((C i).size j)) (D ((C i).size j)) hn (ρ i j).obj.representation :=
    isKPQuasicuspidal_factor_of_kpMetaplecticTensor hn (C i) (𝒢 (B.size i)) (D (B.size i))
      (fun j => K ((C i).size j)) H c (m i) (fun j => D ((C i).size j)) ε hA
      (hC i) (ρ i) (ωC i) (τ i) (hτ i) (hτq i) j (hρ i j)
  rw [hcalc.isKPWeakCuspidalSupport_eq_flatten_anySizes hr hρ hρq hπ hInd hEmb hP hX hXP hT,
    ← sum_singleton_eq_map]
  let cls (q : (i : Fin B.length) × Fin (C i).length) :=
    ({kpWeakClassOf hn K H c D ε (ρ q.1 q.2) (hρ q.1 q.2)} : Multiset _)
  refine (Fintype.sum_equiv finSigmaFinEquiv.symm _ cls (by intro i; rfl)).trans ?_
  refine (Fintype.sum_sigma' (fun i j =>
    ({kpWeakClassOf hn K H c D ε (ρ i j) (hρ i j)} : Multiset _))).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    (sum_singleton_eq_map Finset.univ _).trans (hEq i).symm

/-- With the product calculus in positive total rank, any supplied weak cuspidal support
of an irreducible subrepresentation of an ordered product equals the sum of the segment
weak supports, given a coherent choice with those supports. -/
theorem KPMultisegmentOrdering.IsProductOf.weakCuspidalSupport_eq_sum_of_subrepresentation
    (hcalc : KPProductCalculus hn hA K H c D ε) {r : ℕ} (hr : 0 < r)
    {R : KPSegmentRepresentationChoice hn hA K H c D ε} (hR : R.IsCoherent)
    (hSupport : ∀ Δ π, R Δ π →
      IsKPWeakCuspidalSupport hn hA K H c D ε π Δ.weakSupportMultiset)
    {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P X : 𝓡 r}
    (hP : d.IsProductOf R ω P)
    (hX : letI := (D r).topology; X.obj.IsIrreducible)
    (hXP : letI := (D r).topology; X.obj.IsSubrepresentation P.obj)
    {T : Multiset (KPWeakClass hn K H c D ε)}
    (hT : IsKPWeakCuspidalSupport hn hA K H c D ε X T) :
    T = ∑ i, (d.segments i).weakSupportMultiset := by
  obtain ⟨hd, π, hπ, m, τ, hτ, ⟨e⟩⟩ := hP.exists_of_pos hr
  have hInd : IsKPInducedProduct hn hA K H c D ε d.shape hd π ω P := ⟨m, τ, hτ, ⟨e.symm⟩⟩
  exact hInd.weakCuspidalSupport_eq_sum_of_subrepresentation hcalc hr
    (fun i => hR.isIrreducible _ _ (hπ i)) (fun i => hSupport _ _ (hπ i)) hX hXP hT

end Generic

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "K₀" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K₀ s) (determinantTwist H c)

include hH hψ in
/-- A segment cosocle has the multiset of the weak classes of its members as weak
cuspidal support. -/
theorem IsKPSegmentHead.has_weakCuspidalSupport
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K₀ H c D ε)
    {ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ}
    {L : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε}
    (hL : IsKPSegmentHead hn hA K₀ H c D ε Δ.val ω L) :
    IsKPWeakCuspidalSupport hn hA K₀ H c D ε L Δ.weakSupportMultiset := by
  have hReverse := Δ.val.reverse_isKPSegmentSocle_of_kpHead hζ hn hA H hH c hc ψ hψ D ε
    Δ.property.1.1 Δ.property.1.2 Δ.property.2 ω L hL
  have hSupport := hReverse.has_weakCuspidalSupport_of_quasicuspidal_base Δ.val.reverse
    Δ.property.1.1 Δ.property.1.2
  have hEq := hL.isKPWeakCuspidalSupport_eq hζ H hH hn hA c hc ψ hψ D ε hfac Δ hSupport
  exact (congrArg (IsKPWeakCuspidalSupport hn hA K₀ H c D ε L) hEq).mp hSupport

end Family

end Langlands.KazhdanPatterson
