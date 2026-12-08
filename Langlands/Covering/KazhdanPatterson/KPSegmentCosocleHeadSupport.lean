import Langlands.Covering.KazhdanPatterson.KPSegmentBaseAvoidance
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadSupport
import Langlands.Covering.KazhdanPatterson.KPSegmentJacquetProof
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut
import Langlands.Covering.KazhdanPatterson.KPTripleSupportMatrix

/-! # The final weak class of a segment occurs in every Jacquet head of its cosocle

The cosocle is a socle for the reversed segment, so its full weak cuspidal support
is the multiset of weak classes of the members. By Kaplan, Lapid and Zou,
Proposition 7.2, a nonzero two-block Jacquet module has the cosocle of the
terminal subsegment as its first factor. That subsegment has the same final
weak class as the original segment.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Signed

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "G" => fun r => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c)

/-- Every weak cuspidal support of a segment socle is the multiset of the weak classes of
its members when the base is irreducible and quasicuspidal. The step may have either sign. -/
theorem IsKPSegmentSocle.isKPWeakCuspidalSupport_eq_of_quasicuspidal_base
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} G D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    {ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε Z S) :
    S = Multiset.map (fun i => kpWeakClassOf hn K H c D ε (Δ.factors i)
      (Δ.member_isIrreducible i hbase)) Finset.univ.val := by
  let := (D Δ.degree).topology
  obtain ⟨m, τ, hτ, hsoc⟩ := hZ
  have hcusp := isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct _ (D Δ.degree) hn
    ε Δ.shape Δ.length_pos _ H c m hA _ _ (Δ.factors_quasicuspidal hn hquasi) ω τ hτ
  exact IsKPWeakCuspidalSupport.eq_of_size_eq hn hA K H c D ε hfac Δ.rank_pos Δ.shape
    Δ.length_pos (fun _ => rfl) Z hsoc.1 m ω Δ.factors
    (fun i => Δ.member_isIrreducible i hbase) τ hτ hcusp
    (SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hsoc) hS

/-- A socle of a segment of either sign with quasicuspidal base has zero Jacquet module
along a two-block cut with first block size not divisible by the base rank. -/
private theorem IsKPSegmentSocle.jacquet_subsingleton_of_not_dvd
    (Δ : KPSegment.{u, u, u} G D ε)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    {ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z)
    {b t : ℕ} (hb : 0 < b) (ht : 0 < t) (h : b + t = Δ.degree) (hnd : ¬ Δ.rank ∣ b) :
    letI := (D Δ.degree).topology
    Subsingleton
      ((kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε (BlockShape.ofPair b t hb ht h)).obj Z).obj :=
    by
  let := (D Δ.degree).topology
  obtain ⟨m, τ, hτ, hsoc⟩ := hZ
  have hcusp := isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct _ (D Δ.degree) hn
    ε Δ.shape Δ.length_pos _ H c m hA _ _ (Δ.factors_quasicuspidal hn hquasi) ω τ hτ
  obtain ⟨f, hf⟩ := SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hsoc
  exact kpNormalizedJacquet_subquotient_subsingleton_of_not_dvd (G Δ.degree) (D Δ.degree) hn
    Δ.shape (BlockShape.ofPair b t hb ht h) (fun _ => dvd_refl _) ⟨(0 : Fin 2), hnd⟩ ε τ Z hcusp
    (SmoothRep.isSubquotient_iff_exists.mpr ⟨Z.obj, f, 𝟙 Z.obj, hf, Function.surjective_id⟩)

/-- The weak class of the member at offset `length - 1`. -/
def KPCuspidalSegment.lastMemberWeakClass (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    KPWeakClass hn K H c D ε :=
  Δ.memberWeakClass (Δ.val.length - 1)

/-- A nonempty terminal subsegment has the same last weak class as the whole segment. -/
theorem KPCuspidalSegment.lastMemberWeakClass_terminal
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) {q : ℕ} (hq : q < Δ.val.length) :
    (Δ.terminal q hq).lastMemberWeakClass = Δ.lastMemberWeakClass := by
  have hindex : q + (Δ.val.length - q - 1) = Δ.val.length - 1 := by omega
  apply kpWeakClassOf_eq_of_heq hn K H c D ε rfl
  apply heq_of_eq
  change (Δ.val.terminal q hq).member (Δ.val.length - q - 1) =
    Δ.val.member (Δ.val.length - 1)
  exact (Δ.val.terminal_member q hq _).trans (congrArg Δ.val.member hindex)

end Signed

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
/-- Every weak cuspidal support of the cosocle of a cuspidal segment is the multiset of the
weak classes of its members. -/
theorem IsKPSegmentHead.isKPWeakCuspidalSupport_eq
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K₀ H c D ε)
    {ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ}
    {L : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε}
    (hL : IsKPSegmentHead hn hA K₀ H c D ε Δ.val ω L)
    {S : Multiset (KPWeakClass hn K₀ H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K₀ H c D ε L S) :
    S = Multiset.map (fun i : Fin Δ.val.shape.length => Δ.memberWeakClass i) Finset.univ.val := by
  have hReverse := Δ.val.reverse_isKPSegmentSocle_of_kpHead hζ hn hA H hH c hc ψ hψ D ε
    Δ.property.1.1 Δ.property.1.2 Δ.property.2 ω L hL
  refine (hReverse.isKPWeakCuspidalSupport_eq_of_quasicuspidal_base hfac Δ.val.reverse
    Δ.property.1.1 Δ.property.1.2 hS).trans ?_
  trans Multiset.map (fun i : Fin Δ.val.shape.length => Δ.memberWeakClass (Fin.revPerm i))
    Finset.univ.val
  · congr 1
    funext i
    have hindex : (Fin.revPerm i : Fin Δ.val.shape.length).val = Δ.val.length - 1 - i := by
      change Δ.val.length - (↑i + 1) = _
      omega
    apply kpWeakClassOf_eq_of_heq hn K₀ H c D ε rfl
    apply heq_of_eq
    change Δ.val.reverse.member i = Δ.val.member (Fin.revPerm i)
    exact (Δ.val.reverse_member i i.isLt).trans (congrArg Δ.val.member hindex.symm)
  · let f (i : Fin Δ.val.shape.length) := Δ.memberWeakClass i
    let e : Equiv.Perm (Fin Δ.val.shape.length) := Fin.revPerm
    exact (Multiset.map_map f e Finset.univ.val).symm.trans
      (congrArg (Multiset.map f) (Multiset.map_univ_val_equiv e))

include hH hψ in
/-- The last weak class of a segment lies in every weak cuspidal support of its cosocle. -/
theorem IsKPSegmentHead.lastMemberWeakClass_mem
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K₀ H c D ε)
    {ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ}
    {L : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε}
    (hL : IsKPSegmentHead hn hA K₀ H c D ε Δ.val ω L)
    {S : Multiset (KPWeakClass hn K₀ H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K₀ H c D ε L S) :
    Δ.lastMemberWeakClass ∈ S := by
  let i : Fin Δ.val.shape.length := ⟨Δ.val.length - 1, by
    exact Nat.sub_lt Δ.val.length_pos Nat.zero_lt_one⟩
  have hmem : Δ.lastMemberWeakClass ∈
      Multiset.map (fun i : Fin Δ.val.shape.length => Δ.memberWeakClass i) Finset.univ.val :=
    Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  exact (hL.isKPWeakCuspidalSupport_eq hζ H hH hn hA c hc ψ hψ D ε hfac Δ hS).symm ▸ hmem

private theorem forall_pair_cases_of_dvd_terminal {N r l : ℕ} (hN : N = l * r)
    {P : ∀ b t : ℕ, 0 < b → 0 < t → b + t = N → Prop}
    (hdvd : ∀ q : ℕ, 0 < q → q < l → ∀ (hb : 0 < (l - q) * r) (ht : 0 < q * r)
      (h : (l - q) * r + q * r = N), P ((l - q) * r) (q * r) hb ht h)
    (hnd : ∀ (b t : ℕ) (hb : 0 < b) (ht : 0 < t) (h : b + t = N), ¬ r ∣ b → P b t hb ht h) :
    ∀ (b t : ℕ) (hb : 0 < b) (ht : 0 < t) (h : b + t = N), P b t hb ht h := by
  intro b t hb ht h
  refine forall_pair_cases_of_dvd hN
    (P := fun t b ht hb h' => P b t hb ht ((Nat.add_comm _ _).trans h')) ?_ ?_ t b ht hb
    ((Nat.add_comm _ _).trans h)
  · exact fun q hq hqm ht hb h' => hdvd q hq hqm hb ht ((Nat.add_comm _ _).trans h')
  · intro t b ht hb h' hnDt
    have hsum : r ∣ b + t := by
      rw [Nat.add_comm b, h', hN]
      exact dvd_mul_left _ _
    exact hnd b t hb ht ((Nat.add_comm _ _).trans h') fun hdb =>
      hnDt ((Nat.dvd_add_iff_right hdb).mpr hsum)

include hH hψ in
/-- The last weak class of a cuspidal segment occurs in every Jacquet head of its
cosocle for the Hilbert-pairing Kazhdan–Patterson family. -/
theorem IsKPSegmentHead.kpJacquetHeadContains_lastMemberWeakClass
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K₀ H c D ε)
    {ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ}
    {L : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε}
    (hL : IsKPSegmentHead hn hA K₀ H c D ε Δ.val ω L) :
    KPJacquetHeadContains hn hA K₀ H c D ε L Δ.lastMemberWeakClass := by
  have hReverse := Δ.val.reverse_isKPSegmentSocle_of_kpHead hζ hn hA H hH c hc ψ hψ D ε
    Δ.property.1.1 Δ.property.1.2 Δ.property.2 ω L hL
  refine ⟨fun S hS => hL.lastMemberWeakClass_mem hζ H hH hn hA c hc ψ hψ D ε hfac Δ hS,
    forall_pair_cases_of_dvd_terminal (r := Δ.val.rank) (l := Δ.val.length) rfl ?_ ?_⟩
  · intro q hq hqm hb ht h σ hsub σ₁ σ₂ hσ₁ hσ₂ m ω' hσ S hS
    obtain ⟨ω₁, -, L₁, -, hL₁⟩ := KPCuspidalSegment.exists_socle_head_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead (Δ.terminal q hqm)
    obtain ⟨ω₂, -, L₂, -, hL₂⟩ := KPCuspidalSegment.exists_socle_head_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead (Δ.initial q hq)
    have hStart₁ : (Δ.val.terminal q hqm).reverse.start = Δ.val.reverse.start := by
      simp only [KPSegment.reverse, KPSegment.terminal]
      omega
    have hStart₂ : (Δ.val.initial q hq).reverse.start =
        Δ.val.reverse.start + ((Δ.val.length - q : ℕ) : ℤ) := by
      simp only [KPSegment.reverse, KPSegment.initial]
      omega
    have hCompare {s : ℕ} (hs : 0 < s) (B : BlockShape s) :
        ∃ m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle B (fun i => K₀ (B.size i)) H c) (G s)
          (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1 :=
      ⟨kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs B, fun _ => rfl⟩
    have hT := Δ.val.reverse.split_jacquet_tensor hn hA K₀ H c ε D (Δ.val.length - q) q
      (Nat.sub_pos_of_lt hqm) hq (Nat.sub_add_cancel hqm.le) (Δ.val.terminal q hqm).reverse.start
      (Δ.val.initial q hq).reverse.start hStart₁ hStart₂ hCompare (kpHilbertPairing_skew hζ H hH)
      (kpHilbertPairing_radical hζ H hH) (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ)
      Δ.property.1.1 Δ.property.1.2 Δ.val.exponent Δ.property.2 (Or.inr rfl) ω L hReverse
      ω₁ ω₂ L₁ L₂
      ((Δ.val.terminal q hqm).reverse_isKPSegmentSocle_of_kpHead hζ hn hA H hH c hc ψ hψ D ε
        Δ.property.1.1 Δ.property.1.2 Δ.property.2 ω₁ L₁ hL₁)
      ((Δ.val.initial q hq).reverse_isKPSegmentSocle_of_kpHead hζ hn hA H hH c hc ψ hψ D ε
        Δ.property.1.1 Δ.property.1.2 Δ.property.2 ω₂ L₂ hL₂) m
    have hI₁ := hL₁.choose_spec.choose_spec.2.1
    have hI₂ := hL₂.choose_spec.choose_spec.2.1
    let B := BlockShape.ofPair ((Δ.val.length - q) * Δ.val.rank) (q * Δ.val.rank) hb ht h
    let J := (kpNormalizedJacquet (G Δ.val.degree) (D Δ.val.degree) hn ε B).obj L
    have hWeak := isKPWeaklyEquivalent_fst_of_isSubquotient
      (hn := hn) (hA := hA) (K := K₀) (H := H) (c := c) (D := D) (ε := ε)
      hfac hb ht h (J := J) (σ := σ) (m := m) (m' := m) (ω := ω) (ω' := ω')
      (π₁ := L₁) (π₂ := L₂) (σ₁ := σ₁) (σ₂ := σ₂)
      hI₁ hI₂ hσ₁ hσ₂ hT hσ hsub
    have hS₁ := IsKPWeakCuspidalSupport.of_isKPWeaklyEquivalent hWeak hS
    have hMem := hL₁.lastMemberWeakClass_mem hζ H hH hn hA c hc ψ hψ D ε hfac
      (Δ.terminal q hqm) hS₁
    exact Δ.lastMemberWeakClass_terminal hqm ▸ hMem
  · intro b t hb ht h hnd σ hsub σ₁ σ₂ hσ₁ hσ₂ m ω' hσ S hS
    let : TopologicalSpace (G Δ.val.degree).Extension := (D Δ.val.degree).topology
    exact (not_subsingleton_of_isSubquotient_of_isIrreducible hσ.1 hsub
      (hReverse.jacquet_subsingleton_of_not_dvd Δ.val.reverse Δ.property.1.2 hb ht h hnd)).elim

end Family

end Langlands.KazhdanPatterson
