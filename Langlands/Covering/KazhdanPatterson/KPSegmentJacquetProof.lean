import Langlands.Covering.KazhdanPatterson.KPSegmentSplitJacquet
import Langlands.Covering.KazhdanPatterson.KPSegmentReverse
import Langlands.Covering.KazhdanPatterson.KPSegmentJacquetStatement
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadProof
import Langlands.Covering.KazhdanPatterson.KPSegmentNondivisibleJacquet
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons

/-!
# The Jacquet modules of `Z(Δ)_ω` and `L(Δ)_ω` (Kaplan–Lapid–Zou, Proposition 7.2)

This module proves `KPSegmentJacquetStatement`. For the Kazhdan–Patterson covers defined by the
Hilbert pairing, the pairing is skew with radical the `n`-th powers, the covers have the torus
law, and every block shape admits a comparison with identity cochain. A head `L(Δ)_ω` is a socle
`Z(Δ.reverse)_ω` of the reversed segment, whose step is `-s₀`. The full-word, nondivisible and
divisible-cut formulas then follow from the corresponding statements for segment socles of either
sign.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

section Hilbert

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)

include hζ hH hψ in
/-- For the Kazhdan–Patterson covers defined by the Hilbert pairing, a head `L(Δ)_ω` of a segment
whose irreducible quasicuspidal base has reducibility exponent the step of `Δ` is a socle
`Z(Δ.reverse)_ω` of the reversed segment. -/
theorem KPSegment.reverse_isKPSegmentSocle_of_kpHead
    (D : ∀ s, LocalSplitData (projection
      ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (Δ : KPSegment.{u, u, u} (fun s =>
      (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)) D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal ((steinbergKPCocycle (hc Δ.rank) (ψ Δ.rank) n hn hA H 0).pointwiseMul
        (determinantTwist H c)) (D Δ.rank) hn Δ.base.obj.representation)
    (hexpo : IsKPReducibilityExponent hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε Δ.rank_pos Δ.base Δ.exponent)
    (ω : Subgroup.center ((steinbergKPCocycle (hc Δ.degree) (ψ Δ.degree) n hn hA H 0).pointwiseMul
      (determinantTwist H c)).Extension →* ℂˣ)
    (L : letI := (D Δ.degree).topology; GenuineSmoothRep.{u, u, u}
      (inl ((steinbergKPCocycle (hc Δ.degree) (ψ Δ.degree) n hn hA H 0).pointwiseMul
        (determinantTwist H c))) ε)
    (hL : IsKPSegmentHead hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
      Δ ω L) :
    IsKPSegmentSocle hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
      Δ.reverse ω L :=
  Δ.reverse_isKPSegmentSocle_of_head hn hA _ H c D ε
    (fun m ω τ τ' hτ hτ' => by
      obtain ⟨-, L', h₁, -, h₃⟩ := kpSegmentSocleHead F n hζ hn hA H hH c hc ψ hψ D ε Δ hbase
        hquasi hexpo m ω τ τ' hτ hτ'
      exact ⟨L', h₁, h₃⟩) ω L hL

end Hilbert

set_option maxHeartbeats 8000000 in
/-- Kaplan, Lapid and Zou, Proposition 7.2, the Jacquet module formulas: for a segment
`Δ = [a, b]_ρ` whose irreducible quasicuspidal base `ρ` has reducibility exponent the step of
`Δ`, the normalized Jacquet modules of `Z(Δ)_ω` and `L(Δ)_ω` along the uniform shape are
metaplectic tensor products of the increasing and decreasing families, those along a cut not
divisible by the base rank vanish, and those along a divisible cut are metaplectic tensor products
of the representations `Z` and `L` of the two subsegments. -/
theorem kpSegmentJacquet : KPSegmentJacquetStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε Δ hbase hquasi hexpo ω Z L hZ hL
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  have hmap : ∀ s, 0 < s → ∀ C : BlockShape s, NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun i => K (C.size i)) H c) (G s) (MonoidHom.id _)
      (C.leviEmbedding F) := fun s hs C =>
    kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs C
  have hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1 :=
    fun hs B => ⟨kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs B, fun _ => rfl⟩
  refine ⟨fun m => ⟨?_, ?_⟩, fun l hl hld hd => ?_,
    fun q hq hqm ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ m => ?_, fun q hq hqm ω₁ ω₂ L₁ L₂ hL₁ hL₂ m => ?_⟩
  · -- the full word of `Z(Δ)_ω`
    exact Δ.socle_fullWord hn hA K H c D ε hskew hrad htorus hmap hbase hquasi Δ.exponent hexpo
      (Or.inl rfl) ω Z hZ m
  · -- the full word of `L(Δ)_ω`
    have h := Δ.reverse.socle_fullWord hn hA K H c D ε hskew hrad htorus hmap hbase hquasi
      Δ.exponent hexpo (Or.inr rfl) ω L
      (Δ.reverse_isKPSegmentSocle_of_kpHead hζ hn hA H hH c hc ψ hψ D ε hbase hquasi hexpo ω L
        hL) m
    rw [Δ.reverse_factors] at h
    exact h
  · -- cuts not divisible by the base rank
    exact kpSegmentJacquet_subsingleton_of_not_dvd hn hA K H c D ε Δ hquasi ω Z L hZ hL l hl hld
      hd
  · -- the divisible cut of `Z(Δ)_ω`
    exact Δ.split_jacquet_tensor hn hA K H c ε D q (Δ.length - q) hq (Nat.sub_pos_of_lt hqm)
      (Nat.add_sub_cancel' hqm.le) Δ.start (Δ.start + q) rfl rfl hcmp hskew hrad htorus hbase
      hquasi Δ.exponent hexpo (Or.inl rfl) ω Z hZ ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ m
  · -- the divisible cut of `L(Δ)_ω`, through the reversed segment
    have hstart₁ : (Δ.terminal q hqm).reverse.start = Δ.reverse.start := by
      simp only [KPSegment.reverse, KPSegment.terminal]
      omega
    have hstart₂ : (Δ.initial q hq).reverse.start =
        Δ.reverse.start + ((Δ.length - q : ℕ) : ℤ) := by
      simp only [KPSegment.reverse, KPSegment.initial]
      omega
    exact Δ.reverse.split_jacquet_tensor hn hA K H c ε D (Δ.length - q) q
      (Nat.sub_pos_of_lt hqm) hq (Nat.sub_add_cancel hqm.le) (Δ.terminal q hqm).reverse.start
      (Δ.initial q hq).reverse.start hstart₁ hstart₂ hcmp hskew hrad htorus hbase hquasi
      Δ.exponent hexpo (Or.inr rfl) ω L
      (Δ.reverse_isKPSegmentSocle_of_kpHead hζ hn hA H hH c hc ψ hψ D ε hbase hquasi hexpo ω L
        hL)
      ω₁ ω₂ L₁ L₂
      ((Δ.terminal q hqm).reverse_isKPSegmentSocle_of_kpHead hζ hn hA H hH c hc ψ hψ D ε hbase
        hquasi hexpo ω₁ L₁ hL₁)
      ((Δ.initial q hq).reverse_isKPSegmentSocle_of_kpHead hζ hn hA H hH c hc ψ hψ D ε hbase
        hquasi hexpo ω₂ L₂ hL₂) m

end Langlands.KazhdanPatterson
