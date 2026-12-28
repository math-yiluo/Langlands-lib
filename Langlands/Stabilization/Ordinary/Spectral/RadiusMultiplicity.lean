import Langlands.Stabilization.Ordinary.Spectral.RadiusValidation
import Langlands.Stabilization.Ordinary.Spectral.RadiusPacket
import Langlands.Stabilization.Coefficient.SL2CoefficientProof

/-! # Relative and normalized multiplicities in an ordinary SL₂ packet -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral
open Langlands.Stabilization.Spectral.Examples Langlands.Stabilization.Coefficient

namespace Langlands.Stabilization.Ordinary.Spectral.FixedRadius

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I} {B : AdelicEndoscopicFamily.{v,w,v',w',u} S}
  {V : Finset (FinitePlace F)} {ν : CanonicalInfinitesimalCharacter F G D.smooth}
  {c : K.Character V} (X : SL2Packet B ν c)

/-- The predicted ordinary count, extended by zero off this packet. -/
def packetMultiplicity : I → ℕ :=
  X.members.indicator fun i => if X.pairing i = 1 then X.d else 0

theorem packet_torus {a : B.J} (ha : a ∈ B.E V) (hne : a ≠ X.data 1) :
    B.weight a = 1/4 := by
  let Y := X.tori a ha hne
  obtain ⟨hg, hh, hj, _, _, hu, hδ, _⟩ := (sl2Coefficient Y.L Y.quadratic).2 Y.model Y.chart
  have he := Y.automorphisms
  unfold autComponentOrder at he hu
  unfold AdelicEndoscopicFamily.weight mwCoefficient k
  rw [Y.determinant, hj, he, hu, Y.sourceKernel, hh, Y.targetKernel, hg, Y.centres, hδ]
  norm_num

private theorem signed_sum {P : DiscreteSource.{v,w,v',w'} S} {i : I} {n : ℕ} {z : ℂˣ}
    (h : SignedRows P ν c i n z) : P.transferredPart V ν c i = n * (z : ℂ) := by
  obtain ⟨U, m, hm, hu, he⟩ := h
  let f (p : P.Pair V) := if P.MapsTo ν c p then P.rows.coeff V p.1 p.2 i else 0
  have hout (p : P.Pair V) (hp : p ∉ U) : f p = 0 := by
    by_cases hy : P.MapsTo ν c p
    · simp only [f, hy, ↓reduceIte, he p hy, hp]
    · simp [f, hy]
  have hs : Summable f := summable_of_hasFiniteSupport
    (U.finite_toSet.subset fun p hp => Classical.byContradiction fun hn => hp (hout p hn))
  calc
    _ = ∑' p, f p := by
      rw [hs.tsum_prod]
      unfold DiscreteSource.transferredPart
      refine tsum_congr fun a => tsum_congr fun b => ?_
      by_cases hy : P.MapsTo ν c (a,b)
      · unfold DiscreteSource.MapsTo at hy
        simp only [f, DiscreteSource.MapsTo, hy]
      · unfold DiscreteSource.MapsTo at hy
        simp only [f, DiscreteSource.MapsTo, hy, ↓reduceIte]
    _ = ∑ p ∈ U, f p := tsum_eq_sum hout
    _ = ∑ p ∈ U, (m p : ℂ) * (z : ℂ) := by
      exact Finset.sum_congr rfl fun p hp => by simp [f, hu p hp, he p (hu p hp), hp]
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, hm]

private theorem proper_term {i : I} (hi : i ∈ X.members) {x : X.C} (hx : x ≠ 1) :
    B.weight (X.data x) * (B.source (X.data x)).transferredPart V ν c i =
      (X.d : ℂ) / Fintype.card X.C * (X.pairing i x : ℂ) := by
  rw [packet_torus X (X.displayed x) (X.data.injective.ne hx), signed_sum (X.rows i hi x hx)]
  have hgt : 1 < Fintype.card X.C := Fintype.one_lt_card_iff_nontrivial.mpr ⟨x, 1, hx⟩
  rcases X.order with h|h|h
  · exact (ne_of_gt hgt h).elim
  · norm_num [h, SL2Packet.pairing]
    ring
  · norm_num [h, SL2Packet.pairing]
    ring

/-- Before the principal row is normalized, the deviation from the component
average is exactly its deviation from the trivial summand of that average. -/
theorem pair_deviation {i : I} (hi : i ∈ X.members) :
    B.atPair V ν c i - packetAverage X i =
      (B.source (X.data 1)).transferredPart V ν c i - (X.d : ℂ) / Fintype.card X.C := by
  let f (a : B.J) := B.weight a * (B.source a).transferredPart V ν c i
  let p := (B.source (X.data 1)).transferredPart V ν c i
  let q := (X.d : ℂ) / Fintype.card X.C
  have hs : Finset.univ.map X.data ⊆ B.E V := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
    exact X.displayed x
  have hzero (a : B.J) (ha : a ∈ B.E V) (hne : a ∉ Finset.univ.map X.data) : f a = 0 := by
    have hn : a ∉ Set.range X.data := by
      rintro ⟨x, rfl⟩
      exact hne (Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩)
    have hz : SignedRows (B.source a) ν c i 0 1 :=
      ⟨∅, fun _ => 0, by simp, by simp, fun b hb => by simp [X.others i hi a ha hn b hb]⟩
    simp [f, signed_sum hz]
  have hterm (x : X.C) :
      f (X.data x) = (if x = 1 then p - q else 0) + q * (X.pairing i x : ℂ) := by
    by_cases hx : x = 1
    · simp [hx, f, p, X.principal]
    · rw [ite_eq_right hx, zero_add]
      exact proper_term X hi hx
  have he : B.atPair V ν c i = ∑ a ∈ B.E V, f a := by
    simp only [AdelicEndoscopicFamily.atPair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
  rw [he, ← Finset.sum_subset hs hzero, Finset.sum_map,
    Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib, ← Finset.mul_sum,
    packetAverage, Set.indicator_of_mem hi]
  simp [p, q]

private theorem average_character {C : Type} [CommGroup C] [Fintype C] (χ : C →* ℂˣ)
    (n : ℕ) : (n : ℂ) / Fintype.card C * ∑ x, (χ x : ℂ) =
      ((if χ = 1 then n else 0 : ℕ) : ℂ) := by
  by_cases h : χ = 1
  · have hn : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [h, div_mul_cancel₀ _ hn]
  obtain ⟨x, hx⟩ : ∃ x, (χ x : ℂ) ≠ 1 := by
    by_contra! he
    exact h (MonoidHom.ext fun x => Units.ext (he x))
  have ht := Equiv.sum_comp (Equiv.mulLeft x) (fun y => (χ y : ℂ))
  change ∑ y, (χ (x * y) : ℂ) = ∑ y, (χ y : ℂ) at ht
  simp only [map_mul, Units.val_mul, ← Finset.mul_sum] at ht
  have hz : (∑ y, (χ y : ℂ)) = 0 := by
    apply (mul_eq_zero.mp (show ((χ x : ℂ) - 1) * ∑ y, (χ y : ℂ) = 0 by
      rw [sub_mul, one_mul, ht, sub_self])).resolve_left (sub_ne_zero.mpr hx)
  simp [h, hz]

theorem average_eq_count (i : I) : packetAverage X i = (packetMultiplicity X i : ℂ) := by
  by_cases hi : i ∈ X.members
  · rw [packetAverage, packetMultiplicity, Set.indicator_of_mem hi, Set.indicator_of_mem hi]
    exact average_character (X.pairing i) X.d
  · simp [packetAverage, packetMultiplicity, hi]

variable [IsAffineHom G.X.hom] {N : AdelicSpectralNorms D} {d : I → ℂ} {t : ℝ}

theorem Identity.packet_deviation (h : Identity B N d t) (hb : B.Inputs N)
    (hd : S.IsSemiFinite N d) (hV : ram ⊆ V) (ht : N.imaginarySize ν = t)
    {i : I} (hi : i ∈ X.members) :
    d i - packetMultiplicity X i =
      (B.source (X.data 1)).transferredPart V ν c i - (X.d : ℂ) / Fintype.card X.C := by
  obtain ⟨hc, hν⟩ := X.labels i hi
  have he := congrFun ((identity_iff_pairs hb hd).mp h V hV ν ht c) i
  have hp : d i = B.atPair V ν c i := by
    simpa [AdelicSpectrum.part, AdelicSpectrum.infinitesimalPart, hc, hν] using he
  rw [hp, ← average_eq_count, pair_deviation X hi]

theorem Identity.relative (h : Identity B N d t) (hb : B.Inputs N)
    (hd : S.IsSemiFinite N d) (hV : ram ⊆ V) (ht : N.imaginarySize ν = t)
    {i k : I} (hi : i ∈ X.members) (hk : k ∈ X.members) :
    d i - packetMultiplicity X i = d k - packetMultiplicity X k := by
  rw [h.packet_deviation X hb hd hV ht hi, h.packet_deviation X hb hd hV ht hk, X.stable i hi k hk]

/-- One verified multiplicity anywhere on the packet fixes the common offset. -/
theorem Identity.normalized (h : Identity B N d t) (hb : B.Inputs N)
    (hd : S.IsSemiFinite N d) (hV : ram ⊆ V) (ht : N.imaginarySize ν = t)
    {k : I} (hk : k ∈ X.members) (base : d k = packetMultiplicity X k) :
    (∀ a ∈ B.E V, a ≠ X.data 1 → B.weight a = 1/4) ∧
    (∀ i ∈ X.members, (B.source (X.data 1)).transferredPart V ν c i =
      (X.d : ℂ) / Fintype.card X.C ∧ d i = packetAverage X i) ∧
    ∀ f : D.Test, (Function.support (fun i => packetAverage X i * (S.rep i).character f)).Finite ∧
      HasSum (fun i => packetAverage X i * (S.rep i).character f)
        (S.trace (X.members.indicator d) f) := by
  have ha (i : I) (hi : i ∈ X.members) : d i = packetAverage X i := by
    rw [average_eq_count, ← sub_eq_zero, h.relative X hb hd hV ht hi hk, base, sub_self]
  refine ⟨fun _ ha' => packet_torus X ha', fun i hi => ⟨?_, ha i hi⟩, packet_trace X hd ha⟩
  rw [← sub_eq_zero, ← h.packet_deviation X hb hd hV ht hi, ha i hi, average_eq_count, sub_self]

/-- A packet containing a member with nontrivial pairing has a unique
nonnegative common excess when the discrete coefficients count occurrences. -/
theorem Identity.excess (h : Identity B N d t) (hb : B.Inputs N) (hd : S.IsSemiFinite N d)
    (hV : ram ⊆ V) (ht : N.imaginarySize ν = t) (m : I → ℕ)
    (counts : ∀ i ∈ X.members, d i = m i)
    {k : I} (hk : k ∈ X.members) (hn : X.pairing k ≠ 1) :
    ∃! b : ℕ, ∀ i ∈ X.members, m i = b + packetMultiplicity X i := by
  have hz : packetMultiplicity X k = 0 := by simp [packetMultiplicity, hk, hn]
  refine ⟨m k, fun i hi => ?_, fun b he => ?_⟩
  · have he := h.relative X hb hd hV ht hi hk
    rw [counts i hi, counts k hk, hz, Nat.cast_zero, sub_zero, sub_eq_iff_eq_add] at he
    exact_mod_cast he
  · simpa [hz] using (he k hk).symm

/-- For ordinary counts the normalized formula is equivalent to agreement at a
single member, provided the packet is inhabited. -/
theorem Identity.ordinary_counts (h : Identity B N d t) (hb : B.Inputs N)
    (hd : S.IsSemiFinite N d) (hV : ram ⊆ V) (ht : N.imaginarySize ν = t)
    (m : I → ℕ) (counts : ∀ i ∈ X.members, d i = m i) (hne : X.members.Nonempty) :
    (∀ i ∈ X.members, m i = if X.pairing i = 1 then X.d else 0) ↔
      ∃ i ∈ X.members, m i = if X.pairing i = 1 then X.d else 0 := by
  constructor
  · obtain ⟨i, hi⟩ := hne
    exact fun hall => ⟨i, hi, hall i hi⟩
  · rintro ⟨k, hk, he⟩ i hi
    have hz : d k = packetMultiplicity X k := by
      rw [counts k hk, he, packetMultiplicity, Set.indicator_of_mem hk]
    have hp := h.relative X hb hd hV ht hi hk
    rw [hz, sub_self, sub_eq_zero, counts i hi, packetMultiplicity, Set.indicator_of_mem hi] at hp
    exact_mod_cast hp

end Langlands.Stabilization.Ordinary.Spectral.FixedRadius

#check Langlands.Stabilization.Ordinary.Spectral.FixedRadius.packetMultiplicity
