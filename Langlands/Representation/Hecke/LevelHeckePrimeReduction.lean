import Langlands.Representation.Hecke.LevelHeckeIntegralForm
import Langlands.RingTheory.MatrixUltraTrace
import Langlands.RingTheory.IntegralCapelli
import Mathlib.Data.Nat.Prime.Infinite

/-! # Prime reduction of the trace condition on a level Hecke algebra -/

noncomputable section

namespace Langlands.Shimura.LevelHecke

open Cardinal Filter TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : CompactOpenLevel G)

/-- Separation of the complex level algebra by matrix representations with a
common bound on their sizes. -/
def MatrixSeparation (d : ℕ) : Prop :=
  ∀ a : LevelHeckeAlgebra ℂ K.subgroup,
    (∀ m ≤ d, ∀ φ : LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ,
      φ a = 0) → a = 0

variable {K} {d : ℕ}

theorem MatrixSeparation.capelli (h : MatrixSeparation K d) (F : Type) [Field F] :
    HasCapelliIdentity F (LevelHeckeAlgebra F K.subgroup) (d*d+1) :=
  (hasCapelliIdentity_of_matrix_separation (K := ℂ) h).of_integral
    (integralMap ℂ K) (integralMap_injective ℂ K) (integralMap F K)
    (heckeAlgebraBasis F K) (heckeAlgebraBasis ℤ K) (integralMap_basis F K)

variable [SecondCountableTopology G]

theorem level_rank_le_aleph0 (F : Type) [Field F] (K : CompactOpenLevel G) :
    Module.rank F (LevelHeckeAlgebra F K.subgroup) ≤ ℵ₀ := by
  have : DiscreteTopology (G ⧸ K.subgroup) := QuotientGroup.discreteTopology K.openSubgroup.isOpen
  have : SecondCountableTopology (G ⧸ K.subgroup) :=
    _root_.Topology.IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  have : Countable (G ⧸ K.subgroup) := separableSpace_iff_countable.mp inferInstance
  have : Countable (DoubleCoset.Quotient (K.subgroup : Set G) K.subgroup) :=
    Countable.of_equiv _ (orbitDoubleCosetEquiv K.subgroup K.subgroup)
  rw [← (heckeAlgebraBasis F K).mk_eq_rank'']
  exact mk_le_aleph0

local notation "Ω" => DoubleCoset.Quotient (K.subgroup : Set G) K.subgroup

private theorem exists_prime_reduction_aux (p : ℕ → ℕ) (hp : ∀ i, i < p i)
    (hprime : ∀ i, (p i).Prime) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, IsAlgClosed (F i)]
    [∀ i, CharP (F i) (p i)] (hF : ∀ i, #(F i) = 𝔠) (h : MatrixSeparation K d)
    (s : Finset Ω) (z : Ω → ℂ) (w : Ω → ℤ)
    (hw : ∑ t ∈ s, w t • z t ≠ 0)
    (ht : ∀ m ≤ d*d, ∀ φ : LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ,
      (φ (∑ t ∈ s, z t • heckeAlgebraBasis ℂ K t)).trace = 0) (N : ℕ) :
    ∃ p > N, p.Prime ∧ ∃ (F : Type) (_ : Field F) (_ : CharP F p) (c : Ω → F),
      (∑ t ∈ s, w t • c t) ≠ 0 ∧ ∃ n : ℕ, TwistedCocentre.mk id
        ((∑ t ∈ s, c t • heckeAlgebraBasis F K t) ^ p ^ n) = 0 := by
  classical
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨q, hq, hz⟩ := exists_complex_ultra F u hu p hp hF
  choose a ha using fun t => hq (z t)
  have hn : ∀ᶠ i in u, ∑ t ∈ s, w t • a t i ≠ 0 := by
    have he : q (∑ t ∈ s, w t • a t) ≠ 0 := by simpa only [map_sum, map_zsmul, ha] using hw
    rw [Ne, hz, ← Ultrafilter.eventually_not] at he
    simpa only [Finset.sum_apply, Pi.smul_apply] using he
  have ht' := eventually_matrix_trace_eq_zero (d := d*d) q hz (heckeAlgebraBasis ℤ K)
    (heckeAlgebraBasis ℂ K) (integralMap ℂ K) (integralMap_basis ℂ K)
    (fun i => LevelHeckeAlgebra (F i) K.subgroup) (fun i => integralMap (F i) K)
    s a (by simpa only [ha] using ht)
  obtain ⟨i, hi, hni, hti⟩ := (((eventually_ge_atTop (max N (d*d))).filter_mono hu).and
    (hn.and ht')).exists
  refine ⟨p i, (le_max_left _ _).trans_lt (hi.trans_lt (hp i)), hprime i,
    F i, inferInstance, inferInstance, fun t => a t i, hni, ?_⟩
  have : Uncountable (F i) := aleph0_lt_mk_iff.mp (by rw [hF]; exact aleph0_lt_continuum)
  have : Fact (p i).Prime := ⟨hprime i⟩
  refine (h.capelli (F i)).exists_pow_mk_eq_zero (level_rank_le_aleph0 _ K)
    ((le_max_right _ _).trans_lt (hi.trans_lt (hp i))) _ ?_
  intro m hm φ _
  have he : (∑ t ∈ s, a t i • integralMap (F i) K (heckeAlgebraBasis ℤ K t)) =
      ∑ t ∈ s, a t i • heckeAlgebraBasis (F i) K t := by
    exact Finset.sum_congr rfl fun t _ => congrArg (fun x => a t i • x) (integralMap_basis (F i) K t)
  rw [← he]
  exact hti m hm φ

/-- At arbitrarily large prime characteristics one can preserve nonvanishing of
one integral linear combination of the coefficients while making a Frobenius
power of the Hecke element vanish in the additive cocentre. -/
theorem MatrixSeparation.exists_prime_reduction (h : MatrixSeparation K d)
    (s : Finset Ω) (z : Ω → ℂ) (w : Ω → ℤ)
    (hw : ∑ t ∈ s, w t • z t ≠ 0)
    (ht : ∀ m ≤ d*d, ∀ φ : LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ,
      (φ (∑ t ∈ s, z t • heckeAlgebraBasis ℂ K t)).trace = 0) (N : ℕ) :
    ∃ p > N, p.Prime ∧ ∃ (F : Type) (_ : Field F) (_ : CharP F p) (c : Ω → F),
      (∑ t ∈ s, w t • c t) ≠ 0 ∧ ∃ n : ℕ, TwistedCocentre.mk id
        ((∑ t ∈ s, c t • heckeAlgebraBasis F K t) ^ p ^ n) = 0 := by
  classical
  choose p hp hprime using fun i : ℕ => Nat.exists_infinite_primes (i+1)
  have : ∀ i, Fact (p i).Prime := fun i => ⟨hprime i⟩
  let F (i : ℕ) := LargePrimeField (p i)
  exact exists_prime_reduction_aux p hp hprime F (fun i => mk_largePrimeField (p i)) h s z w hw ht N

end Langlands.Shimura.LevelHecke
