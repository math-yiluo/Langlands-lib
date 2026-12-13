import Langlands.Representation.Hecke.LevelHeckePrimeReduction
import Langlands.Representation.Hecke.LevelHeckeSampleWeights
import Mathlib.Algebra.CharP.Frobenius

/-! # From matrix traces to locally constant invariant tests -/

noncomputable section

namespace Langlands.Shimura.LevelHecke

open Filter TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- On each compact set the test can be recovered by pulling back a locally
constant class function along each power of a sufficiently large prime. -/
def HasClassPowerLifts (T : G → ℤ) : Prop :=
  ∀ C : Set G, IsCompact C → ∃ M : ℕ, ∀ p > M, p.Prime → ∀ n : ℕ,
    ∃ U : G → ℤ, IsLocallyConstant U ∧ (∀ g k, U (g * k) = U (k * g)) ∧
      ∀ g ∈ C, U (g ^ p ^ n) = T g

variable [SecondCountableTopology G] {K : CompactOpenLevel G} {d : ℕ}
    {I : Type*} {l : Filter I} [l.NeBot] {D : I → Subgroup K.subgroup}
    [∀ i, Fintype (K.subgroup ⧸ D i)]

local notation "Ω" => DoubleCoset.Quotient (K.subgroup : Set G) K.subgroup

/-- Vanishing traces annihilate the integer weights of every test admitting
class function lifts along large prime powers. -/
theorem MatrixSeparation.cutoff_weights_eq_zero (h : MatrixSeparation K d)
    (hD : ShrinksToOne l D)
    (hi : ∃ B : ℕ, ∀ p > B, p.Prime → ∀ᶠ i in l, ¬p ∣ Fintype.card (K.subgroup ⧸ D i))
    (s : Finset Ω) (z : Ω → ℂ)
    (ht : ∀ m ≤ d*d, ∀ φ : LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ,
      (φ (∑ t ∈ s, z t • heckeAlgebraBasis ℂ K t)).trace = 0)
    {T : G → ℤ} (hT : IsLocallyConstant T) (hlift : HasClassPowerLifts T)
    (N : Subgroup K.subgroup) [N.Normal] [Fintype (K.subgroup ⧸ N)]
    (hn : ∀ g ∈ sampleRegion s, ∀ n : N, T (g * (n.val : G)) = T g) :
    ∑ t ∈ s, integralSampleWeight N (heckeAlgebraBasis ℤ K t) T • z t = 0 := by
  have : CompactSpace K.subgroup := isCompact_iff_compactSpace.mp K.isCompact
  obtain ⟨B, hB⟩ := hi
  obtain ⟨M, hM⟩ := hlift _ (sampleRegion_compact s)
  by_contra hw
  obtain ⟨p, hp, hprime, F, hF, hchar, c, hc, n, he⟩ := h.exists_prime_reduction s z
    (fun t => integralSampleWeight N (heckeAlgebraBasis ℤ K t) T) hw ht (max B M)
  have : Fact p.Prime := ⟨hprime⟩
  have hidx : ∀ᶠ i in l, (Fintype.card (K.subgroup ⧸ D i) : F) ≠ 0 :=
    (hB p ((le_max_left _ _).trans_lt hp) hprime).mono fun _ hi =>
      mt (CharP.cast_eq_zero_iff F p _).mp hi
  obtain ⟨U, hu, hcy, huT⟩ := hM p ((le_max_right _ _).trans_lt hp) hprime n
  have hfix (g : G) : (U g : F) ^ p = (U g : F) := map_intCast (_root_.frobenius F p) _
  have hz := eventually_levelSample_zero_of_pow_mk_eq_zero hD hidx
    (hu.comp (fun z : ℤ => (z : F))) (fun g k => congrArg (Int.cast (R := F)) (hcy g k)) p hfix _ n he
  have hw' := eventually_levelSample_eq_weights N hD hidx s c hT hn
    (fun g => (U (g ^ p ^ n) : F)) (fun g hg => by rw [huT g hg])
  obtain ⟨i, hi, hi'⟩ := (hz.and hw').exists
  simp only [Function.comp_apply] at hi
  exact hc (hi'.symm.trans (by rw [hi, mul_zero]))

/-- For normal sampling subgroups, the complex samples of a trace-zero element
against a test admitting class power lifts eventually vanish. -/
theorem MatrixSeparation.eventually_cutoff_zero (h : MatrixSeparation K d)
    [∀ i, (D i).Normal] (hD : ShrinksToOne l D)
    (hi : ∃ B : ℕ, ∀ p > B, p.Prime → ∀ᶠ i in l, ¬p ∣ Fintype.card (K.subgroup ⧸ D i))
    (a : LevelHeckeAlgebra ℂ K.subgroup)
    (ht : ∀ m ≤ d*d, ∀ φ : LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ,
      (φ a).trace = 0)
    {T : G → ℤ} (hT : IsLocallyConstant T) (hlift : HasClassPowerLifts T) :
    ∀ᶠ i in l, levelSample (D i) a (fun g => (T g : ℂ)) 1 = 0 := by
  let b := heckeAlgebraBasis ℂ K
  let s := (b.repr a).support
  let z : Ω → ℂ := b.repr a
  have ha : ∑ t ∈ s, z t • heckeAlgebraBasis ℂ K t = a := b.linearCombination_repr a
  have hidx : ∀ᶠ i in l, (Fintype.card (K.subgroup ⧸ D i) : ℂ) ≠ 0 :=
    Eventually.of_forall fun i => Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he := hD.eventually_constant hT (sampleRegion_compact s)
  obtain ⟨j, hj⟩ := he.exists
  have hw := h.cutoff_weights_eq_zero hD hi s z (by rw [ha]; exact ht) hT hlift (D j) hj
  filter_upwards [eventually_levelSample_eq_weights (D j) hD hidx s z hT hj
    (fun g => (T g : ℂ)) (fun _ _ => rfl)] with i hi'
  rw [ha, hw] at hi'
  exact (mul_eq_zero.mp hi').resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end Langlands.Shimura.LevelHecke
