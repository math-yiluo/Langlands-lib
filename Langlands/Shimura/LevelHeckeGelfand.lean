import Langlands.Shimura.LevelHeckeAlgebra

/-! # Gelfand's criterion for the commutativity of a level Hecke algebra

Let `L` be a subgroup of a group `G` and `ι : G → G` an involutive anti-automorphism that
preserves `L` and maps every element `g` into its double coset `L g L`. Then the Hecke algebra
`LevelHecke.LevelHeckeAlgebra R L` is commutative for every commutative ring `R`. No topology,
compactness or measure is involved: the structure constants of the coset convolution are
compared directly. See `LevelHeckeGelfand.md`.
-/

noncomputable section

universe t v

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

open Langlands.Induction

variable {G : Type v} [Group G] {R : Type t} [CommRing R] {L : Subgroup G}

private abbrev cosetFunction (a : LevelHeckeAlgebra R L) : G ⧸ L →₀ R :=
  (show HeckeSpace R L L from a).1

/-- The value of `a ∈ R[G/L]^L` at the coset `g L`. -/
private def cosetValue (a : LevelHeckeAlgebra R L) (g : G) : R :=
  cosetFunction a (g : G ⧸ L)

private theorem cosetValue_mul_right (a : LevelHeckeAlgebra R L) (g : G) {l : G} (hl : l ∈ L) :
    cosetValue a (g * l) = cosetValue a g := by
  unfold cosetValue
  rw [QuotientGroup.mk_mul_of_mem g hl]

private theorem cosetValue_mul_left (a : LevelHeckeAlgebra R L) (g : G) {l : G} (hl : l ∈ L) :
    cosetValue a (l * g) = cosetValue a g := by
  have h := congrArg (fun φ : G ⧸ L →₀ R => φ ((l * g : G) : G ⧸ L))
    ((a : HeckeSpace R L L).property ⟨l, hl⟩)
  change permutation R G (G ⧸ L) R l (cosetFunction a)
    ((l * g : G) : G ⧸ L) = _ at h
  rw [permutation_apply, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_left] at h
  exact h.symm

private theorem cosetValue_mul (a b : LevelHeckeAlgebra R L) (z : G) :
    cosetValue (a * b) z =
      (cosetFunction a).sum fun q r => r * cosetValue b ((Quotient.out q : G)⁻¹ * z) :=
  heckeMul_apply L L L (show HeckeSpace R L L from a) (show HeckeSpace R L L from b) (z : G ⧸ L)

/-- **Gelfand's criterion.** If `ι` is an involutive anti-automorphism of `G` that preserves
`L` and maps every `g` into `L g L`, then the Hecke algebra of `L` is commutative. -/
def LevelHeckeGelfandStatement (R : Type t) [CommRing R] (L : Subgroup G) : Prop :=
  ∀ (ι : G → G), (∀ x y, ι (x * y) = ι y * ι x) → (∀ x, ι (ι x) = x) →
    (∀ l ∈ L, ι l ∈ L) → (∀ g, ∃ l₁ ∈ L, ∃ l₂ ∈ L, ι g = l₁ * g * l₂) →
    ∀ a b : LevelHeckeAlgebra R L, a * b = b * a

/-- The criterion over a commutative coefficient ring follows by reindexing the coset sum. -/
theorem LevelHeckeAlgebra.mul_comm_of_antiInvolution : LevelHeckeGelfandStatement R L := by
  intro ι hmul hinv hL hdc a b
  have h1 : ι 1 = 1 := by
    have h := hmul 1 1
    rw [mul_one] at h
    exact mul_eq_left.mp h.symm
  have hι_inv : ∀ x, ι x⁻¹ = (ι x)⁻¹ := fun x => by
    rw [eq_inv_iff_mul_eq_one, ← hmul, mul_inv_cancel, h1]
  have hF : ∀ (c : LevelHeckeAlgebra R L) (g : G), cosetValue c (ι g) = cosetValue c g := by
    intro c g
    obtain ⟨l₁, hl₁, l₂, hl₂, h⟩ := hdc g
    rw [h, cosetValue_mul_right c _ hl₂, cosetValue_mul_left c _ hl₁]
  have hval : ∀ (c : LevelHeckeAlgebra R L) (q : G ⧸ L),
      (cosetFunction c) q = cosetValue c (Quotient.out q) := by
    intro c q
    unfold cosetValue
    rw [QuotientGroup.out_eq']
  -- The structure constants of `b * a` at `z` and of `a * b` at `ι z` agree.
  have key : ∀ z : G, cosetValue (b * a) z = cosetValue (a * b) (ι z) := by
    intro z
    rw [cosetValue_mul, cosetValue_mul]
    let φ : G ⧸ L → G ⧸ L := fun q => ((ι z * (ι (Quotient.out q))⁻¹ : G) : G ⧸ L)
    have hA : ∀ q, (cosetFunction a) (φ q) =
        cosetValue a ((Quotient.out q : G)⁻¹ * z) := by
      intro q
      change cosetValue a (ι z * (ι (Quotient.out q))⁻¹) = _
      rw [← hι_inv, ← hmul, hF]
    have hB : ∀ q, cosetValue b ((Quotient.out (φ q) : G)⁻¹ * ι z) =
        (cosetFunction b) q := by
      intro q
      obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul L (ι z * (ι (Quotient.out q))⁻¹)
      change cosetValue b ((Quotient.out
        ((ι z * (ι (Quotient.out q))⁻¹ : G) : G ⧸ L) : G)⁻¹ * ι z) = _
      rw [hl, hval]
      have e : (ι z * (ι (Quotient.out q))⁻¹ * (l : G))⁻¹ * ι z =
          (l : G)⁻¹ * ι (Quotient.out q) := by group
      rw [e, cosetValue_mul_left b _ (inv_mem l.property), hF]
    unfold Finsupp.sum
    refine Finset.sum_bij_ne_zero (fun q _ _ => φ q) ?_ ?_ ?_ ?_
    · intro q _ hq
      rw [Finsupp.mem_support_iff, hA]
      exact right_ne_zero_of_mul hq
    · intro q₁ _ _ q₂ _ _ h
      have h' := QuotientGroup.eq.mp h
      have e : (ι z * (ι (Quotient.out q₁))⁻¹)⁻¹ * (ι z * (ι (Quotient.out q₂))⁻¹) =
          ι ((Quotient.out q₂ : G)⁻¹ * Quotient.out q₁) := by
        rw [hmul, hι_inv]
        group
      rw [e] at h'
      have h'' := hL _ h'
      rw [hinv] at h''
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
      exact (QuotientGroup.eq.mpr h'').symm
    · intro q' _ hq'
      obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul L (z * (ι (Quotient.out q'))⁻¹)
      have hφ : φ ((z * (ι (Quotient.out q'))⁻¹ : G) : G ⧸ L) = q' := by
        change ((ι z * (ι (Quotient.out
          ((z * (ι (Quotient.out q'))⁻¹ : G) : G ⧸ L)))⁻¹ : G) : G ⧸ L) = q'
        rw [hl, hmul, hmul, hι_inv, hinv]
        have e : ι z * (ι (l : G) * ((Quotient.out q' : G)⁻¹ * ι z))⁻¹ =
            Quotient.out q' * (ι (l : G))⁻¹ := by group
        rw [e, QuotientGroup.mk_mul_of_mem _ (inv_mem (hL _ l.property)),
          QuotientGroup.out_eq']
      have hne : (cosetFunction b)
            ((z * (ι (Quotient.out q'))⁻¹ : G) : G ⧸ L) *
          cosetValue a ((Quotient.out ((z * (ι (Quotient.out q'))⁻¹ : G) : G ⧸ L) : G)⁻¹ * z)
            ≠ 0 := by
        rw [← hA, hφ, ← hB, hφ, mul_comm]
        exact hq'
      exact ⟨_, Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hne), hne, hφ⟩
    · intro q _ _
      dsimp only
      rw [hA, hB, mul_comm]
  apply Subtype.ext
  apply Finsupp.ext
  intro q
  induction q using QuotientGroup.induction_on with
  | H z =>
    have h := key z
    rw [hF] at h
    change cosetValue (a * b) z = cosetValue (b * a) z
    exact h.symm

end Langlands.Shimura.LevelHecke
