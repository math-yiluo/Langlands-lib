import Langlands.BaseChange.Unitary.SimilitudeGlobalTests

/-! # Deforming a regular similitude norm pair along its centralizers -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

section OrderedNorm

variable {X Y : Type} [Group X] [Group Y]

@[simp] theorem similitudeOrderedNorm_zero (θ : X →* X) (x : X) :
    similitudeOrderedNorm θ 0 x = 1 := rfl

theorem similitudeOrderedNorm_succ (θ : X →* X) (m : ℕ) (x : X) :
    similitudeOrderedNorm θ (m + 1) x = similitudeOrderedNorm θ m x * (θ^[m]) x := by
  simp [similitudeOrderedNorm, List.range_succ]

/-- The iterate and automorphism-power definitions use the same generator order. -/
theorem similitudeOrderedNorm_eq_orderedNorm (θ : MulAut X) (m : ℕ) (x : X) :
    similitudeOrderedNorm θ.toMonoidHom m x = orderedNorm θ m x := by
  have h (r : ℕ) (y : X) : (θ.toMonoidHom^[r]) y = (θ ^ r) y := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', pow_succ', MulAut.mul_apply, ih]
      rfl
  simp only [similitudeOrderedNorm, orderedNorm, h]

private theorem iterate_mul (θ : X →* X) (m : ℕ) (x y : X) :
    (θ^[m]) (x * y) = (θ^[m]) x * (θ^[m]) y := by
  let e : Monoid.End X := θ
  exact map_mul (e ^ m) x y

/-- In a twisted conjugation, the ordered product telescopes at consecutive factors. -/
theorem similitudeOrderedNorm_twistedConj_iterate (θ : X →* X) (m : ℕ) (x u : X) :
    similitudeOrderedNorm θ m (twistedConj θ x u) =
      x⁻¹ * similitudeOrderedNorm θ m u * (θ^[m]) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hinv : (θ^[m]) x⁻¹ = ((θ^[m]) x)⁻¹ := by
      let e : Monoid.End X := θ
      exact map_inv (e ^ m) x
    rw [similitudeOrderedNorm_succ θ m (twistedConj θ x u), ih,
      similitudeOrderedNorm_succ θ m u, twistedConj_apply]
    simp only [iterate_mul, hinv, Function.iterate_succ_apply]
    group

/-- Multiplication on the left by a twisted-centralizer element multiplies the
ordered norm on the left by the corresponding power. -/
theorem similitudeOrderedNorm_mul_of_mem_twistedCentralizer (θ : X →* X) (m : ℕ)
    {u b : X} (hb : b ∈ twistedCentralizer θ u) :
    similitudeOrderedNorm θ m (b * u) = b ^ m * similitudeOrderedNorm θ m u := by
  have hbase : u * θ b = b * u := by
    have hb' := congrArg (b * ·) (mem_twistedCentralizer θ u b |>.mp hb)
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hb'
  have h (r : ℕ) : similitudeOrderedNorm θ r u * (θ^[r]) b =
      b * similitudeOrderedNorm θ r u := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [similitudeOrderedNorm_succ, Function.iterate_succ_apply, mul_assoc, ← iterate_mul,
        hbase, iterate_mul, ← mul_assoc, ih, mul_assoc]
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      similitudeOrderedNorm θ (m + 1) (b * u) =
          b ^ m * (similitudeOrderedNorm θ m u * (θ^[m]) b) * (θ^[m]) u := by
        rw [similitudeOrderedNorm_succ, ih, iterate_mul]
        simp only [mul_assoc]
      _ = b ^ (m + 1) * similitudeOrderedNorm θ (m + 1) u := by
        rw [h, pow_succ, similitudeOrderedNorm_succ]
        simp only [mul_assoc]

/-- A homomorphism intertwining the two actions also intertwines ordered norms. -/
theorem map_similitudeOrderedNorm (θ : X →* X) (ψ : Y →* Y) (f : X →* Y)
    (h : ∀ x, f (θ x) = ψ (f x)) (m : ℕ) (x : X) :
    f (similitudeOrderedNorm θ m x) = similitudeOrderedNorm ψ m (f x) := by
  have hit (r : ℕ) : f ((θ^[r]) x) = (ψ^[r]) (f x) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]
  simp only [similitudeOrderedNorm, map_list_prod, List.map_map, Function.comp_def, hit]

theorem similitudeOrderedNorm_shift (θ : X →* X) (d : ℕ)
    (hθ : ∀ a : X, (θ^[d]) a = a) (u : X) :
    θ (similitudeOrderedNorm θ d u) = u⁻¹ * similitudeOrderedNorm θ d u * u := by
  have hu : twistedConj θ u u = θ u := by
    rw [twistedConj_apply, inv_mul_cancel, one_mul]
  rw [map_similitudeOrderedNorm θ θ θ (fun _ => rfl) d u, ← hu,
    similitudeOrderedNorm_twistedConj_iterate, hθ u]

theorem commute_orderedNorm_of_mem_twistedCentralizer (θ : X →* X) (d : ℕ)
    (hθ : ∀ a : X, (θ^[d]) a = a) {u b : X} (hb : b ∈ twistedCentralizer θ u) :
    Commute b (similitudeOrderedNorm θ d u) := by
  have hb' : twistedConj θ b u = u := hb
  have h := similitudeOrderedNorm_twistedConj_iterate θ d b u
  rw [hb', hθ b] at h
  calc
    b * similitudeOrderedNorm θ d u = b * (b⁻¹ * similitudeOrderedNorm θ d u * b) := by
      rw [← h]
    _ = similitudeOrderedNorm θ d u * b := by group

end OrderedNorm

section LocalPair

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

local notation "P" => CommAlgCat.of k F
local notation "Q" => CommAlgCat.of k (AlgebraicClosure F)

/-- A geometric comparison across a norm pair carries matched centralizer
directions to deformations that still satisfy the stable norm relation. -/
theorem isSimilitudeStableNorm_deform (j : G ⟶ H) (τ : Aut H) (d : ℕ)
    (g a : G.affinePoints P) (u b : H.affinePoints P)
    (hb : b ∈ twistedCentralizer (H.affinePointsTarget τ.asIso.hom P) u)
    (c : H.affinePoints Q)
    (hg : c⁻¹ * geometricPointMap H (G.affinePointsTarget j P g) * c =
      geometricPointMap H (similitudeOrderedNorm (H.affinePointsTarget τ.asIso.hom P) d u))
    (ha : c⁻¹ * geometricPointMap H (G.affinePointsTarget j P a) * c = geometricPointMap H b) :
    IsSimilitudeStableNorm j τ d (a ^ d * g) (b * u) := by
  let θ := H.affinePointsTarget τ.asIso.hom P
  let liftH := geometricPointMap (k := k) (F := F) H
  let diag := G.affinePointsTarget j P
  change ∃ x ∈ (⊤ : Subgroup (H.affinePoints Q)),
    x⁻¹ * liftH (similitudeOrderedNorm θ d (b * u)) * x = liftH (diag (a ^ d * g))
  refine ⟨c⁻¹, Subgroup.mem_top _, ?_⟩
  have hc : (c⁻¹ * liftH (diag a) * c) ^ d = c⁻¹ * liftH (diag a) ^ d * c := by
    simpa only [MulAut.conj_apply, inv_inv] using (map_pow (MulAut.conj c⁻¹) (liftH (diag a)) d).symm
  simp only [similitudeOrderedNorm_mul_of_mem_twistedCentralizer θ d hb, map_mul, map_pow, inv_inv]
  rw [← hg, ← ha, hc]
  group
  rfl

end LocalPair

end Langlands.BaseChange.Unitary
