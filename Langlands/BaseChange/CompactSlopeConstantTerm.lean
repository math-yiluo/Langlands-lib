import Langlands.BaseChange.CompactSlopeCutoff
import Langlands.BaseChange.KappaParabolicConstantTerm

/-! # Equal-slope cutoffs of weighted parabolic constant terms -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis

universe u

variable {F : Type u} [Field F] [ValuativeRel F] {n : ℕ} (B : BlockShape n)

/-- The locus where each block has the same prescribed slope. -/
def compactSlopeLeviSet (c : Fˣ) (b : ℕ) : Set (B.Levi F) :=
  {x | ∀ i, x i ∈ compactSlopeSet (B.size i) c b}

/-- The blockwise equal-slope condition is clopen in the Levi. -/
theorem isClopen_compactSlopeLeviSet [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (c : Fˣ) (b : ℕ) : IsClopen (compactSlopeLeviSet B c b) := by
  have he : compactSlopeLeviSet B c b =
      ⋂ i : Fin B.length, (fun x : B.Levi F => x i) ⁻¹' compactSlopeSet (B.size i) c b := by
    ext x
    simp only [compactSlopeLeviSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  rw [he]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_compactSlopeSet (B.size i) c b).preimage (continuous_apply i)

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A compact slope cutoff passes through the weighted constant term as the cutoff on the
diagonal blocks of the Levi, with the same scalar and exponent. -/
theorem kappaParabolicConstantTerm_compactSlopeCutoff
    [MeasurableSpace (standardMaximalCompact F n)] [BorelSpace (standardMaximalCompact F n)]
    [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]
    (κ : Fˣ →* Circle) (hκ : Continuous κ) (c : Fˣ) (b : ℕ)
    (f : SchwartzBruhat (GeneralLinear n F)) (x : B.Levi F) :
    kappaParabolicConstantTerm F B κ hκ (compactSlopeCutoff n c b f) x =
      SchwartzBruhat.cutoff (isClopen_compactSlopeLeviSet B c b)
        (kappaParabolicConstantTerm F B κ hκ f) x := by
  open ParabolicConstantTerm in
  have hmem (u : B.unipotentRadical F) (k : standardMaximalCompact F n) :
      ((k : GeneralLinear n F)⁻¹ * B.leviEmbedding F x *
        ((u : B.parabolic F) : GeneralLinear n F) * k) ∈ compactSlopeSet n c b ↔
      x ∈ compactSlopeLeviSet B c b := by
    let p : B.parabolic F := B.leviInParabolic F x * (u : B.parabolic F)
    rw [mul_assoc ((k : GeneralLinear n F)⁻¹)]
    change (k : GeneralLinear n F)⁻¹ * p.val * k ∈ compactSlopeSet n c b ↔ _
    rw [mem_compactSlopeSet_conj_iff, mem_compactSlopeSet_iff_leviProjection,
      show B.leviProjection F p = x from leviProjection_leviInParabolic_mul B x u]
    rfl
  simp only [kappaParabolicConstantTerm_apply, compactSlopeCutoff, SchwartzBruhat.cutoff_apply]
  by_cases hx : x ∈ compactSlopeLeviSet B c b
  · have hy (u) (k) := (hmem u k).mpr hx
    simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (hy _ _)]
    rw [kappaParabolicConstantTerm_apply]
  · have hy (u) (k) := fun h => hx ((hmem u k).mp h)
    simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (hy _ _),
      mul_zero, MeasureTheory.integral_zero]

/-- If both the size and determinant order of a block are divisible by `r`, then membership
in a slope with reduced denominator `b` forces the size to be divisible by `r * b`. -/
theorem mul_dvd_blockSize_of_mem_compactSlopeLeviSet {r b : ℕ} (hr : 0 < r)
    {a : ℤ} (hab : Int.gcd (b : ℤ) a = 1) {c : Fˣ}
    (hc : (LocalFieldData.ofInstances F).ord (c : F) = -a)
    {x : B.Levi F} (hx : x ∈ compactSlopeLeviSet B c b) (i : Fin B.length)
    (hsize : r ∣ B.size i)
    (hord : (r : ℤ) ∣ (LocalFieldData.ofInstances F).ord (determinant (x i) : Fˣ)) :
    r * b ∣ B.size i := by
  obtain ⟨j, hj⟩ := hsize
  obtain ⟨t, ht⟩ := hord
  have he := determinantOrder_of_mem_compactSlopeSet hc (hx i)
  rw [ht, hj, Nat.cast_mul] at he
  have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcancel : (b : ℤ) * t = a * (j : ℤ) := by
    apply mul_left_cancel₀ hr0
    calc
      (r : ℤ) * ((b : ℤ) * t) = (b : ℤ) * ((r : ℤ) * t) := by ring
      _ = a * ((r : ℤ) * (j : ℤ)) := he
      _ = (r : ℤ) * (a * (j : ℤ)) := by ring
  have hdvd : (b : ℤ) ∣ a * (j : ℤ) := ⟨t, hcancel.symm⟩
  rw [hj]
  exact Nat.mul_dvd_mul_left r (Int.natCast_dvd_natCast.mp
    (Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hab))

end Langlands.BaseChange
