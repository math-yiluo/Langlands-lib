import Langlands.Representation.Shahidi.BlockSwapSphericalTorus
import Langlands.Representation.Shahidi.OpenCellThreeBlock
import Langlands.Representation.Shahidi.UnramifiedOpenCellSection

/-! # The shifted spherical Borel section in parabolic Iwasawa coordinates -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear GeneralLinear.Iwasawa Conductor.UnramifiedPrincipalSeries
open OpenCell (IsLeviInvariant liftFunction liftFunction_mul_integral liftFunction_law
  liftFunction_unipotent_mul_torus determinantNorm_unipotent_mul_torus
  twoBlockModulus_unipotent_mul_torus)
open RankinSelberg (spectralShiftUnit)
open scoped NNReal

universe u

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {r t : ℕ}

private local instance : TopologicalSpace K.Carrier := K.canonicalTopologicalData.topology
private local instance : ValuativeRel K.Carrier := K.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField K.Carrier := K.canonicalTopologicalData.localField

variable {π : K.Carrierˣ} (hπ : IsUniformizingElement (ValuativeRel.valuation K.Carrier) π)

local notation "q" => K.canonicalTopologicalData.residueCardinality
local notation "G" m:max => GeneralLinear m K.Carrier
local notation "O" => K.canonicalTopologicalData.Integers

private theorem isResidueCardinality : IsResidueCardinality (F := K.Carrier) q := rfl

/-- The two normalized scalar spherical sections multiplied by the parabolic scalar
`δ_P^(1/2+s/(r+t+2))`. -/
def sphericalBorelLeviValue (α : Fin (r + 1) → ℂˣ) (γ : Fin (t + 1) → ℂˣ) (s : ℂ)
    (g₁ : G (r + 1)) (g₂ : G (t + 1)) : ℂ :=
  ((twoBlockModulus K g₁ g₂ : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + s / ((r + t + 2 : ℕ) : ℂ)) *
    value hπ r (sphericalSection hπ r (isResidueCardinality K) α) g₁ *
    value hπ t (sphericalSection hπ t (isResidueCardinality K) γ) g₂

private theorem sphericalBorelLeviValue_invariant (α : Fin (r + 1) → ℂˣ)
    (γ : Fin (t + 1) → ℂˣ) (s : ℂ) : IsLeviInvariant (sphericalBorelLeviValue K hπ α γ s) := by
  intro g₁ k₁ g₂ k₂ hk₁ hk₂
  simp only [sphericalBorelLeviValue,
    UnramifiedSection.twoBlockModulus_mul_integral g₁ k₁ g₂ k₂ hk₁ hk₂,
    sphericalSection_mul_integral hπ r _ α g₁ hk₁,
    sphericalSection_mul_integral hπ t _ γ g₂ hk₂]

private theorem sphericalSection_unipotent_mul {j : ℕ} (z : Fin (j + 1) → ℂˣ)
    {u : G (j + 1)} (hu : u ∈ upperUnipotent (j + 1) K.Carrier) (g : G (j + 1)) :
    value hπ j (sphericalSection hπ j (isResidueCardinality K) z) (u * g) =
      value hπ j (sphericalSection hπ j (isResidueCardinality K) z) g := by
  let b : Borel (F := K.Carrier) j := ⟨u, hu.1⟩
  have hb (i : Fin (j + 1)) : diagonalUnit j i b = 1 := Units.ext (hu.2 i)
  exact (sphericalSection_covariance hπ j (isResidueCardinality K) z b g).trans (by
    simp [halfModulusCharacter_apply, hb])

set_option maxHeartbeats 600000 in
private theorem shiftedSection_eq_lift
    (α : Fin (r + 1) → ℂˣ) (γ : Fin (t + 1) → ℂˣ) (s : ℂ)
    (x : G ((r + 1) + (t + 1))) (hx : K.canonicalTopologicalData.determinantNorm _ x = 1) :
    value hπ (r + 1 + t) (sphericalSection hπ (r + 1 + t) (isResidueCardinality K)
      (Fin.append (m := r + 1) (n := t + 1)
        (fun i => α i * spectralShiftUnit q K.canonicalTopologicalData.residueCardinality_gt_one s) γ)) x =
      liftFunction hπ (sphericalBorelLeviValue K hπ α γ s) x := by
  obtain ⟨u, hu, ν, k, hk, hX⟩ := exists_iwasawa hπ x
  let A := sphericalBorelLeviValue K hπ α γ s
  let z := Fin.append (fun i => α i * spectralShiftUnit q K.canonicalTopologicalData.residueCardinality_gt_one s) γ
  let lam (i : Fin (r + 1)) := ν (i.castAdd (t + 1))
  let eta (j : Fin (t + 1)) := ν (j.natAdd (r + 1))
  let u₁ := OpenCell.topLeft (m := r + 1) (n := t + 1) u hu.1
  let u₂ := OpenCell.botRight (m := r + 1) (n := t + 1) u hu.1
  have hu₁ : u₁ ∈ upperUnipotent (r + 1) K.Carrier :=
    OpenCell.topLeft_mem_upperUnipotent (m := r + 1) (n := t + 1) hu
  have hu₂ : u₂ ∈ upperUnipotent (t + 1) K.Carrier :=
    OpenCell.botRight_mem_upperUnipotent (m := r + 1) (n := t + 1) hu
  have hν : Fin.append lam eta = ν := by
    funext i
    induction i using Fin.addCases with
    | left i => exact Fin.append_left lam eta i
    | right j => exact Fin.append_right lam eta j
  have hD : K.canonicalTopologicalData.determinantNorm _ (u * torus π ν) = 1 :=
    (UnramifiedSection.determinantNorm_mul_integral (u * torus π ν) k hk).symm.trans
      ((congrArg (K.canonicalTopologicalData.determinantNorm _) hX).symm.trans hx)
  have horder : (q : ℝ) ^ (-∑ i, ν i) = 1 :=
    (determinantNorm_unipotent_mul_torus K hπ hu ν).symm.trans
      (by rw [hD, Units.val_one, NNReal.coe_one])
  have hq : (1 : ℝ) < q := by exact_mod_cast K.canonicalTopologicalData.residueCardinality_gt_one
  have hsum : (∑ i, ν i) = 0 := neg_eq_zero.mp
    ((zpow_right_strictMono₀ hq).injective (horder.trans (zpow_zero (q : ℝ)).symm))
  have hbalance : (∑ i, lam i) + (∑ j, eta j) = 0 :=
    (Fin.sum_univ_add (a := r + 1) (b := t + 1) ν).symm.trans hsum
  have hmod : twoBlockModulus K (u₁ * torus π lam) (u₂ * torus π eta) =
      (q : ℝ) ^ twoBlockTorusModulusExponent lam eta :=
    (twoBlockModulus_unipotent_mul_torus hπ hu₁ hu₂ lam eta).trans
      (congrArg (fun d : ℤ => (q : ℝ) ^ d) (by unfold twoBlockTorusModulusExponent; ring))
  have hT := shiftedBorelTorusCoefficient K.canonicalTopologicalData.residueCardinality_gt_one
    s α γ lam eta hbalance
  have hI := sphericalBorelLeviValue_invariant K hπ α γ s
  change value hπ (r + 1 + t) (sphericalSection hπ (r + 1 + t) (isResidueCardinality K) z) x =
    liftFunction hπ A x
  rw [hX, sphericalSection_mul_integral hπ (r + 1 + t) _ z _ hk,
    sphericalSection_unipotent_mul K hπ (j := r + 1 + t) z hu (torus π ν), sphericalSection_torus,
    liftFunction_mul_integral hπ hI _ k hk, liftFunction_unipotent_mul_torus hπ hI hu]
  change _ = A (u₁ * torus π lam) (u₂ * torus π eta)
  dsimp only [A, sphericalBorelLeviValue]
  rw [hmod, sphericalSection_unipotent_mul K hπ α hu₁,
    sphericalSection_unipotent_mul K hπ γ hu₂, sphericalSection_torus, sphericalSection_torus, ← hν]
  exact hT

/-- On a determinant-norm-one point given by a two-block Iwasawa decomposition, the
spherical Borel section with the shifted first tuple equals the twisted Levi value. -/
theorem shiftedSphericalSection_eq_leviValue
    (α : Fin (r + 1) → ℂˣ) (γ : Fin (t + 1) → ℂˣ) (s : ℂ)
    {u k : G ((r + 1) + (t + 1))}
    (hu : u ∈ (UnramifiedSection.shape r t).unipotentSubgroup K.Carrier)
    (hk : k ∈ UnramifiedSection.integralGroup K r t)
    (g₁ : G (r + 1)) (g₂ : G (t + 1))
    (hx : K.canonicalTopologicalData.determinantNorm _ (u * blockSum (g₁, g₂) * k) = 1) :
    value hπ (r + 1 + t) (sphericalSection hπ (r + 1 + t) (isResidueCardinality K)
      (Fin.append (m := r + 1) (n := t + 1)
        (fun i => α i * spectralShiftUnit q K.canonicalTopologicalData.residueCardinality_gt_one s) γ))
      (u * blockSum (g₁, g₂) * k) = sphericalBorelLeviValue K hπ α γ s g₁ g₂ := by
  refine (shiftedSection_eq_lift K hπ α γ s _ hx).trans ?_
  rw [eq_upper_of_mem_unipotentSubgroup (Nat.succ_pos r) (Nat.succ_pos t) K.Carrier hu]
  exact liftFunction_law hπ (sphericalBorelLeviValue_invariant K hπ α γ s) _ g₁ g₂ k hk

end Langlands.Shahidi
