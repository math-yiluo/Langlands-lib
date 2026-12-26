import Langlands.Endoscopy.Weighted.BaseLeviCount
import Langlands.Endoscopy.Weighted.InducedBaseMass
import Langlands.Endoscopy.Weighted.LocalMassSupport
import Langlands.Endoscopy.Weighted.DiagonalOrders

/-! # Transfer of the unweighted base counts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RationalLie LocalField Ngo InvariantCoordinates MvPolynomial
open scoped ValuativeRel
universe u t v v' w a b c
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

variable {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Δ : Type v'} [Group Δ] [Finite Δ]
  {δ : UnramifiedQuotient K Δ} {D : BasedDatum.{a,b,c}} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {p : ℕ} [Fact p.Prime] [CharP K p]

local notation "Ω" => SeparableClosure K
local notation "ν" => algebraicExtensionAddValuation K (SeparableClosure K)
local notation "q" => residueCardinality K
local notation "disc" n:max => (Real.sqrt ((q : ℝ) ^ (-((n : ℕ) : ℤ))) : ℂ)

private theorem disc_ne_zero (K : Type t) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) :
    (Real.sqrt ((residueCardinality K : ℝ) ^ (-(n : ℤ))) : ℂ) ≠ 0 := by
  have hq : 0 < (residueCardinality K : ℝ) := by
    exact_mod_cast zero_lt_one.trans (residueCardinality_gt_one K)
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'

private theorem disc_shift (n r : ℕ) :
    disc (n + 2 * r) * (q : ℂ) ^ r = disc n := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast zero_lt_one.trans (residueCardinality_gt_one K)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  conv_lhs => rhs; rw [← Real.sqrt_sq (by positivity : 0 ≤ (q : ℝ) ^ r)]
  rw [← Real.sqrt_mul (by positivity), ← pow_mul, ← zpow_natCast,
    ← zpow_add₀ hq.ne', show -((↑(n + 2 * r)) : ℤ) + ↑(r * 2) = -(n : ℤ) by omega]

namespace InducedDatum
variable {η : Δ →* D.datum.Aut} {J : Node S} (B : InducedDatum η J)

omit [Finite Δ] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Restricting coordinates preserves the product over the base roots. -/
theorem productOn_base (Z : ToralPoint D Ω) :
    ToralPoint.productOn (D := B.H) (Z.comp B.restrict.e.toLinearMap) B.T = Z.productOn S := by
  let g : B.T → S := fun j => ⟨(B.index j.val).val, (B.roots _).mp j.property⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      have he := congrArg (fun x : S => x.val) h
      exact Subtype.ext (B.index.injective (Subtype.ext he))
    · intro i
      have hi := B.push_base.ge i.property
      obtain ⟨j, hj, he⟩ := hi
      exact ⟨⟨j, hj⟩, Subtype.ext he⟩
  let := Fintype.ofFinite B.T
  let := Fintype.ofFinite S
  unfold ToralPoint.productOn
  refine Fintype.prod_equiv (Equiv.ofBijective g hg) _ _ fun j => ?_
  exact congrArg Z (B.root j.val)

namespace AtPlace
variable {B} (Y : B.AtPlace δ e) (b : RegularParameter δ η S)

/-- The count in the induced model with coefficient one on every class. -/
def stableCount : ℂ := Y.U.baseCount Y.normalized.integral.pinning Y.normalized.standard
  (B.restrict.map b) (fun _ => 1)

theorem mass_eq_stableCount (he : InvariantFrame η e) {Z : ToralPoint D Ω}
    (hz : toralOrbit S Z = b.val) {n : ℕ} (ho : ν (Z.productOn S) = ((n : ℝ) : WithTop ℝ)) :
    (Y.U.localBlock (B.restrict.map b) (fun _ => 1)).mass = disc n * Y.stableCount b := by
  apply Y.U.mass_eq_baseCount_of_order Y.normalized.integral.pinning Y.normalized.standard
    (B.restrict.map b) _ (B.invariant he) (B.restrict.map_rep hz)
  rwa [B.productOn_base]

theorem stableCount_ne_zero_iff (he : InvariantFrame η e) {Z : ToralPoint D Ω}
    (hz : toralOrbit S Z = b.val) {n : ℕ} (ho : ν (Z.productOn S) = ((n : ℝ) : WithTop ℝ)) :
    Y.stableCount b ≠ 0 ↔ (Y.U.family.data (B.restrict.map b)).HasIntegralCoset := by
  rw [← Y.U.mass_ne_zero_iff (B.restrict.map b) Y.normalized.integral.pinning (B.invariant he),
    Y.mass_eq_stableCount b he hz ho, mul_ne_zero_iff]
  exact (and_iff_right (disc_ne_zero K n)).symm

end AtPlace
end InducedDatum

theorem ToralPoint.base_orders_of_cases {Z : ToralPoint D Ω}
    (h : Z.ProductOrders K S M 0 0 0 ∨ Z.ProductOrders K S M 1 1 0 ∨
      Z.ProductOrders K S M 0 2 0 ∨ Z.ProductOrders K S M 0 0 2) :
    ∃ n r : ℕ, n + r ≤ 1 ∧ ν (Z.productOn S) = ((n : ℝ) : WithTop ℝ) ∧
      ν (Z.productOn M) = (((n + 2 * r : ℕ) : ℝ) : WithTop ℝ) := by
  rcases h with h | h | h | h
  · exact ⟨0, 0, by decide, h.endoscopic, h.levi⟩
  · exact ⟨1, 0, le_rfl, h.endoscopic, h.levi⟩
  · exact ⟨0, 1, le_rfl, h.endoscopic, h.levi⟩
  · exact ⟨0, 0, by decide, h.endoscopic, h.levi⟩

namespace RootInduction
variable {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut} (E : RootInduction ρ σ S M)
    (f : Δ →* Γ) {C : LocalLevi δ (σ.comp f) M} (U : LocalLieFamily C e) (h : U.Normalized)
    {B : InducedDatum (ρ.comp f) (S := S) ⟨S, Set.Subset.rfl⟩} (Y : B.AtPlace δ e)
    (b : RegularParameter δ (ρ.comp f) S)

/-- Nonvanishing and comparison of the integral counts before discriminant factors. -/
def CountTransfer (r : ℕ) : Prop :=
  Y.stableCount b ≠ 0 ∧ U.baseCount h.integral.pinning h.standard (E.localImage f b)
    (E.local_character f U b).choose = (q : ℂ) ^ r * Y.stableCount b

namespace LocalData.DecomposedPlace
variable [Finite Γ] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  {f E} {A : InducedDiagram E} {L : E.LocalData A π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup}
  {hg : ¬ p ∣ Nat.card Γ} {hc : E.HasChamber}
  (X : L.DecomposedPlace hw hg hc δ f)
  (he : InvariantFrame σ e) (hf : LocalFaceModelStatement.{t,v',a,b,c} δ p)
  {Z : ToralPoint D (SeparableClosure K)} (hz : toralOrbit S Z = b.val)

include he hf hz in
/-- The order difference supplies exactly the residue power in the count comparison. -/
theorem commonMass_iff_countTransfer {n r : ℕ}
    (hs : ν (Z.productOn S) = ((n : ℝ) : WithTop ℝ))
    (hm : ν (Z.productOn M) = (((n + 2 * r : ℕ) : ℝ) : WithTop ℝ)) :
    (∃ m, X.CommonMass b (X.character b) m) ↔ E.CountTransfer f X.U X.normalized Y b r := by
  have hρ := (he.twist E).along f
  have hy := (Y.mass_eq_base hρ b hf Y).symm.trans (Y.mass_eq_stableCount b hρ hz hs)
  have hx := X.U.mass_eq_baseCount_of_order X.normalized.integral.pinning X.normalized.standard
    _ (X.character b) (he.along f) (E.localProjects f b Z hz) hm
  have hc' : (∃ m, X.CommonMass b (X.character b) m) ↔ Y.ordinary b ≠ 0 ∧
      (X.U.localBlock (E.localImage f b) (X.character b)).mass = Y.ordinary b := by
    constructor
    · rintro ⟨m, h⟩
      have hj : Y.ordinary b = m := by
        have ha := L.C.invariantCut.admits_base E
        by_cases ht : (⊥ : L.C.invariantCut.Interval) = ⊤
        · rw [ht, (L.C.invariantCut.cuts E).admits_top] at ha
          let j : E.Row := ⟨_, ha⟩
          exact ((X.induced j).mass_eq_base hρ b hf Y).symm.trans (h.induced j)
        · exact ((X.lower ⊥ ht _ ha).mass_eq_base hρ b hf Y).symm.trans (h.lower ⊥ ht _ ha)
      exact ⟨hj.trans_ne h.nonzero, h.original.trans hj.symm⟩
    · exact fun h => ⟨_, X.commonMass_of_base he hf b Y h.1 h.2⟩
  rw [hc', hy, hx, mul_ne_zero_iff, and_iff_right (disc_ne_zero K n),
    ← disc_shift (K := K) n r, mul_assoc, mul_right_inj' (disc_ne_zero K (n + 2 * r))]
  rfl

include he hf hz in
/-- At a simple intersection only the three pairs of orders `(0,0)`,
`(1,1)` and `(0,2)` on the two base Levis are needed. -/
theorem commonMass_of_simple_counts {k : Type*} [Field k] [Algebra k (SeparableClosure K)]
    (T : ToralGenerators k E.endoscopicDatum) (R : TameResultant k D.datum E.endoscopicDatum)
    {v : Fin (Module.finrank ℤ D.X) → SeparableClosure K}
    (hb : b.Integral) (hv : E.endoscopicChart.Represents (point T v) b)
    (hs : ν (aeval v (E.reducedDiscriminant T R)) ≤ 1)
    (hc' : ∀ n r : ℕ, n + r ≤ 1 → ν (Z.productOn S) = ((n : ℝ) : WithTop ℝ) →
      ν (Z.productOn M) = (((n + 2 * r : ℕ) : ℝ) : WithTop ℝ) →
      E.CountTransfer f X.U X.normalized Y b r) :
    ∃ m, X.CommonMass b (X.character b) m := by
  have h₁ := RegularParameter.integralRootOrders hb hz E.endoscopic_closed.reflect (Set.Subset.refl S)
  have h₂ := RegularParameter.integralRootOrders hb hz (PairedChamber.levi_closed E.levi).reflect E.subset
  obtain ⟨n, r, h, hS, hM⟩ := ToralPoint.base_orders_of_cases (h₁.cases_of_bound h₂ (by
    rw [← E.reducedDiscriminant_order T R (hv Z hz)]
    exact (add_le_add hs hs).trans (by norm_num)))
  exact (X.commonMass_iff_countTransfer Y b he hf hz (r := r) hS hM).mpr (hc' n r h hS hM)

end LocalData.DecomposedPlace
end RootInduction
end Langlands.Endoscopy.Weighted
