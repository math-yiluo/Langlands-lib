import Langlands.Endoscopy.Weighted.UpperParameterJet
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Valuation.Integral

/-! # Detecting integral toral points on the Levi quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k K A G : Type*} [Field k] [Field K] [CommRing A] [Group G]
  [Algebra k A] [Algebra k K]

/-- Evaluation of every invariant function belongs to the valuation ring. -/
def InvariantIntegral (ρ : G →* (A →ₐ[k] A)) (v : AddValuation K (WithTop ℝ))
    (f : A →ₐ[k] K) : Prop := ∀ a, (∀ u, ρ u a = a) → 0 ≤ v (f a)

variable {ρ : G →* (A →ₐ[k] A)} {v : AddValuation K (WithTop ℝ)} {f g : A →ₐ[k] K}

theorem InvariantIntegral.all [Finite G] (h : InvariantIntegral ρ v f) (a : A) :
    0 ≤ v (f a) := by
  let _ : MulSemiringAction G A :=
    { smul := fun u x => ρ u x
      one_smul := fun x => by change ρ 1 x = x; rw [map_one]; rfl
      mul_smul := fun u w x => by change ρ (u * w) x = ρ u (ρ w x); rw [map_mul]; rfl
      smul_zero := fun u => map_zero (ρ u)
      smul_add := fun u => map_add (ρ u)
      smul_one := fun u => map_one (ρ u)
      smul_mul := fun u => map_mul (ρ u) }
  let B := FixedPoints.subring A G
  let _ : Algebra.IsInvariant B A G := ⟨fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  let O := (AddValuation.toValuation v).integer
  let φ : B →+* O := (f.toRingHom.comp B.subtype).codRestrict O (fun b => h b b.property)
  have ha : IsIntegral B a := (Algebra.IsInvariant.isIntegral B A G).1 a
  exact (Valuation.integer.integers (AddValuation.toValuation v)).mem_of_integral
    (IsIntegral.map_of_comp_eq φ f.toRingHom rfl ha)

theorem InvariantJet.integral_iff {d : WithTop ℝ} (h : InvariantJet ρ v f g d) (hd : 0 ≤ d) :
    InvariantIntegral ρ v f ↔ InvariantIntegral ρ v g := by
  constructor
  · intro hf a ha
    simpa using v.map_le_sub (hf a ha) (hd.trans (h a ha))
  · intro hg a ha
    simpa using v.map_le_add (hd.trans (h a ha)) (hg a ha)

variable {D : BasedDatum} {S : Set D.I}

theorem toralValue_integral [Finite k] {X : ToralPoint D K} (hx : ∀ χ, 0 ≤ v (X χ))
    (a : toralAlgebra k D.X) : 0 ≤ v (toralValue k X a) := by
  have hc (r : k) : 0 ≤ v (algebraMap k K r) := by
    by_cases hr : r = 0
    · simp [hr]
    exact (LeviInvariantJet.constant k v hr).ge
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact hc r
  | ι t =>
    induction t using TensorProduct.inductionOn with
    | tmul r χ =>
      rw [show r ⊗ₜ[ℤ] χ = r • ((1 : k) ⊗ₜ[ℤ] χ) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul,
        Algebra.smul_def, v.map_mul]
      exact add_nonneg (hc r) (by rw [← toralLinear, toralValue_linear]; exact hx χ)
    | add s t hs ht => rw [map_add, map_add]; exact v.map_le_add hs ht
  | mul a b ha hb => rw [map_mul, v.map_mul]; exact add_nonneg ha hb
  | add a b ha hb => rw [map_add]; exact v.map_le_add ha hb

theorem toralValue_integral_iff [Finite k] {X : ToralPoint D K} :
    InvariantIntegral (leviAction k S) v (toralValue k X) ↔ ∀ χ, 0 ≤ v (X χ) := by
  refine ⟨fun h χ => ?_, fun hx a _ => toralValue_integral hx a⟩
  simpa using h.all (toralLinear k χ)

variable {F Γ : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Group Γ] [Finite Γ]
  {σ : Γ →* D.datum.Aut} {π : UnramifiedQuotient F Γ}

theorem RegularParameter.SameJet.integral_iff [Finite k] [Algebra k (SeparableClosure F)]
    {n : ℕ} {b c : RegularParameter π σ S} (h : RegularParameter.SameJet k n b c) :
    b.Integral ↔ c.Integral := by
  obtain ⟨X, Y, hx, hy, h⟩ := h
  rw [b.integral_iff hx, c.integral_iff hy, ← toralValue_integral_iff (k := k) (S := S),
    ← toralValue_integral_iff (k := k) (S := S)]
  exact InvariantJet.integral_iff h (by simp)

end Langlands.Endoscopy.Weighted
