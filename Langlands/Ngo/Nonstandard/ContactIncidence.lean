import Langlands.Ngo.Nonstandard.JetContact
import Langlands.Ngo.Nonstandard.JetIncidence

/-! # Incidence from multiple contact away from prescribed jets -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

universe u
open AlgebraicGeometry CategoryTheory TensorProduct
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.Picard
open scoped ENat

namespace Langlands.Ngo.Nonstandard
open Hitchin

variable {k : Type u} [Field k] {X A : Over (Spec (.of k))} {C : Over X.left} {n N : ℕ}

namespace MovingJet

variable {Ω J : Type u} [Field Ω]

/-- At a moving point there is multiple contact with a reduced equation.
Over each algebraically closed field of definition of this point we require
charts for this contact and rational jets at `n` other distinct centres. -/
def HasContact (e : (schemeYoneda (Spec (.of k))).obj A ≅ base X C) (J : Type u) (n N : ℕ)
    (b : Spec (.of Ω) ⟶ A.left) : Prop :=
  ∃ x : Spec (.of Ω) ⟶ X.left, x ≫ X.hom = b ≫ A.hom ∧
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : K →+* Ω)
      (t : Spec (.of K) ⟶ Spec (.of k)) (y : Spec (.of K) ⟶ X.left)
      (hb : b ≫ A.hom = Spec.map (CommRingCat.ofHom φ) ≫ t),
      y ≫ X.hom = t → Spec.map (CommRingCat.ofHom φ) ≫ y = x →
      ∃ (d : FormalDisc X t) (s : DiscTrivialization C d J) (f : MvPolynomial J K),
        d.point = y ∧ Squarefree f ∧
        2 ≤ (onArc φ (localArc φ d rfl s (pointSection e b hb)) f).order ∧
        ∃ (δ : Fin n → FormalDisc X t) (τ : ∀ i, DiscTrivialization C (δ i) J),
          Function.Injective (fun i => (δ i).point) ∧ y ∉ Set.range (fun i => (δ i).point) ∧
          ∀ i, ∃ w : J × Fin N → K,
            (fun j => jetTuple φ rfl δ τ (pointSection e b hb) (i, j)) = φ ∘ w

/-- The contact chart supplies the extra block in the joint evaluation. -/
theorem HasContact.failure [Finite k] [Fintype J]
    {e : (schemeYoneda (Spec (.of k))).obj A ≅ base X C} {b : Spec (.of Ω) ⟶ A.left}
    (hc : HasContact e J n N b) (hN : 2 ≤ N) : HasFailure e J n N b := by
  obtain ⟨x, hx, charts⟩ := hc
  refine ⟨x, hx, ?_⟩
  intro K _ _ φ t y hb hy hxy
  obtain ⟨d, s, f, hd, hf, hm, δ, τ, hi, ho, hw⟩ := charts K φ t y hb hy hxy
  let : Algebra k K := (Spec.preimage t).hom.toAlgebra
  have : Fact (ringChar K).Prime := by
    rw [← Algebra.ringChar_eq k K]
    exact ⟨CharP.char_is_prime k _⟩
  let D : Fin (n + 1) → FormalDisc X t := Fin.cons d δ
  let T : ∀ i, DiscTrivialization C (D i) J := Fin.cases s τ
  refine ⟨D, T, hd, ?_, ?_, hw⟩
  · have he : (fun i => (D i).point) = Fin.cons d.point (fun i => (δ i).point) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [he, hd]
    exact Fin.cons_injective_of_injective ho hi
  · exact coheight_of_contact (ringChar K) φ (localArc φ d rfl s (pointSection e b hb)) hf hm hN

end MovingJet

namespace CameralJetCoordinates

attribute [local instance] finite add mod finV LinearJetFiber.addV LinearJetFiber.modV
  LinearJetFiber.finV LinearJetFiber.addW LinearJetFiber.modW

variable (J : CameralJetCoordinates X C n N) (h : Function.Surjective J.ev) (w₀ : J.Index → k)
    (O : (Spec (.of (MvPolynomial (J.fiber h w₀).σ k))).Opens)

/-- The exceptional locus has codimension greater than the imposed jets.
Any remaining section outside the open admits contact charts. -/
def HasContactCharts : Prop :=
  ∃ (e : (schemeYoneda (Spec (.of k))).obj (J.ambient h w₀) ≅ base X C)
    (S : Set (J.ambient h w₀).left),
    ((n * Fintype.card (J.ι × Fin N) : ℕ) : ℕ∞) < schemeCodim S ∧
    ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (v : Ω ⊗[k] J.V),
      J.ev.baseChange Ω v = (1 : Ω) ⊗ₜ[k] w₀ →
      (J.fiber h w₀).vector v (IsLocalRing.closedPoint Ω) ∉ O →
      (J.fiber h w₀).vector v (IsLocalRing.closedPoint Ω) ∉ S →
        MovingJet.HasContact e J.ι n N ((J.fiber h w₀).vector v)

variable {J h w₀ O}

theorem HasContactCharts.incidence [Finite k] (hc : J.HasContactCharts h w₀ O) (hN : 2 ≤ N) :
    J.HasIncidence h w₀ O := by
  obtain ⟨e, S, high, charts⟩ := hc
  refine ⟨e, S, high, ?_⟩
  intro Ω _ _ _ v hv ho
  exact or_iff_not_imp_left.mpr fun hs => (charts Ω v hv ho hs).failure hN

end CameralJetCoordinates
end Langlands.Ngo.Nonstandard
