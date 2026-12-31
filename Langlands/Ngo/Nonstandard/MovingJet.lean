import Langlands.Ngo.Nonstandard.CameralJetFiber
import Langlands.AlgebraicGeometry.AffineArc
import Langlands.AlgebraicGeometry.MovingPointIncidenceProof
import Langlands.AnthropicFLT.Theorems.Thm_Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType

/-! # One moving jet condition in the presence of fixed jets -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

universe u v w z
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.Picard Langlands.AffineJet
open scoped ENat

namespace Langlands.Ngo.Nonstandard
open Hitchin

namespace MovingJet

variable {K Ω J : Type u} [Field K] [Field Ω] {n N : ℕ}

/-- A jet whose coefficients belong to the ground field gives a point
of full codimension in the affine jet space over that field. -/
theorem coheight_fixed [Fintype J] (φ : K →+* Ω) (a : J × Fin N → K) :
    coheight (point φ (φ ∘ a)) = (Fintype.card (J × Fin N) : ℕ∞) := by
  let F := MvPolynomial.eval a
  have he : point φ (φ ∘ a) = point (RingHom.id K) a := by
    apply PrimeSpectrum.ext
    ext p
    change MvPolynomial.eval₂ φ (φ ∘ a) p = 0 ↔ MvPolynomial.eval a p = 0
    rw [← MvPolynomial.eval₂_comp, ← map_zero φ, φ.injective.eq_iff]
  rw [he]
  have hs : Function.Surjective F := fun c => ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩
  have : (RingHom.ker F).IsPrime := RingHom.ker_isPrime F
  have h := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType K (RingHom.ker F)
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (f := F) hs),
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    zero_add, add_zero, WithBot.coe_eq_coe, ENat.card_eq_coe_fintype_card] at h
  exact (idealHeight_eq_coheight (.of (MvPolynomial (J × Fin N) K)) (point (RingHom.id K) a)).symm.trans h

/-- Joint evaluation at a field-valued point recovers each block of coefficients. -/
theorem block (φ : K →+* Ω) (a : Fin n × (J × Fin N) → Ω) (i : Fin n) :
    blockProjection K (J × Fin N) i (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom φ a))
        (IsLocalRing.closedPoint Ω)) = point φ (fun j => a (i, j)) := by
  apply PrimeSpectrum.ext
  ext p
  change MvPolynomial.eval₂Hom φ a (MvPolynomial.rename (Prod.mk i) p) ∈ IsLocalRing.maximalIdeal Ω ↔
    MvPolynomial.eval₂Hom φ (fun j => a (i, j)) p = 0
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, MvPolynomial.eval₂Hom_rename]
  rfl

/-- Block zero costs at least two conditions. Each remaining block is rational. -/
def Obstruction (φ : K →+* Ω) (a : Fin (n + 1) × (J × Fin N) → Ω) : Prop :=
  2 ≤ coheight (point φ (fun j => a (0, j))) ∧
  ∀ i : Fin n, ∃ w : J × Fin N → K, (fun j => a (i.succ, j)) = φ ∘ w

theorem Obstruction.cost [Fintype J] {φ : K →+* Ω} {a : Fin (n + 1) × (J × Fin N) → Ω}
    (h : Obstruction φ a) :
    ((n * Fintype.card (J × Fin N) : ℕ) : ℕ∞) + 2 ≤ coheight
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom φ a)) (IsLocalRing.closedPoint Ω)) := by
  refine le_trans ?_ (blockCoheight.{u,u} K (J × Fin N) (n + 1) _)
  rw [Fin.sum_univ_succ, block, add_comm _ (2 : ℕ∞)]
  apply add_le_add h.1
  have he (i : Fin n) : coheight (blockProjection K (J × Fin N) i.succ
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom φ a)) (IsLocalRing.closedPoint Ω))) =
      (Fintype.card (J × Fin N) : ℕ∞) := by
    obtain ⟨w, hw⟩ := h.2 i
    rw [block, hw]
    exact coheight_fixed φ w
  simp [he]

variable {k : Type u} [Field k] {X A : Over (Spec (.of k))} {C : Over X.left}

/-- The failure at some moving point admits simultaneous disc charts over
algebraically closed fields of definition of that point. The other `n` jets
have all coefficients in the field of definition. -/
def HasFailure (e : (schemeYoneda (Spec (.of k))).obj A ≅ base X C) (J : Type u) (n N : ℕ)
    (b : Spec (.of Ω) ⟶ A.left) : Prop :=
  ∃ x : Spec (.of Ω) ⟶ X.left, x ≫ X.hom = b ≫ A.hom ∧
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : K →+* Ω)
      (t : Spec (.of K) ⟶ Spec (.of k)) (y : Spec (.of K) ⟶ X.left)
      (hb : b ≫ A.hom = Spec.map (CommRingCat.ofHom φ) ≫ t),
      y ≫ X.hom = t → Spec.map (CommRingCat.ofHom φ) ≫ y = x →
      ∃ (δ : Fin (n + 1) → FormalDisc X t) (τ : ∀ i, DiscTrivialization C (δ i) J),
        (δ 0).point = y ∧ Function.Injective (fun i => (δ i).point) ∧
        Obstruction φ (jetTuple (N := N) φ rfl δ τ (pointSection e b hb))

/-- Flat evaluation on the space of sections, for exactly `n+1` points. -/
def JointFlat (e : (schemeYoneda (Spec (.of k))).obj A ≅ base X C) (J : Type u) (n N : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec (.of k))
    (δ : Fin (n + 1) → FormalDisc X t), Function.Injective (fun i => (δ i).point) →
    ∀ τ : ∀ i, DiscTrivialization C (δ i) J,
      ∃ ε : pullback A.hom t ⟶ Spec (.of (MvPolynomial (Fin (n + 1) × (J × Fin N)) K)),
        Flat ε ∧ ∀ (Ω : Type u) [Field Ω] (φ : K →+* Ω) (b : Spec (.of Ω) ⟶ A.left)
          (hb : b ≫ A.hom = Spec.map (CommRingCat.ofHom φ) ≫ t),
          pullback.lift b (Spec.map (CommRingCat.ofHom φ)) hb ≫ ε =
            Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom φ
              (jetTuple φ rfl δ τ (pointSection e b hb))))

/-- Only one marked point moves, so projection loses at most one dimension. -/
theorem HasFailure.cost [SmoothOfRelativeDimension 1 X.hom] [IsLocallyNoetherian A.left]
    [IsAlgClosed Ω] [Fintype J] {e : (schemeYoneda (Spec (.of k))).obj A ≅ base X C}
    {b : Spec (.of Ω) ⟶ A.left} (h : HasFailure e J n N b) (hf : JointFlat e J n N) :
    ((n * Fintype.card (J × Fin N) : ℕ) : ℕ∞) + 1 ≤ coheight (b (IsLocalRing.closedPoint Ω)) := by
  obtain ⟨x, hx, bad⟩ := h
  obtain ⟨K, _, _, φ, t, y, ht, _, hyt, hyx, hproj⟩ :=
    configurationField.{u} _ X.left A.left X.hom A.hom Ω (b ≫ A.hom) 1 (fun _ => x)
      (Function.injective_of_subsingleton _) (fun _ => hx)
  obtain ⟨δ, τ, _, inj, ho⟩ := bad K φ t (y 0) ht.symm (hyt 0) (hyx 0)
  obtain ⟨ε, _, hε⟩ := hf K t δ inj τ
  let l := pullback.lift b (Spec.map (CommRingCat.ofHom φ)) ht.symm
  let z := l (IsLocalRing.closedPoint Ω)
  have hz : pullback.fst A.hom t z = b (IsLocalRing.closedPoint Ω) :=
    congrArg (fun g : Spec (.of Ω) ⟶ A.left => g (IsLocalRing.closedPoint Ω))
      (pullback.lift_fst b (Spec.map (CommRingCat.ofHom φ)) ht.symm)
  apply (ENat.add_le_add_iff_right (ENat.natCast_ne_top 1)).mp
  refine le_trans ?_ ((coheight_apply_le_of_flat ε z).trans ((hproj z).trans_eq (by rw [hz])))
  change _ ≤ coheight ((l ≫ ε) (IsLocalRing.closedPoint Ω))
  rw [show l ≫ ε = _ from hε Ω φ b ht.symm, add_assoc, Nat.cast_one, one_add_one_eq_two]
  exact ho.cost

end MovingJet

namespace CameralChartData
attribute [local instance] affine finiteI characters cocharacters group
variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

/-- Uniform simultaneous evaluation with one extra moving point. -/
theorem movingThreshold [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (H : CameralChartData.{u,v,w,z} X) (n N : ℕ) :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ (A : Over (Spec (.of k))) (e : (schemeYoneda (Spec (.of k))).obj A ≅ base X (H.E.twistedBase D))
        (J : Type u), MovingJet.JointFlat e J n N := by
  obtain ⟨d, hd⟩ := (toralTwistJetInterpolation k H.G H.pin H.good H.i X H.preserves H.E).2 (n + 1) N
  refine ⟨d, ?_⟩
  intro D hD A e J K _ _ t δ inj τ
  exact hd D hD A e K t (n + 1) le_rfl δ inj N le_rfl J τ

end CameralChartData
end Langlands.Ngo.Nonstandard
