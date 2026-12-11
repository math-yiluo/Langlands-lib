import Langlands.Shimura.Unitary.CentralExchangeSplitting
import Mathlib.RingTheory.Etale.Field

/-! # Paired coordinates for an involutive split étale algebra -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {k C : Type} [CommRing k] [CommRing C] [Algebra k C] (τ : AlgebraInvolution k C)

/-- On a commutative algebra, an algebra involution is an algebra automorphism. -/
def commutativeAlgEquiv : C ≃ₐ[k] C where
  toFun := τ
  invFun := τ
  left_inv := τ.involutive
  right_inv := τ.involutive
  map_mul' x y := (τ.apply_mul x y).trans (mul_comm _ _)
  map_add' := τ.apply_add
  commutes' := τ.apply_algebraMap

local notation "I" => PrimeSpectrum C

/-- The permutation of the geometric factors induced by the involution. -/
def primeExchange (p : I) : I := p.comap τ.commutativeAlgEquiv.toRingHom

theorem primeExchange_involutive : Function.Involutive τ.primeExchange := by
  intro p
  unfold primeExchange
  rw [← PrimeSpectrum.comap_comp_apply]
  have h : τ.commutativeAlgEquiv.toRingHom.comp τ.commutativeAlgEquiv.toRingHom =
      RingHom.id C := RingHom.ext τ.involutive
  rw [h, PrimeSpectrum.comap_id]

/-- An algebra product with the two factors exchanged by the involution gives
the central idempotent splitting used for similitude points. -/
def CentralExchangeSplitting.ofAlgebraProduct {Q : Type} [CommRing Q] [Algebra k Q]
    (e : C ≃ₐ[k] Q × Q) (h : ∀ x, e (τ x) = ((e x).2, (e x).1)) :
    CentralExchangeSplitting τ Q where
  idempotent := e.symm (1, 0)
  idempotent_mul_self := by
    apply e.injective
    simp
  idempotent_mul_comm _ := mul_comm _ _
  involution_idempotent := by
    apply e.injective
    ext <;> simp [h]
  projection := (RingHom.fst Q Q).comp e.toRingHom
  lift x := e.symm (x, 0)
  lift_mul x y := by
    apply e.injective
    simp
  projection_lift x := by simp
  lift_projection x := by
    apply e.injective
    ext <;> simp

section Representatives

private def factorRank [Finite I] : I → ℕ :=
  letI := Fintype.ofFinite I
  fun p => (Fintype.equivFin I p).val

private theorem factorRank_injective [Finite I] : Function.Injective (factorRank (C := C)) := by
  let : Fintype I := Fintype.ofFinite I
  intro p q h
  exact (Fintype.equivFin I).injective (Fin.ext h)

private def selected (τ : AlgebraInvolution k C) [Finite I] (p : I) : Prop :=
  factorRank p < factorRank (τ.primeExchange p)

/-- Choose one factor in each orbit of a fixed-point-free involution on the
finite spectrum, using an ordering of the factors. -/
def exchangeRepresentatives (τ : AlgebraInvolution k C) [Finite I] : Type :=
  {p : I // selected τ p}

instance [Finite I] : Finite τ.exchangeRepresentatives := inferInstanceAs (Finite {p : I // selected τ p})

private theorem not_selected_exchange [Finite I] {p : I} (hp : selected τ p) :
    ¬ selected τ (τ.primeExchange p) := by
  unfold selected at hp ⊢
  rw [τ.primeExchange_involutive p]
  exact Nat.not_lt_of_ge (Nat.le_of_lt hp)

private theorem selected_exchange [Finite I] {p : I}
    (hne : τ.primeExchange p ≠ p) (hp : ¬ selected τ p) :
    selected τ (τ.primeExchange p) := by
  unfold selected at hp ⊢
  rw [τ.primeExchange_involutive p]
  exact lt_of_le_of_ne (Nat.le_of_not_gt hp)
    (fun h => hne (factorRank_injective h))

end Representatives

section Coordinates

variable {F B : Type} [Field F] [CommRing B] [Algebra F B] [IsSepClosed F]
  [Algebra.EssFiniteType F B] [Algebra.FormallyEtale F B]
  (σ : AlgebraInvolution F B)

local notation "e" => Algebra.FormallyEtale.equivPiOfIsSepClosed F B

theorem primeExchange_ne_self [CharZero F] (a : Bˣ) (ha : σ (a : B) = -(a : B))
    (p : PrimeSpectrum B) :
    σ.primeExchange p ≠ p := by
  intro hp
  have hunit : IsUnit (e (a : B) p) :=
    (a.isUnit.map (e).toAlgHom).map (Pi.evalRingHom (fun _ : PrimeSpectrum B => F) p)
  have he := Algebra.FormallyEtale.equivPiOfIsSepClosed_comap σ.commutativeAlgEquiv.toAlgHom
    (a : B) p
  change e (a : B) (σ.primeExchange p) = e (σ (a : B)) p at he
  rw [hp, ha, _root_.map_neg, Pi.neg_apply] at he
  apply hunit.ne_zero
  linear_combination he / 2

variable [Finite (PrimeSpectrum B)]

/-- A split finite étale algebra with a fixed-point-free involution identifies
with two copies of the coordinate algebra on a set of orbit representatives. -/
def pairedFiniteEtaleAlgebraEquiv (hne : ∀ p : PrimeSpectrum B, σ.primeExchange p ≠ p) :
    B ≃ₐ[F] (σ.exchangeRepresentatives → F) × (σ.exchangeRepresentatives → F) := by
  classical
  let φ : B →ₐ[F] (σ.exchangeRepresentatives → F) × (σ.exchangeRepresentatives → F) :=
    { toFun := fun x => (fun j => e x j.val, fun j => e x (σ.primeExchange j.val))
      map_one' := by ext j <;> simp
      map_mul' := fun x y => by ext j <;> simp
      map_zero' := by ext j <;> simp
      map_add' := fun x y => by ext j <;> simp
      commutes' := fun r => by ext j <;> simp }
  refine AlgEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x y h
    apply (e).injective
    funext p
    by_cases hp : selected σ p
    · exact congr_fun (congrArg Prod.fst h) ⟨p, hp⟩
    · have hpb := selected_exchange σ (hne p) hp
      have hxy := congr_fun (congrArg Prod.snd h)
        (⟨σ.primeExchange p, hpb⟩ : σ.exchangeRepresentatives)
      change e x (σ.primeExchange (σ.primeExchange p)) =
        e y (σ.primeExchange (σ.primeExchange p)) at hxy
      rw [σ.primeExchange_involutive p] at hxy
      exact hxy
  · intro y
    let z (p : PrimeSpectrum B) :=
      if hp : selected σ p then y.1 ⟨p, hp⟩
      else y.2 ⟨σ.primeExchange p, selected_exchange σ (hne p) hp⟩
    refine ⟨(e).symm z, Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
    · change e ((e).symm z) j.val = y.1 j
      rw [(e).apply_symm_apply]
      exact dite_eq_left j.property
    · change e ((e).symm z) (σ.primeExchange j.val) = y.2 j
      rw [(e).apply_symm_apply]
      have hj :
          (⟨σ.primeExchange (σ.primeExchange j.val),
            selected_exchange σ (hne (σ.primeExchange j.val)) (not_selected_exchange σ j.property)⟩ :
              σ.exchangeRepresentatives) = j :=
        Subtype.ext (σ.primeExchange_involutive j.val)
      simp only [z, dite_eq_right (not_selected_exchange σ j.property), hj]

theorem pairedFiniteEtaleAlgebraEquiv_involution
    (hne : ∀ p : PrimeSpectrum B, σ.primeExchange p ≠ p) (x : B) :
    σ.pairedFiniteEtaleAlgebraEquiv hne (σ x) =
      ((σ.pairedFiniteEtaleAlgebraEquiv hne x).2,
       (σ.pairedFiniteEtaleAlgebraEquiv hne x).1) := by
  apply Prod.ext
  · funext j
    exact (Algebra.FormallyEtale.equivPiOfIsSepClosed_comap σ.commutativeAlgEquiv.toAlgHom
      x j.val).symm
  · funext j
    change e (σ x) (σ.primeExchange j.val) = e x j.val
    have h := Algebra.FormallyEtale.equivPiOfIsSepClosed_comap σ.commutativeAlgEquiv.toAlgHom
      x (σ.primeExchange j.val)
    change e x (σ.primeExchange (σ.primeExchange j.val)) = e (σ x) (σ.primeExchange j.val) at h
    rw [σ.primeExchange_involutive j.val] at h
    exact h.symm

end Coordinates

end Langlands.Shimura.AlgebraInvolution
