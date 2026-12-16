import Langlands.Endoscopy.Real.RealEllipticPairingStatement
import Langlands.Endoscopy.Real.RealEllipticDualProof
import Langlands.Endoscopy.Real.RealEllipticFourierProof
import Mathlib.Analysis.Normed.Ring.Finite

/-! # Perfect duality for the twisted compact elliptic torus -/

namespace Langlands.Endoscopy.Real

open EllipticCohomology (Frequency comparison fourier fourier_comparison wave)
open EllipticWeil (normalClass)

namespace EllipticPairing

variable {m : ℕ}

private theorem wave_norm (d : Frequency m) (x : PairSigns m × (Fin m → Circle)) :
    ‖(wave d x : ℂ)‖ = 1 := by
  have hs : ‖(signLabel m d.1 x.1 : ℂ)‖ = 1 :=
    (((Units.coeHom ℂ).comp (signLabel m d.1)).isOfFinOrder
      (isOfFinOrder_of_finite x.1)).norm_eq_one
  change ‖((signLabel m d.1 x.1 * ∏ i, Circle.toUnits (x.2 i) ^ d.2.toAdd i : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_mul, norm_mul, hs, one_mul, Units.coe_prod, norm_prod]
  simp [Units.val_zpow_eq_zpow_val, norm_zpow]

private def basisWeight (i : Fin m) : Multiplicative (Fin m → ℤ) :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem weight_product (n : Multiplicative (Fin m → ℤ)) :
    (∏ i, basisWeight i ^ n.toAdd i) = n := by
  apply Multiplicative.toAdd.injective
  funext j
  rw [toAdd_prod, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [basisWeight, toAdd_zpow]
  · intro i _ h
    simp [basisWeight, toAdd_zpow, Pi.single_eq_of_ne (Ne.symm h)]
  · simp

private theorem wave_basis (z : PairSigns m) (u : Fin m → Circle) (i : Fin m) :
    wave (1, basisWeight i) (z, u) = Circle.toUnits (u i) := by
  change signLabel m 1 z * (∏ j, Circle.toUnits (u j) ^ (basisWeight i).toAdd j) = _
  rw [map_one, MonoidHom.one_apply, one_mul, Finset.prod_eq_single i]
  · simp [basisWeight]
  · intro j _ h
    simp [basisWeight, Pi.single_eq_of_ne h]
  · simp

/-- Apply the label comparison to the two projections, whose joint map is the identity. -/
private theorem sign_dual (χ : PairSigns m →* ℂˣ) : ∃ z, ∀ s, signLabel m s z = χ s := by
  let p := MonoidHom.fst (PairSigns m) ℤˣ
  let q := MonoidHom.snd (PairSigns m) ℤˣ
  have he : Function.Bijective (p.prod q) := by
    have h : ⇑(p.prod q) = id := by funext y; rfl
    rw [h]
    exact Function.bijective_id
  have hb := (realEllipticLabel (m := m) p q he).1
  obtain ⟨z, hz⟩ := hb.2 (χ.comp (p.domRestrict q.ker))
  refine ⟨z, fun s => (signLabel_comm s z).trans ?_⟩
  have h := DFunLike.congr_fun hz (⟨(s, 1), rfl⟩ : q.ker)
  simpa only [kernelLabel, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply,
    MonoidHom.domRestrict_apply, Subgroup.coe_subtype, show p (s, 1) = s from rfl] using h

/-- Recover a point of the compact coordinate group by restriction to signs
and evaluation at the standard integral weights. -/
private theorem wave_dual (L : Frequency m →* Circle) :
    ∃! x, ∀ d : Frequency m, wave d x = Circle.toUnits (L d) := by
  let χ := Circle.toUnits.comp L
  obtain ⟨z, hz⟩ := sign_dual (χ.comp (MonoidHom.inl _ _))
  have hs (s : PairSigns m) : signLabel m s z = χ (s, 1) := hz s
  let u := fun i : Fin m => L (1, basisWeight i)
  refine ⟨(z, u), ?_, ?_⟩
  · rintro ⟨s, n⟩
    let f := χ.comp (MonoidHom.inr _ _)
    have hn : f n = ∏ i, Circle.toUnits (u i) ^ n.toAdd i := by
      calc
        f n = f (∏ i, basisWeight i ^ n.toAdd i) := congrArg f (weight_product n).symm
        _ = _ := by
          simp only [map_prod, map_zpow]
          rfl
    change signLabel m s z * (∏ i, Circle.toUnits (u i) ^ n.toAdd i) = χ (s, n)
    rw [hs, ← hn]
    change χ (s, 1) * χ (1, n) = _
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  · rintro ⟨w, v⟩ h
    refine Prod.ext (signLabel_injective m (MonoidHom.ext fun s => ?_)) ?_
    · change signLabel m w s = signLabel m z s
      rw [signLabel_comm w, signLabel_comm z, hs]
      have he := h (s, 1)
      change signLabel m s w * (∏ i, Circle.toUnits (v i) ^ (0 : Fin m → ℤ) i) = χ (s, 1) at he
      simpa using he
    · change v = u
      funext i
      exact Circle.ext (congrArg Units.val ((wave_basis w v i).symm.trans (h (1, basisWeight i))))

private theorem reverse_dual {P : Pairing m} (h : Normalized P) (L : EllipticWeil.H1 m →* Circle) :
    ∃! x, ∀ y, P y x = Circle.toUnits (L y) := by
  obtain ⟨x, hx, huniq⟩ := wave_dual (L.comp (normalClass m))
  refine ⟨comparison m x, ?_, ?_⟩
  · intro y
    obtain ⟨d, rfl⟩ := (realEllipticDual m).2 y
    exact (normalized_iff.mp h d x).trans (hx d)
  · intro p hp
    obtain ⟨z, rfl⟩ := (realEllipticCohomology m).2 p
    exact congrArg (comparison m) (huniq z fun d =>
      (normalized_iff.mp h d z).symm.trans (hp (normalClass m d)))

end EllipticPairing

open EllipticPairing

/-- The unique normalized pairing identifies each side with the stated character group
of the other, in every rank. -/
theorem realEllipticPairing : RealEllipticPairingStatement := by
  intro m
  let e := MulEquiv.ofBijective (normalClass m) (realEllipticDual m)
  let Q : Pairing m := (fourier realEllipticCohomology m).comp e.symm.toMonoidHom
  have hQ (d : Frequency m) : Q (normalClass m d) = fourier realEllipticCohomology m d := by
    change fourier realEllipticCohomology m (e.symm (e d)) = _
    rw [e.symm_apply_apply]
  have hu (P : Pairing m) (h : Normalized P) : P = Q := by
    apply MonoidHom.ext
    intro y
    obtain ⟨d, rfl⟩ := (realEllipticDual m).2 y
    exact (h.fourier realEllipticCohomology d).trans (hQ d).symm
  refine ⟨⟨Q, normalized_iff.mpr ?_, hu⟩, ?_⟩
  · intro d x
    rw [hQ, fourier_comparison]
  · intro P h
    refine ⟨?_, ?_, reverse_dual h⟩
    · rw [hu P h]
      exact (realEllipticFourier.bijective realEllipticCohomology m).comp e.symm.bijective
    · intro y p
      obtain ⟨d, rfl⟩ := (realEllipticDual m).2 y
      obtain ⟨x, rfl⟩ := (realEllipticCohomology m).2 p
      rw [normalized_iff.mp h]
      exact wave_norm d x

end Langlands.Endoscopy.Real
