import Langlands.BaseChange.Unitary.FrobeniusFactorCoordinates

/-!
# Unitary elements supported on one field factor

For a pair `w < w̄` of distinct conjugate indices of an unramified unitary datum, every
`a ∈ GL_n(B_w)` is the `w`-component of exactly one unitary element supported on `{w, w̄}`:
its `w̄`-component is determined by `a` (`pairedPartner`). This gives the homomorphism
`pairedUnitary w : GL_n(B_w) →* G`. For a fixed index `w = w̄`, a matrix fixed by the twist of
the factor gives a unitary element supported on `{w}` (`fixedPi_mem_G`).
-/

set_option autoImplicit false

open Matrix

namespace Langlands.BaseChange.Unitary

noncomputable section

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum n)

/-- The twist of a fixed factor. -/
abbrev fixedTwist (w : D.FixedIndex) : MulAut (GL (Fin n) (D.B w)) :=
  D.factorFormTwist w * generalLinearCoeffAut (D.fixedConj w w.property)

theorem bar_ne_self_of_paired [LinearOrder D.W] (w : D.PairedIndex) : D.bar w ≠ w :=
  fun h => (ne_of_lt w.property) h.symm

/-- The component at `bar w` determined by the component `a` at a paired index `w`. -/
def pairedPartner [LinearOrder D.W] (w : D.PairedIndex) :
    GL (Fin n) (D.B w) →* GL (Fin n) (D.B (D.bar w)) :=
  (GeneralLinearGroup.map (D.c w).symm.toRingHom).comp
    (D.factorFormTwist w).symm.toMonoidHom

theorem map_pairedPartner [LinearOrder D.W] (w : D.PairedIndex) (a : GL (Fin n) (D.B w)) :
    GeneralLinearGroup.map (D.c w).toRingHom (D.pairedPartner w a) =
      (D.factorFormTwist w).symm a := by
  apply Units.ext
  ext i j
  simp [pairedPartner]

/-- The componentwise element with `a` at a paired index `w` and its partner at `bar w`. -/
def pairedPi [LinearOrder D.W] (w : D.PairedIndex) :
    GL (Fin n) (D.B w) →* ∀ v, GL (Fin n) (D.B v) where
  toFun a := Pi.mulSingle (w : D.W) a * Pi.mulSingle (D.bar w) (D.pairedPartner w a)
  map_one' := by simp
  map_mul' a b := by
    rw [Pi.mulSingle_mul, map_mul, Pi.mulSingle_mul]
    exact ((Pi.mulSingle_commute (D.bar_ne_self_of_paired w).symm _ _).mul_mul_mul_comm _ _)

theorem pairedPi_self [LinearOrder D.W] (w : D.PairedIndex) (a : GL (Fin n) (D.B w)) :
    D.pairedPi w a w = a := by
  simp [pairedPi, Pi.mulSingle_eq_of_ne (D.bar_ne_self_of_paired w).symm]

theorem pairedPi_bar [LinearOrder D.W] (w : D.PairedIndex) (a : GL (Fin n) (D.B w)) :
    D.pairedPi w a (D.bar w) = D.pairedPartner w a := by
  simp [pairedPi, Pi.mulSingle_eq_of_ne (D.bar_ne_self_of_paired w)]

theorem pairedPi_of_ne [LinearOrder D.W] (w : D.PairedIndex) (a : GL (Fin n) (D.B w)) {v : D.W}
    (hv : v ≠ w) (hv' : v ≠ D.bar w) : D.pairedPi w a v = 1 := by
  simp [pairedPi, Pi.mulSingle_eq_of_ne hv, Pi.mulSingle_eq_of_ne hv']

theorem pairedPi_mem_G [LinearOrder D.W] (w : D.PairedIndex) (a : GL (Fin n) (D.B w)) :
    MulEquiv.piUnits.symm (D.pairedPi w a) ∈ D.G := by
  rw [D.mem_G_iff]
  apply D.factorCoordinates.injective
  have hc (g : ∀ v, GL (Fin n) (D.B v)) (v : D.W) :
      D.matrixComponent (MulEquiv.piUnits.symm g) v = g v := by
    simp [matrixComponent]
  apply Prod.ext
  · funext v
    rw [factorCoordinates_twist_fixed, factorCoordinates_fixed, hc]
    have hvw : (v : D.W) ≠ w := fun h => D.bar_ne_self_of_paired w (h ▸ v.property)
    have hvw' : (v : D.W) ≠ D.bar w := fun h => D.bar_ne_self_of_paired w (by
      have := v.property; rw [h, D.bar_involutive] at this; exact this.symm)
    rw [D.pairedPi_of_ne w a hvw hvw', map_one]
  · funext u
    rw [factorCoordinates_twist_paired, factorCoordinates_paired, hc, hc]
    by_cases hu : u = w
    · subst hu
      rw [D.pairedPi_self, D.pairedPi_bar, D.map_pairedPartner, MulEquiv.apply_symm_apply]
    · have hu1 : (u : D.W) ≠ w := fun h => hu (Subtype.ext h)
      have hu2 : (u : D.W) ≠ D.bar w := by
        intro h
        have hp := u.property
        rw [h, D.bar_involutive] at hp
        exact lt_asymm w.property hp
      have hu3 : D.bar (u : D.W) ≠ w := by
        intro h
        exact hu2 (by rw [← h, D.bar_involutive])
      have hu4 : D.bar (u : D.W) ≠ D.bar w := fun h => hu1 (D.bar_involutive.injective h)
      rw [D.pairedPi_of_ne w a hu1 hu2, D.pairedPi_of_ne w a hu3 hu4, map_one, map_one,
        map_one]

/-- The unitary element with paired coordinate `a` at `w`. -/
def pairedUnitary [LinearOrder D.W] (w : D.PairedIndex) : GL (Fin n) (D.B w) →* D.G :=
  MonoidHom.codRestrict (MulEquiv.piUnits.symm.toMonoidHom.comp (D.pairedPi w))
    D.G (D.pairedPi_mem_G w)

theorem matrixComponent_pairedUnitary [LinearOrder D.W] (w : D.PairedIndex)
    (a : GL (Fin n) (D.B w)) (v : D.W) :
    D.matrixComponent (D.pairedUnitary w a : D.H) v = D.pairedPi w a v := by
  simp [matrixComponent, pairedUnitary]

/-- The componentwise element with a twist-fixed matrix at a fixed index. -/
def fixedPi [LinearOrder D.W] (w : D.FixedIndex) : GL (Fin n) (D.B w) →* ∀ v, GL (Fin n) (D.B v) :=
  MonoidHom.mulSingle (fun v => GL (Fin n) (D.B v)) (w : D.W)

theorem fixedPi_mem_G [LinearOrder D.W] (w : D.FixedIndex) {X : GL (Fin n) (D.B w)}
    (hX : D.fixedTwist w X = X) :
    MulEquiv.piUnits.symm (D.fixedPi w X) ∈ D.G := by
  rw [D.mem_G_iff]
  apply D.factorCoordinates.injective
  have hc (g : ∀ v, GL (Fin n) (D.B v)) (v : D.W) :
      D.matrixComponent (MulEquiv.piUnits.symm g) v = g v := by
    simp [matrixComponent]
  apply Prod.ext
  · funext v
    rw [factorCoordinates_twist_fixed, factorCoordinates_fixed, hc]
    by_cases hv : v = w
    · subst hv
      simpa [fixedPi] using hX
    · have hv' : (v : D.W) ≠ w := fun h => hv (Subtype.ext h)
      simp [fixedPi, Pi.mulSingle_eq_of_ne hv']
  · funext u
    rw [factorCoordinates_twist_paired, factorCoordinates_paired, hc, hc]
    have hu1 : (u : D.W) ≠ w := fun h => D.bar_ne_self_of_paired u (h ▸ w.property)
    have hu3 : D.bar (u : D.W) ≠ w := by
      intro h
      apply hu1
      rw [← D.bar_involutive (u : D.W), h, w.property]
    simp [fixedPi, Pi.mulSingle_eq_of_ne hu1, Pi.mulSingle_eq_of_ne hu3]

end UnramifiedUnitaryDatum

end

end Langlands.BaseChange.Unitary
