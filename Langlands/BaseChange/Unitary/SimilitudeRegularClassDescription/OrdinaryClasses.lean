import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.Commutant

/-! # Ordinary regular classes and Gram parameters

Let `γ` be a regular semisimple similitude. An element `x` stably conjugate to `γ` is
`x = h γ h⁻¹` for an ambient unit `h` with the same multiplier; the Gram parameter
`a = h* h` then commutes with `γ`, so lies in `M[γ]`, and is self-adjoint. Conversely every
realized self-adjoint `a = h* h` in `M[γ]` gives the similitude `h γ h⁻¹` with the multiplier
of `γ`. Two such elements are conjugate under the similitude group exactly when their Gram
parameters differ by a centralizer change of frame `a ↦ s · t* a t`, with `t` a unit of `M[γ]`
and `s` a scalar multiplier. These are the computations of Labesse, Astérisque 257 (1999),
§2.5 (pp. 61–62), carried out in the group of units of the matrix algebra. -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.TraceFormula
open scoped BigOperators Matrix

namespace Langlands.BaseChange.Unitary

universe u v r

namespace OrdinaryClassAlgebra

variable {R : Type*} {A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (σ : AlgebraInvolution R A)

/-- A unit with `g σ(g) = c` has `σ(g) = g⁻¹ c`. -/
theorem units_eq_of_similitude {g : Aˣ} {c : Rˣ}
    (hg : g * σ.units g = AlgebraInvolution.scalarUnits c) :
    σ.units g = g⁻¹ * AlgebraInvolution.scalarUnits c := by
  rw [eq_inv_mul_iff_mul_eq]
  exact hg

/-- If `g` and `h g h⁻¹` are similitudes with the same multiplier, then the Gram parameter
`σ(h) h` commutes with `g`. -/
theorem commute_gram_of_conj {g h : Aˣ} {c : Rˣ}
    (hg : g * σ.units g = AlgebraInvolution.scalarUnits c)
    (hx : h * g * h⁻¹ * σ.units (h * g * h⁻¹) = AlgebraInvolution.scalarUnits c) :
    Commute (σ.units h * h) g := by
  set z : Aˣ := AlgebraInvolution.scalarUnits c with hzdef
  have hz : ∀ y : Aˣ, Commute z y := fun y => AlgebraInvolution.scalarUnits_commute c y
  rw [σ.units_mul, σ.units_mul, σ.units_inv, units_eq_of_similitude σ hg] at hx
  have hk : h * g * h⁻¹ * (σ.units h)⁻¹ * g⁻¹ * σ.units h * z = z := by
    calc h * g * h⁻¹ * (σ.units h)⁻¹ * g⁻¹ * σ.units h * z
        = h * g * h⁻¹ * ((σ.units h)⁻¹ * (g⁻¹ * z * σ.units h)) := by
          rw [mul_assoc g⁻¹ z, (hz (σ.units h)).eq]
          simp only [mul_assoc]
      _ = z := hx
  have hk1 : h * g * h⁻¹ * (σ.units h)⁻¹ * g⁻¹ * σ.units h = 1 := mul_eq_right.mp hk
  have he : σ.units h * h * g * (σ.units h * h)⁻¹ * g⁻¹ =
      σ.units h * (h * g * h⁻¹ * (σ.units h)⁻¹ * g⁻¹ * σ.units h) * (σ.units h)⁻¹ := by
    group
  rw [hk1, mul_one, mul_inv_cancel] at he
  have he' : σ.units h * h * g * (σ.units h * h)⁻¹ = g := mul_inv_eq_one.mp he
  exact (mul_inv_eq_iff_eq_mul.mp he')

/-- Conjugating a similitude by a frame whose Gram parameter commutes with it gives a
similitude with the same multiplier. -/
theorem conj_similitude_of_commute {g h : Aˣ} {c : Rˣ}
    (hg : g * σ.units g = AlgebraInvolution.scalarUnits c) (hc : Commute (σ.units h * h) g) :
    h * g * h⁻¹ * σ.units (h * g * h⁻¹) = AlgebraInvolution.scalarUnits c := by
  set z : Aˣ := AlgebraInvolution.scalarUnits c with hzdef
  have hz : ∀ y : Aˣ, Commute z y := fun y => AlgebraInvolution.scalarUnits_commute c y
  rw [σ.units_mul, σ.units_mul, σ.units_inv, units_eq_of_similitude σ hg]
  have hc' : g * (σ.units h * h)⁻¹ = (σ.units h * h)⁻¹ * g := hc.inv_left.eq.symm
  calc h * g * h⁻¹ * ((σ.units h)⁻¹ * (g⁻¹ * z * σ.units h))
      = h * (g * (σ.units h * h)⁻¹) * g⁻¹ * σ.units h * z := by
        rw [mul_assoc g⁻¹ z, (hz (σ.units h)).eq]
        group
    _ = z := by
        rw [hc']
        group

/-- The change of Gram parameter under conjugation by a similitude `p`, with
`t = h⁻¹ p h'`. -/
theorem gram_change {p h h' : Aˣ} {c : Rˣ}
    (hp : p * σ.units p = AlgebraInvolution.scalarUnits c) :
    σ.units h' * h' = AlgebraInvolution.scalarUnits c⁻¹ * σ.units (h⁻¹ * p * h') *
      (σ.units h * h) * (h⁻¹ * p * h') := by
  set z : Aˣ := AlgebraInvolution.scalarUnits c with hzdef
  have hz : ∀ y : Aˣ, Commute z y := fun y => AlgebraInvolution.scalarUnits_commute c y
  have hzi : AlgebraInvolution.scalarUnits c⁻¹ = z⁻¹ := map_inv _ c
  rw [hzi, σ.units_mul, σ.units_mul, σ.units_inv, units_eq_of_similitude σ hp,
    ← (hz p⁻¹).eq]
  simp only [mul_assoc]
  rw [(hz (σ.units h')).symm.left_comm]
  group

/-- A change of frame `h' = p⁻¹ h t` along a centralizer unit `t` with
`σ(h') h' = s σ(t) σ(h) h t` comes from the similitude `p = h t h'⁻¹` of multiplier `s⁻¹`. -/
theorem frame_similitude {h h' t : Aˣ} {s : Rˣ}
    (ha : σ.units h' * h' =
      AlgebraInvolution.scalarUnits s * σ.units t * (σ.units h * h) * t) :
    h * t * h'⁻¹ * σ.units (h * t * h'⁻¹) = AlgebraInvolution.scalarUnits s⁻¹ := by
  set z : Aˣ := AlgebraInvolution.scalarUnits s with hzdef
  have hz : ∀ y : Aˣ, Commute z⁻¹ y :=
    fun y => (AlgebraInvolution.scalarUnits_commute s y).inv_left
  have hzi : AlgebraInvolution.scalarUnits s⁻¹ = z⁻¹ := map_inv _ s
  have ha' : σ.units h' * h' = z * (σ.units t * (σ.units h * h) * t) := by
    rw [ha]
    simp only [mul_assoc]
  rw [hzi, σ.units_mul, σ.units_mul, σ.units_inv]
  calc h * t * h'⁻¹ * ((σ.units h')⁻¹ * (σ.units t * σ.units h))
      = h * t * (σ.units h' * h')⁻¹ * (σ.units t * σ.units h) := by group
    _ = h * t * (σ.units t * (σ.units h * h) * t)⁻¹ * (z⁻¹ * (σ.units t * σ.units h)) := by
        rw [ha', mul_inv_rev]
        simp only [mul_assoc]
    _ = z⁻¹ := by
        rw [(hz (σ.units t * σ.units h)).eq]
        group

end OrdinaryClassAlgebra

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

/-- The similitude equation of an element of the similitude group. -/
theorem matrixUnit_similitude (g : C.G) :
    C.matrixUnit g * C.adjoint.units (C.matrixUnit g) =
      AlgebraInvolution.scalarUnits (C.multiplier g) :=
  (C.adjoint.mem_similitudes_iff_units g.val).mp g.property

/-- The similitude with a prescribed matrix and multiplier. -/
def ofSimilitude (y : C.H) (c : Sˣ)
    (hy : y * C.adjoint.units y = AlgebraInvolution.scalarUnits c) : C.G :=
  ⟨(y, c), (C.adjoint.mem_similitudes_iff_units _).mpr hy⟩

@[simp] theorem matrixUnit_ofSimilitude (y : C.H) (c : Sˣ)
    (hy : y * C.adjoint.units y = AlgebraInvolution.scalarUnits c) :
    C.matrixUnit (C.ofSimilitude y c hy) = y := rfl

@[simp] theorem multiplier_ofSimilitude (y : C.H) (c : Sˣ)
    (hy : y * C.adjoint.units y = AlgebraInvolution.scalarUnits c) :
    C.multiplier (C.ofSimilitude y c hy) = c := rfl

/-- Similitudes are determined by their matrices and multipliers. -/
theorem similitude_ext {g g' : C.G} (h₁ : C.matrixUnit g = C.matrixUnit g')
    (h₂ : C.multiplier g = C.multiplier g') : g = g' :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- Units of `M[γ]` commute with the matrix of `γ`. -/
theorem commute_of_inRegularAlgebra {γ : C.G} (hγ : C.IsRegularSemisimple γ) {t : C.H}
    (ht : C.InRegularAlgebra γ t.val) : Commute t (C.matrixUnit γ) :=
  ((C.inRegularAlgebra_iff hγ _).mp ht).units_of_val

/-- An element stably conjugate to `γ` is presented by a regular Gram parameter. -/
theorem exists_regularGram {γ x : C.G} (hγ : C.IsRegularSemisimple γ)
    (hx : C.IsStablyConjugate γ x) :
    ∃ a : C.H, C.IsRegularGram γ a ∧ C.PresentsOrdinaryClass γ x a := by
  obtain ⟨hμ, h, hh⟩ := hx
  rw [MulAut.conj_apply] at hh
  have hc : Commute (C.adjoint.units h * h) (C.matrixUnit γ) := by
    apply OrdinaryClassAlgebra.commute_gram_of_conj C.adjoint (C.matrixUnit_similitude γ)
    rw [hh, hμ]
    exact C.matrixUnit_similitude x
  refine ⟨C.frameGram h, ⟨?_, ?_, h, rfl⟩, h, rfl, by rw [MulAut.conj_apply, hh]⟩
  · exact (C.inRegularAlgebra_iff hγ _).mpr hc.units_val
  · simp [frameGram]

/-- A regular Gram parameter presents an element stably conjugate to `γ`. -/
theorem exists_ordinaryClass {γ : C.G} (hγ : C.IsRegularSemisimple γ) {a : C.H}
    (ha : C.IsRegularGram γ a) :
    ∃ x : C.G, C.IsStablyConjugate γ x ∧ C.PresentsOrdinaryClass γ x a := by
  obtain ⟨hin, -, h, hh⟩ := ha
  have hc : Commute (C.adjoint.units h * h) (C.matrixUnit γ) := by
    have := C.commute_of_inRegularAlgebra hγ hin
    rw [← hh] at this
    exact this
  refine ⟨C.ofSimilitude (h * C.matrixUnit γ * h⁻¹) (C.multiplier γ)
    (OrdinaryClassAlgebra.conj_similitude_of_commute C.adjoint
      (C.matrixUnit_similitude γ) hc), ⟨rfl, h, rfl⟩, h, hh, rfl⟩

/-- Conjugacy of presented elements is equivalence of their Gram parameters. -/
theorem isConjugate_iff_isEquivalentRegularGram {γ x x' : C.G}
    (hγ : C.IsRegularSemisimple γ) (hμ : C.multiplier x = C.multiplier x') {a a' : C.H}
    (hx : C.PresentsOrdinaryClass γ x a) (hx' : C.PresentsOrdinaryClass γ x' a') :
    IsTwistedConjugate ⊤ (MonoidHom.id C.G) x x' ↔ C.IsEquivalentRegularGram γ a a' := by
  obtain ⟨h, rfl, hh⟩ := hx
  obtain ⟨h', rfl, hh'⟩ := hx'
  rw [MulAut.conj_apply] at hh hh'
  constructor
  · rintro ⟨p, -, hp⟩
    have hpm : (C.matrixUnit p)⁻¹ * C.matrixUnit x * C.matrixUnit p = C.matrixUnit x' := by
      rw [← map_inv, ← map_mul, ← map_mul, ← hp]
      rfl
    refine ⟨(C.multiplier p)⁻¹, h⁻¹ * C.matrixUnit p * h', ?_,
      OrdinaryClassAlgebra.gram_change C.adjoint (C.matrixUnit_similitude p)⟩
    rw [C.inRegularAlgebra_iff hγ]
    refine Commute.units_val ?_
    change _ * _ = _ * _
    rw [← hh, ← hh'] at hpm
    calc h⁻¹ * C.matrixUnit p * h' * C.matrixUnit γ
        = h⁻¹ * (C.matrixUnit p * (h' * C.matrixUnit γ * h'⁻¹) * (C.matrixUnit p)⁻¹) *
            (C.matrixUnit p) * h' := by group
      _ = C.matrixUnit γ * (h⁻¹ * C.matrixUnit p * h') := by
        rw [← hpm]
        group
  · rintro ⟨s, t, ht, ha⟩
    have htc := C.commute_of_inRegularAlgebra hγ ht
    refine ⟨C.ofSimilitude (h * t * h'⁻¹) s⁻¹
      (OrdinaryClassAlgebra.frame_similitude C.adjoint ha), Subgroup.mem_top _, ?_⟩
    apply C.similitude_ext
    · simp only [MonoidHom.id_apply, map_mul, map_inv, matrixUnit_ofSimilitude]
      rw [← hh, ← hh']
      calc (h * t * h'⁻¹)⁻¹ * (h * C.matrixUnit γ * h⁻¹) * (h * t * h'⁻¹)
          = h' * t⁻¹ * (C.matrixUnit γ * t) * h'⁻¹ := by group
        _ = h' * C.matrixUnit γ * h'⁻¹ := by
          rw [← htc.eq]
          group
    · simp only [MonoidHom.id_apply, map_mul, map_inv, multiplier_ofSimilitude]
      rw [← hμ, inv_inv]
      exact mul_inv_cancel_comm _ _

end SimilitudeModel

end Langlands.BaseChange.Unitary
