import Langlands.Endoscopy.CoTempered.ComponentRelativeCharacter
import Langlands.Endoscopy.CoTempered.ComponentOppositeCell

/-! # The relative character of a refinement between opposite parabolics -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
namespace Langlands.Endoscopy.CoTempered.ComponentEuler
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric Support
universe g g'

section Moduli
variable {A : Type g} [Group A] [TopologicalSpace A] [LocallyCompactSpace A]
    [NonarchimedeanGroup A] {P Q N R M : Subgroup A}
    (d : IsSemidirectDecomposition P (P ⊓ Q) N) (hN : IsClosed (N : Set A))

theorem Support.IsPositiveSmooth.closedHalf (P : Subgroup A)
    (h : P ≤ Subgroup.normalizer (N : Set A)) :
    IsPositiveSmooth (HaarModulus.closedHalfCharacter N hN P h) := by
  let δ := HaarModulus.closedRestrictCharacter N hN P h
  refine ⟨Jacquet.positiveHalfCharacter δ, ?_, rfl⟩
  have he : (Jacquet.positiveHalfCharacter δ).ker = δ.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    constructor
    · intro hx
      rw [← Jacquet.positiveHalfCharacter_sq δ x, hx, one_pow]
    · intro hx
      apply Units.ext
      rw [Jacquet.positiveHalfCharacter_apply, hx, Units.val_one, NNReal.sqrt_one]
  rw [he]
  exact HaarModulus.isOpen_ker_closedRestrictCharacter N hN P h

variable [SecondCountableTopology A] (hp : Continuous d.projection)
    (hR : IsClosed (R : Set A)) (hQ : IsClosed (Q : Set A))
    (hRP : R ≤ P) (hNR : N ≤ R) (hMR : M ≤ R) (hMQ : M ≤ Q)

include hp hNR in
/-- In an intermediate subgroup containing the outer radical, the relative
factor against the opposite subgroup is the full outer modulus. -/
theorem Support.relativeCharacter_eq_half_sq (m : M) :
    relativeCharacter hR hQ hMR hMQ m =
      HaarModulus.closedHalfCharacter N hN P d.le_normalizer
        (Subgroup.inclusion (hMR.trans hRP) m) ^ 2 := by
  have he : ∃ e : IsSemidirectDecomposition R (R ⊓ Q) N, Continuous e.projection := by
    have hh : ∃ e : IsSemidirectDecomposition R ((P ⊓ Q) ⊓ R) N, Continuous e.projection :=
      ⟨d.restrict hRP hNR, d.continuous_restrict_projection hRP hNR hp⟩
    rwa [inf_comm (P ⊓ Q) R, ← inf_assoc, inf_eq_left.mpr hRP] at hh
  obtain ⟨e, hc⟩ := he
  let h₁ := Subgroup.le_normalizer (hMR m.property)
  let h₂ := Subgroup.le_normalizer ((le_inf hMR hMQ) m.property)
  let h₃ := d.le_normalizer (hRP (hMR m.property))
  let : LocallyCompactSpace N := hN.locallyCompactSpace
  rw [HaarModulus.closedHalfCharacter_eq, HaarModulus.halfCharacter_sq]
  change Jacquet.complexCharacter (HaarModulus.closedNormalizerCharacter R hR) ⟨m.val, h₁⟩ /
    Jacquet.complexCharacter (HaarModulus.closedNormalizerCharacter (R ⊓ Q) (hR.inter hQ))
      ⟨m.val, h₂⟩ = Jacquet.complexCharacter (HaarModulus.closedNormalizerCharacter N hN)
        ⟨m.val, h₃⟩
  have cancel (a b c : ℂˣ) (h : a = b * c) : a / b = c := by
    rw [h, div_eq_mul_inv, mul_comm b c, mul_inv_cancel_right]
  apply cancel
  apply Units.ext
  simp only [Units.val_mul, Jacquet.complexCharacter_apply,
    e.closedNormalizerCharacter_eq_mul hc hR (hR.inter hQ) hN m.val h₁ h₂ h₃,
    NNReal.coe_mul, Complex.ofReal_mul]
end Moduli

namespace InductionChart
variable {G : Type g} [Group G] [TopologicalSpace G]
    {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H] {D : IndexTwo H}
    {G' : Type g'} [Group G'] [TopologicalSpace G'] {L : Subgroup G'} {D' : IndexTwo L}
    (I O : InductionChart D D') (N : Subgroup H)

/-- Opposite charts in common Levi coordinates. The standard chart is
normalized on the whole parabolic and the other character is its inverse. -/
structure Opposed : Prop where
  dec : IsSemidirectDecomposition I.P (I.P ⊓ O.P) N
  continuous : Continuous dec.projection
  closed : IsClosed (N : Set H)
  radical : ∀ x : I.P, x.val ∈ N → I.p x = 1
  agree : ∀ x : I.P, ∀ h : x.val ∈ O.P, I.p x = O.p ⟨x.val, h⟩
  standard : ∀ x : I.P, I.χ (I.p x) =
    HaarModulus.closedHalfCharacter N closed I.P dec.le_normalizer x
  inverse : ∀ l, O.χ l = (I.χ l)⁻¹

namespace Opposed
variable {I O N} (a : Opposed I O N)
include a

theorem positive (S : I.Splitting) : IsPositiveSmooth I.χ := by
  have he : I.χ =
      (HaarModulus.closedHalfCharacter N a.closed I.P a.dec.le_normalizer).comp S.j := by
    ext x
    rw [MonoidHom.comp_apply, ← a.standard, S.section_eq]
  rw [he]
  exact (IsPositiveSmooth.closedHalf a.closed I.P a.dec.le_normalizer).comp S.j S.continuous

theorem positive_opposite [IsTopologicalGroup L] (S : I.Splitting) : IsPositiveSmooth O.χ := by
  have h : IsPositiveSmooth (1 : L →* ℂˣ) := by
    refine ⟨1, ?_, ?_⟩
    · simp
    · ext x
      simp [Jacquet.complexCharacter_apply]
  have he : O.χ = 1 / I.χ := by
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.div_apply, a.inverse, MonoidHom.one_apply, one_div]
  rw [he]
  exact h.div (a.positive S)

variable [SecondCountableTopology H] {R M : Subgroup H}
    (hR : IsClosed (R : Set H)) (hRP : R ≤ I.P) (hNR : N ≤ R)
    (hMR : M ≤ R) (hMQ : M ≤ O.P)

include hNR in
/-- Conversion from the opposite to the standard normalization. -/
theorem convert (m : M) :
    I.χ (I.p (Subgroup.inclusion (hMR.trans hRP) m)) =
      relativeCharacter hR O.closed hMR hMQ m *
        O.χ (O.p (Subgroup.inclusion hMQ m)) := by
  let x := Subgroup.inclusion (hMR.trans hRP) m
  have he : I.p x = O.p (Subgroup.inclusion hMQ m) := a.agree x (hMQ m.property)
  rw [relativeCharacter_eq_half_sq a.dec a.closed a.continuous hR O.closed hRP hNR hMR hMQ,
    a.inverse, ← he, ← a.standard, sq, mul_inv_cancel_right]
end Opposed
end InductionChart
end Langlands.Endoscopy.CoTempered.ComponentEuler
