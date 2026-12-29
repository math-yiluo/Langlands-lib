import Langlands.Endoscopy.GeometricTransfer.KFixedMaximal

/-! # Elliptic endoscopic data with a common matrix torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference.MatrixTorus
open SimultaneousTransfer Langlands.Weil.Archimedean Parameter Data
local notation "Γ" => GaloisSide ℝ
local notation "ω" => RealWeil.j
local notation "ι" => RealWeil.ofComplex
variable {A B M N : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup M] [CommGroup N] {D : Coordinates conjugation A B} {P : Presentation D M}
  {X : P.Difference} {L : TwistedMatrixLGroup RealWeil}
  {α : RealWeil → ComplexGL L.n} {E : EndoscopicDatum L α} (T : X.MatrixTorus L)
  (F : P.LiftMap N)

/-- Conditions on the common dual torus, independent of the endoscopic datum. -/
structure EllipticChart : Prop where
  regular : T.Regular
  algebraic : T.AlgebraicRealization
  finite : ∃ n : ℕ, 0 < n ∧ L.twist ^ n = 1
  center : ∀ x, T.u x ∈ Data.center L.toMatrixLGroup ↔ dualMap F.a x = 1
  elliptic : ∀ m, T.θ m = m → P.source.τ m = m → F.a m = 1

variable {T F} [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
  (U : NormalizingSection E P.source) (hu : U.torus = T.u) (ht : U.θ = T.θ)

omit [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)] in
include hu ht in
theorem section_twist (x : ComplexDual M) : E.s * T.u x = T.u (dualMap T.θ x) * E.s := by
  rw [← hu, ← ht, U.twist]

/-- Restrict the two types of Weil elements to the smaller torus. -/
def sectionGenerators (U : NormalizingSection E P.source) (hu : U.torus = T.u)
    (ht : U.θ = T.θ) : T.Generators E where
  mem := T.fixed_mem (section_twist U hu ht)
  a := U.c.comp RealWeil.ofComplex.toMonoidHom
  continuous := U.continuous_c.comp RealWeil.ofComplex.continuous
  even z := U.mem (ι z)
  commute z x := by
    change U.c (ι z) * T.u _ = T.u _ * U.c (ι z)
    rw [← hu, U.action, Characters.dualAction_complex]
    rfl
  j := U.c ω
  odd := U.mem _
  action x := by
    simp only [fixed, MonoidHom.comp_apply, ← hu, U.action, Characters.dualAction_j,
      X.fixed_equivariant]
  swap z := by
    change U.c ω * U.c (ι z) = U.c (ι (star z)) * U.c ω
    rw [← map_mul, ← map_mul, RealWeil.j_mul_ofComplex]

namespace EllipticChart
variable (H : T.EllipticChart F) (Q : ReferenceSection L P.source T.u T.θ)

include H Q in
theorem normalizing (S : T.Generators E) :
    ∃ V : NormalizingSection E P.source, V.torus = T.u ∧ V.θ = T.θ ∧ V.TorusChart := by
  obtain ⟨n, hn, ho⟩ := H.finite
  exact S.normalizing H.regular Q (H.algebraic.maximal H.regular hn ho (S.twist H.regular))

include H hu ht in
theorem kills : X.KillsIntersection E T.u := by
  obtain ⟨n, hn, ho⟩ := H.finite
  exact T.killsIntersection (H.algebraic.maximal H.regular hn ho (section_twist U hu ht))

omit [Module.Finite ℤ (Additive M)] in
include H hu ht in
theorem isElliptic (hU : U.TorusChart) : E.IsElliptic := by
  obtain ⟨n, hn, ho⟩ := H.finite
  apply U.elliptic hU F.a (fun x hx => hu.symm ▸ (H.center x).mpr hx) _ _ n hn
  · rw [ht]; exact T.period ho
  · rw [ht]; exact H.elliptic
  intro m
  rw [ht]
  have h : (X.q (P.source.τ m)).val = P.source.τ (X.q m).val := congrArg Subtype.val (X.equivariant m)
  rw [T.difference, T.difference, map_div, div_eq_mul_inv, div_eq_mul_inv] at h
  exact inv_injective (mul_left_cancel h)

include H Q in
theorem generators_elliptic (S : T.Generators E) : E.IsElliptic := by
  obtain ⟨V, hv, ht', hV⟩ := H.normalizing Q S
  exact H.isElliptic V hv ht' hV

end EllipticChart
end Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference.MatrixTorus
