import Langlands.Stabilization.Local.PairFiniteness

/-! # From the subgroup over the Weil group to the parameter of X.7.5 -/

namespace Langlands.Stabilization.Local.MatrixParameter

open Endoscopy Endoscopy.Nonstandard Endoscopy.Data Endoscopy.Parameter
open DualTwist TwistedTerms WeilLocalization PairFiniteness

universe u v i x y

variable {W Γ : Type*} [Group W] [TopologicalSpace W] [Group Γ]
  {D : BasedDatum} {θ : basedAutomorphisms D.datum D.base}
  {σ : Γ →* D.datum.Aut} {q : W →* Γ} {L : TwistedMatrixLGroup W}
  {b : W → ComplexGL L.n}

/-- Conditions on the reference torus and lifts, independent of the datum.
The lifts multiply modulo the connected fixed torus. -/
structure Compatible (R : Frame D θ σ q L) : Prop where
  centre : ∀ z ∈ center L.toMatrixLGroup, ∃ t ∈ dualCentre D, R.e t = z
  commute : ∀ w, R.lift w * L.twist = L.twist * R.lift w
  defect : ∀ w v, ∃ t ∈ neutral D θ, R.lift w * R.lift v = R.e t * R.lift (w * v)

/-- A common conjugation puts the endoscopic element on the torus and
identifies the intersection over each `w` with one coset of its fixed
neutral subtorus. Only continuity is required of the coset function. -/
structure Coordinates (R : Frame D θ σ q L) (N : EndoscopicDatum L b)
    (k : ComplexGL L.n) where
  dual : k ∈ L.dual
  s : DualTorus D
  element : k * N.s * k⁻¹ = R.e s * L.twist
  f : W → First D θ
  continuous : Continuous f
  fibre : ∀ w t, (k⁻¹ * ((R.e t)⁻¹ * R.lift w) * k, w) ∈ N.group ↔ project D θ t = f w

/-- The two coordinates are a cocycle, its splitting restriction is central
modulo the neutral torus, and `1 - θ` on this restriction recovers the
prescribed twisting cocycle in matrix coordinates. -/
def Statement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {Γ : Type v} [Group Γ]
    {D : BasedDatum.{i,x,y}} {θ : basedAutomorphisms D.datum D.base}
    {σ : Γ →* D.datum.Aut} (hσ : ∀ g, Commute (σ g) θ.val)
    {q : W →* Γ} {L : TwistedMatrixLGroup W} {b : W → ComplexGL L.n}
    (R : Frame D θ σ q L), IsOfFinOrder θ.val → Compatible R →
    ∀ (N : EndoscopicDatum L b) (k : ComplexGL L.n) (C : Coordinates R N k),
      ∃ z : Cocycle (terms D θ σ hσ) q, z.f = C.f ∧
        z.b = QuotientGroup.mk' (dualCentre D) C.s ∧ Aligned R N k z ∧
        ∀ w : q.ker, z.restrict w ∈ U D θ ∧ R.e (reduced D θ (z.restrict w)) = b w.val

end Langlands.Stabilization.Local.MatrixParameter
