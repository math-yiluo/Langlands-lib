import Langlands.Stabilization.TwistedElliptic.MatrixSection

/-! # Lifting a descent parameter to a global endoscopic datum (MW VII.6.4) -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter TwistedElliptic

universe u v i

/-- Matrix coordinates for a lift of the two entries of a descent parameter.
The normalizer section `r` includes the Weil action in its matrix coordinate. -/
structure DescentLift {W : Type u} [Group W] [TopologicalSpace W]
    (L : TwistedMatrixLGroup W) where
  T : Subgroup (ComplexGL L.n)
  le : T ≤ L.dual
  abelian : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x
  stable : ∀ x ∈ T, L.twist * x * L.twist⁻¹ ∈ T
  r : W →ₜ* ComplexGL L.n
  lifts : ∀ w, (r w, w) ∈ L.group
  normalizes : ∀ w, ∀ x ∈ T, r w * x * (r w)⁻¹ ∈ T
  fixed : ∀ w, L.twist * r w = r w * L.twist
  s : ComplexGL L.n
  s_mem : s ∈ T
  t : W → ComplexGL L.n
  continuous : Continuous t
  t_mem : ∀ w, t w ∈ T
  crossed : ∀ w v, t (w * v) = t w * (r w * t v * (r w)⁻¹)

namespace DescentLift

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  (D : DescentLift L)

/-- The lift over `w` of MW VII.6.4, p. 841, in matrix coordinates. -/
def sectionMatrix (w : W) : ComplexGL L.n := (D.t w)⁻¹ * D.r w

/-- Solve VII.6.4 (2) for the representative of the central class. -/
def defect (w : W) : ComplexGL L.n :=
  D.t w * (L.twist * D.t w * L.twist⁻¹)⁻¹ * D.s * (D.r w * D.s * (D.r w)⁻¹)⁻¹

end DescentLift

/-- The central defect is a cocycle. When its local classes match, the section
realizes the prescribed global twisting class and gives the entire extension. -/
def DescentSectionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    (D : DescentLift L), (∀ w, D.defect w ∈ center L.toMatrixLGroup) →
    IsCocycle L.toMatrixLGroup D.defect ∧
    (∀ w, D.s * L.twist * D.sectionMatrix w =
      D.defect w * D.sectionMatrix w * (D.s * L.twist)) ∧
    (IsClosed (L.dual : Set (ComplexGL L.n)) →
      Module.End.IsSemisimple (Matrix.toLin' (D.s * L.twist).val) →
      ∀ {ι : Type i} {Wv : ι → Type v} [∀ j, Group (Wv j)] [∀ j, TopologicalSpace (Wv j)]
        (f : ∀ j, Wv j →ₜ* W) (a : W → ComplexGL L.n), IsCocycle L.toMatrixLGroup a →
        (∀ j, Cohomologous (L.toMatrixLGroup.weilPullback (f j).toMonoidHom)
          (a ∘ f j) (D.defect ∘ f j)) →
        ∃ G : GlobalEndoscopicDatum L a f, G.cocycle = D.defect ∧ G.datum.s = D.s * L.twist ∧
          ∃ c : W →ₜ* ComplexGL L.n, (∀ w, c w = D.sectionMatrix w) ∧
            ∀ x w, (x, w) ∈ G.datum.group ↔ x * (c w)⁻¹ ∈ G.datum.dual)

end Langlands.Stabilization.Descent
