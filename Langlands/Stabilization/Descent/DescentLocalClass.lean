import Langlands.Stabilization.Descent.DescentEdges
import Langlands.Endoscopy.MW.CentralClass

/-! # The central cohomology target of the second parameter map -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy Endoscopy.Data Endoscopy.MW Endoscopy.Nonstandard Endoscopy.Generic Endoscopy.Parameter

namespace DescentChart

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  (R : DescentChart L) {ι : Type} {V : ι → Type} [∀ i, Group (V i)]
  [∀ i, TopologicalSpace (V i)] (f : ∀ i, V i →ₜ* W)

/-- An ambient group of classes. Continuous central cocycles give a subgroup. -/
abbrev AmbientClasses := (W → R.T) ⧸ R.localKernel f

/-- Being a central coboundary at every place, in character coordinates. -/
def LocallyTrivial (D : BasedDatum.{0,0,0}) (s : W →* MulAut (dualCentre D))
    (z : centralCocycles D s) : Prop :=
  ∀ i, ∃ y : dualCentre D, ∀ v, z.val (f i v) = y * s (f i v) y⁻¹

/-- Identification of a subgroup of ambient classes with central cohomology
modulo its locally trivial classes, compatible with representatives. -/
def CentralImage (D : BasedDatum.{0,0,0}) (s : W →* MulAut (dualCentre D))
    (C : CentreCoordinates D s L.toMatrixLGroup) (H : Subgroup (R.AmbientClasses f)) : Prop :=
  ∃ loc : CentralH1 D s →* R.AmbientClasses f, loc.range = H ∧
    (∀ (z : centralCocycles D s) (a : W → R.T),
      (∀ w, (C.equiv (z.val w)).val = R.j (a w)) → loc (centralClass D s z) = R.localClass f a) ∧
    (∀ z : centralCocycles D s, centralClass D s z ∈ loc.ker ↔ LocallyTrivial f D s z) ∧
    ∃ e : (CentralH1 D s ⧸ loc.ker) ≃* H, ∀ x : CentralH1 D s, (e x).val = loc x

end DescentChart

/-- The image of central cohomology modulo the locally trivial classes, and
factorization through this image of the second map in MW VII.6.4. -/
def DescentLocalClassStatement : Prop :=
  CentralClassStatement → DescentEdgesStatement →
  ∀ {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    (R : DescentChart L) [IsTopologicalGroup R.A]
    {ι : Type} {V : ι → Type} [∀ i, Group (V i)] [∀ i, TopologicalSpace (V i)]
    (f : ∀ i, V i →ₜ* W) (D : BasedDatum.{0,0,0}) (s : W →* MulAut (dualCentre D))
    (C : CentreCoordinates D s L.toMatrixLGroup),
    center L.toMatrixLGroup ≤ R.j.range →
    (∃ g : R.A → ComplexGL L.n, Continuous g ∧ ∀ x, g (R.q x) = R.j (x * (R.θ x)⁻¹)) →
    ∃ H : Subgroup (R.AmbientClasses f), R.CentralImage f D s C H ∧
      (∀ a : W → R.T, IsCocycle L.toMatrixLGroup (R.j ∘ a) → R.localClass f a ∈ H) ∧
      ∀ p₂ : R.Parameters →* R.AmbientClasses f,
        (∀ x : R.liftedCycles, p₂ (R.parameter x) = R.localClass f (R.connecting x.val)) →
        ∃! p : R.Parameters →* H, H.subtype.comp p = p₂

end Langlands.Stabilization.Descent
