import Langlands.Stabilization.Elliptic.GaloisDatum
import Langlands.Stabilization.Coefficient.Global
import Langlands.Stabilization.Elliptic.UntwistedOutFiniteProof

/-! # Centre models and the Kottwitz coefficient of an extension datum

For an extension datum `D` over the absolute Galois group, the centre models of `Z(Ĝ)` and
`Z(Ĥ)` are taken over `Γ` itself, with the identity projection. They are compared with the
global data of the auxiliary endoscopic datum `D.auxiliary`, whose base is the extension
`𝓗` with its projection to `Γ`, and the Kottwitz coefficients agree.
-/

noncomputable section

namespace Langlands.Stabilization.Elliptic.ExtensionDatum

open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Stabilization.Coefficient

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Finiteness of `Out` and the bound `|Out| ≤ n ^ n`, with the untwisted finiteness
statement discharged by its proof. -/
theorem out_finite' {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
    (D : ExtensionDatum L) (hA : L.Algebraic)
    (hU : ∀ N : Subgroup L.dual, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) :
    Finite D.Out ∧ Nat.card D.Out ≤ L.n ^ L.n :=
  out_finite UntwistedOutFiniteProof.untwistedOutFinite D hA hU

variable {F : Type} [Field F] [NumberField F] {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  (D : ExtensionDatum L)

/-- Centre models of `Z(Ĝ)` in `ᴸG` and of `Z(Ĥ)` in `𝓗`, over the Galois group itself. -/
structure Coordinates (D : ExtensionDatum L) where
  G : CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) L.group (center L)
  H : CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) D.group D.centre

/-- The coefficient `τ(G) τ(H)⁻¹ |Out|⁻¹` of Kottwitz's relative Tamagawa formula. -/
def value (C : D.Coordinates) : ℚ :=
  C.G.tau * C.H.tau⁻¹ * (Nat.card D.Out : ℚ)⁻¹

variable {B : Subgroup (ComplexGL L.n × Gal(AlgebraicClosure F/F))} {Z : Subgroup (ComplexGL L.n)}

/-- A centre model over `Γ` pulled back along the projection of `𝓗`. -/
def liftCentre (C : CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) B Z) :
    CentreModel D.projection.toMonoidHom (B.comap (overWeilMap L.n D.projection.toMonoidHom)) Z where
  M := C.M
  ρ := C.ρ
  smooth := C.smooth
  eval := C.eval
  inducing := C.inducing
  action b hb z := C.action (b.1, D.projection b.2) hb z

/-- A centre model over `𝓗` for the projection of `𝓗` descends to `Γ`: every element of
`B` has a preimage because the projection is surjective. -/
def descendCentre {p : D.group →* Gal(AlgebraicClosure F/F)}
    (hp : p = D.projection.toMonoidHom)
    (C : CentreModel p (B.comap (overWeilMap L.n D.projection.toMonoidHom)) Z) :
    CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) B Z where
  M := C.M
  ρ := C.ρ
  smooth := C.smooth
  eval := C.eval
  inducing := C.inducing
  action b hb z := by
    obtain ⟨e, he⟩ := D.projection_surjective b.2
    have hbe : (b.1, e) ∈ B.comap (overWeilMap L.n D.projection.toMonoidHom) := by
      change (b.1, D.projection e) ∈ B
      rw [he]
      exact hb
    have h := C.action (b.1, e) hbe z
    have hpe : p e = b.2 := hp ▸ he
    simp only [hpe] at h
    exact h

/-- The global data of the auxiliary datum built from centre models over `Γ`. -/
def dictionary (he : D.IsElliptic) (C : D.Coordinates) : GlobalData F D.auxiliary where
  elliptic := D.isElliptic_iff.mp he
  cocycle := D.isCocycle.weilPullback D.projection
  projection := D.projection.toMonoidHom
  continuous := D.projection.continuous
  dense := D.projection_surjective.denseRange
  G := D.liftCentre C.G
  H := D.liftCentre C.H
  pull := LinearEquiv.refl ℤ _
  twist z := ⟨z, by change z.val = 1 * z.val * 1⁻¹; simp, fun _ => rfl⟩
  θ := LinearEquiv.refl ℤ _
  descends _ := rfl
  semisimple := by simp

theorem dictionary_projection (he : D.IsElliptic) (C : D.Coordinates) :
    (D.dictionary he C).projection = D.projection.toMonoidHom := rfl

/-- The dictionary keeps both Tamagawa factors, and its Kottwitz coefficient is `value`. -/
theorem comparison (he : D.IsElliptic) (C : D.Coordinates) :
    (D.dictionary he C).G.tau = C.G.tau ∧ (D.dictionary he C).H.tau = C.H.tau ∧
      kottwitzCoefficient (D.dictionary he C) = D.value C := by
  refine ⟨rfl, rfl, ?_⟩
  unfold kottwitzCoefficient value
  rw [Nat.card_congr D.outEquiv.toEquiv]
  rfl

/-- Global data on the auxiliary datum with the projection of `𝓗` descend to `Γ`. -/
def coordinatesOf (A : GlobalData F D.auxiliary) (hp : A.projection = D.projection.toMonoidHom) :
    D.Coordinates where
  G := D.descendCentre (B := L.group) hp A.G
  H := D.descendCentre (B := D.group) hp A.H

theorem comparison_of_projection (A : GlobalData F D.auxiliary)
    (hp : A.projection = D.projection.toMonoidHom) :
    A.G.tau = (D.coordinatesOf A hp).G.tau ∧ A.H.tau = (D.coordinatesOf A hp).H.tau ∧
      kottwitzCoefficient A = D.value (D.coordinatesOf A hp) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold kottwitzCoefficient value
  rw [Nat.card_congr D.outEquiv.toEquiv]
  rfl

section Split

variable {a : Gal(AlgebraicClosure F/F) → ComplexGL L.n}
  (hW : HasSmallOpenSubgroups Gal(AlgebraicClosure F/F)) (E : EndoscopicDatum L.untwisted a)

/-- A centre model for a projection equal to the identity, over the identity. -/
def idCentre {p : Gal(AlgebraicClosure F/F) →* Gal(AlgebraicClosure F/F)}
    (hp : p = MonoidHom.id _) (C : CentreModel p B Z) :
    CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) B Z where
  M := C.M
  ρ := C.ρ
  smooth := C.smooth
  eval := C.eval
  inducing := C.inducing
  action b hb z := by
    obtain ⟨y, hy, he⟩ := C.action b hb z
    refine ⟨y, hy, fun m => ?_⟩
    have hb' : MonoidHom.id _ b.2 = p b.2 := by rw [hp]
    rw [hb']
    exact he m

/-- Global data over `Γ` with the identity projection for a split datum give coordinates of
the corresponding extension datum. -/
def splitCoordinates (A : GlobalData F E) (hp : A.projection = MonoidHom.id _) :
    (ofSplit hW E).Coordinates where
  G := idCentre (L := L) hp A.G
  H := idCentre (L := L) hp A.H

theorem comparison_split (A : GlobalData F E) (hp : A.projection = MonoidHom.id _) :
    A.G.tau = (splitCoordinates hW E A hp).G.tau ∧
      A.H.tau = (splitCoordinates hW E A hp).H.tau ∧
      kottwitzCoefficient A = (ofSplit hW E).value (splitCoordinates hW E A hp) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold kottwitzCoefficient value
  rw [Nat.card_congr (splitOut hW E).toEquiv]
  rfl

end Split

end Langlands.Stabilization.Elliptic.ExtensionDatum
