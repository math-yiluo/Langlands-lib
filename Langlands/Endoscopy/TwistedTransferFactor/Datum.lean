import Langlands.Endoscopy.Data.Basic

/-! # Kottwitz–Shelstad data in image coordinates -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor
open Parameter Generic Data
open scoped Pointwise

universe u
variable {W : Type u} [Group W] [TopologicalSpace W]

/-- The matrix coordinate of the action of `ᴸθ`. The Weil coordinate stays fixed. -/
def dualTwist (L : TwistedMatrixLGroup W) (g : ComplexGL L.n) : ComplexGL L.n :=
  L.twist * g * L.twist⁻¹

/-- KS (2.1.4a) with `C = ξ(ℋ)` and `b = a'`. -/
def Intertwines (L : TwistedMatrixLGroup W) (C : Subgroup (ComplexGL L.n × W))
    (s : ComplexGL L.n) (b : W → ComplexGL L.n) : Prop :=
  ∀ x ∈ C, s * dualTwist L x.1 * s⁻¹ = b x.2 * x.1

/-- Local dual-side conditions in KS (2.1.2)–(2.1.4) after identifying the extension
with its image. The matrix model tests semisimplicity on `s θ̂`. -/
def IsDatumImage (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n)
    (C : Subgroup (ComplexGL L.n × W)) (s : ComplexGL L.n) : Prop :=
  C ≤ L.group ∧
  (∃ c : W →* ComplexGL L.n × W, Continuous c ∧ ∀ w, c w ∈ C ∧ (c w).2 = w) ∧
  s ∈ L.dual ∧ Module.End.IsSemisimple (Matrix.toLin' (s * L.twist).val) ∧
  (∃ b, IsCocycle L.toMatrixLGroup b ∧ Cohomologous L.toMatrixLGroup a b ∧
    Intertwines L C s b) ∧
  {g | (g, (1 : W)) ∈ C} =
    connectedComponentIn {g | g ∈ L.dual ∧ s * dualTwist L g * s⁻¹ = g} 1

/-- KS (2.1.5)–(2.1.6) on images, with the elements in `Ĝ` before adjoining `θ̂`. -/
def IsImageIsomorphism (L : TwistedMatrixLGroup W) (C C' : Subgroup (ComplexGL L.n × W))
    (s s' x : ComplexGL L.n) : Prop :=
  x ∈ L.dual ∧ ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • C = C' ∧
    ∃ z ∈ center L.toMatrixLGroup, x * s * dualTwist L x⁻¹ = z * s'

/-- Encoding in the matrix model, including uniqueness, adjustment to the fixed cocycle,
and compatibility with isomorphisms of data. -/
def DatumCorrespondenceStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (a : W → ComplexGL L.n), IsCocycle L.toMatrixLGroup a →
    (∀ C s, IsDatumImage L a C s ↔
      ∃! D : EndoscopicDatum L a, D.group = C ∧ D.s = s * L.twist) ∧
    (∀ D : EndoscopicDatum L a,
      ∃ z ∈ center L.toMatrixLGroup,
        Intertwines L D.group (z⁻¹ * (D.s * L.twist⁻¹)) a) ∧
    ∀ (D D' : EndoscopicDatum L a) x,
      IsImageIsomorphism L D.group D'.group (D.s * L.twist⁻¹) (D'.s * L.twist⁻¹) x ↔
        D.IsEquivalence D' x

end Langlands.Endoscopy.TwistedTransferFactor
