import Langlands.Shimura.PEL.RegularFormClasses
import Langlands.Shimura.PEL.HarrisHodgeInput
import Langlands.Shimura.PEL.RegularHodge
import Langlands.Shimura.Unitary.HarrisLevels

/-! # Regular polarized periods and finite frames for the Harris datum -/

noncomputable section

open NumberField _root_.Algebra CategoryTheory
open scoped TensorProduct

namespace Langlands.Shimura.PEL

open Global

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] A)
set_option quotPrecheck false in
local notation "σf" => (σ).baseChange Af
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints

/-- Diagonal inclusion on regular-module basis changes. -/
def regularUnitDiagonal (R : Type) [CommRing R] [Algebra ℚ R] :
    Aˣ →* (R ⊗[ℚ] A)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] R ⊗[ℚ] A).toMonoidHom

/-- The real extension of the specified twist of the reference trace form. -/
def harrisRealTwist (s : Aˣ) : LinearMap.BilinForm ℝ B :=
  regularFormTwist (D.harrisHodgePELFormBaseChange C ℝ) (regularUnitDiagonal ℝ s)

/-- Complex-action conditions on the real regular module for the twist of
the reference trace form by an arbitrary rational unit `s`: the image of `i`
preserves the twisted form, the twisted form is positive against it, and for
every rational algebra element the characteristic polynomial of its left
action on the summand where `ℂ` acts through itself equals the Kottwitz
polynomial. No symmetry of `s` is assumed here; a `HarrisRegularPeriod`
takes `s` from a `LocallyStandardRegularForm`, whose unit is symmetric. -/
structure HarrisRegularHodge (s : Aˣ) where
  hom : ℂ →ₐ[ℝ] B
  bilinear : ∀ x y : B, harrisRealTwist D C s (x * hom Complex.I) (y * hom Complex.I) =
    harrisRealTwist D C s x y
  positive : ∀ x : B, x ≠ 0 → 0 < harrisRealTwist D C s x (x * hom Complex.I)
  determinant : ∀ a : A,
    RegularHodge.charpoly hom ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] a)) =
      D.kottwitzHodgeCharpoly C a

/-- For every symmetric rational unit `s` and complex-action data for the
twist by `s`, there is a real unit `x` with `s = x σ(x)` in the real scalar
extension and `H(i) x = x h₀(i)`, where `h₀` is the reference complex
structure. Right multiplication by `x` is then a real isometry from the
twisted form to the reference form intertwining the complex actions. -/
def HarrisRealHodgeComparisonStatement : Prop :=
  ∀ (s : Aˣ), σ (s : A) = (s : A) → ∀ H : HarrisRegularHodge D C s,
    ∃ x : Bˣ,
      (1 : ℝ) ⊗ₜ[ℚ] (s : A) = (x : B) * ((σ).baseChange ℝ) x ∧
      H.hom Complex.I * (x : B) = (x : B) * (D.realPositiveKottwitzHom C).val.hom Complex.I

/-- A fixed rational period form, its complex structure and an actual
finite-adelic basis change carrying the reference form to that form up to scale. -/
structure HarrisRegularPeriod where
  form : LocallyStandardRegularForm σ
  hodge : HarrisRegularHodge D C form.unit
  frame : Bfˣ
  frame_similitude : ∃ c : Afˣ,
    frame * regularUnitDiagonal Af form.unit * (σf).units frame =
      AlgebraInvolution.scalarUnits c

namespace HarrisRegularPeriod

local notation "X" => HarrisRegularPeriod D C
local notation "Q⁺" => LocallyStandardRegularForm.positiveRationalUnits

private def frameUnderlyingUnit : Gf →* Bfˣ := (σf).underlyingUnit

local notation "ρ" => frameUnderlyingUnit D

/-- On a frame the finite group acts by composing the reference change of
basis. The opposite-group level convention becomes left multiplication
of its underlying right-multiplication unit. -/
def translateFrame (b : Gf) (x : X) : X where
  form := x.form
  hodge := x.hodge
  frame := ρ b * x.frame
  frame_similitude := by
    obtain ⟨c, hc⟩ := x.frame_similitude
    let cb := AlgebraInvolution.Points.multiplier σ Af b
    have hb : ρ b * (σf).units (ρ b) = AlgebraInvolution.scalarUnits cb :=
      ((σf).mem_similitudes_iff_units _).mp b.property
    refine ⟨c * cb, ?_⟩
    calc
      _ = ρ b * (x.frame * regularUnitDiagonal Af x.form.unit *
          (σf).units x.frame) * (σf).units (ρ b) := by
        simp only [(σf).units_mul, mul_assoc]
      _ = AlgebraInvolution.scalarUnits c * (ρ b * (σf).units (ρ b)) := by
        rw [hc, (AlgebraInvolution.scalarUnits_commute c (ρ b)).eq.symm]
        simp only [mul_assoc]
      _ = _ := by rw [hb, map_mul]

private abbrev Data := Aˣ × B × Bfˣ

private def raw (x : X) : Data (A := A) := (x.form.unit, x.hodge.hom Complex.I, x.frame)

private def action (K : Subgroup Gf) : MulAction ((Aˣ × Q⁺) × K) (Data (A := A)) := by
  letI := LocallyStandardRegularForm.congruenceAction σ
  let act (g : (Aˣ × Q⁺) × K) (x : Data (A := A)) : Data (A := A) :=
    (g.1 • x.1,
      (regularUnitDiagonal ℝ g.1.1 : B) * x.2.1 * (↑(regularUnitDiagonal ℝ g.1.1)⁻¹ : B),
      ρ g.2.val * x.2.2 * (regularUnitDiagonal Af g.1.1)⁻¹)
  exact
    { smul := act
      one_smul := fun x => by
        change act 1 x = x
        apply Prod.ext (one_smul _ _)
        exact Prod.ext (by simp [act]) (by simp [act])
      mul_smul := fun g h x => by
        change act (g * h) x = act g (act h x)
        apply Prod.ext (mul_smul g.1 h.1 x.1)
        apply Prod.ext
        · change ((regularUnitDiagonal ℝ (g.1.1 * h.1.1) : B)) * x.2.1 *
            (↑(regularUnitDiagonal ℝ (g.1.1 * h.1.1))⁻¹ : B) = _
          simp only [act, map_mul, mul_inv_rev, Units.val_mul, mul_assoc]
        · change ρ (g.2.val * h.2.val) * x.2.2 * (regularUnitDiagonal Af (g.1.1 * h.1.1))⁻¹ = _
          simp only [act, map_mul, mul_inv_rev, mul_assoc] }

/-- The actual period relation is generated by positive rational
changes of basis and the specified finite level. -/
def classSetoid (K : Subgroup Gf) : Setoid X := by
  letI := action D K
  exact (MulAction.orbitRel ((Aˣ × Q⁺) × K) (Data (A := A))).comap (raw D C)

/-- Period classes at the original finite level. -/
abbrev Classes (K : Subgroup Gf) := Quotient (classSetoid D C K)

def classOf (K : Subgroup Gf) (x : X) : Classes D C K := Quotient.mk _ x

theorem classOf_eq_iff (K : Subgroup Gf) (x y : X) :
    classOf D C K x = classOf D C K y ↔
      ∃ (g : Aˣ) (c : ℚˣ) (b : Gf), 0 < (c : ℚ) ∧ b ∈ K ∧
        g * x.form.unit * (σ).units g = y.form.unit * AlgebraInvolution.scalarUnits c ∧
        y.hodge.hom Complex.I = (regularUnitDiagonal ℝ g : B) * x.hodge.hom Complex.I *
          (↑(regularUnitDiagonal ℝ g)⁻¹ : B) ∧
        y.frame = ρ b * x.frame * (regularUnitDiagonal Af g)⁻¹ := by
  letI := action D K
  change Quotient.mk (classSetoid D C K) x = Quotient.mk (classSetoid D C K) y ↔ _
  rw [eq_comm, Quotient.eq]
  change MulAction.orbitRel ((Aˣ × Q⁺) × K) (Data (A := A)) (raw D C y) (raw D C x) ↔ _
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨⟨g, c⟩, b⟩, h⟩
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun q : Data => q.2.1) h
    have h₃ := congrArg (fun q : Data => q.2.2) h
    change g * x.form.unit * (σ).units g * AlgebraInvolution.scalarUnits ((c : ℚˣ)⁻¹) =
      y.form.unit at h₁
    exact ⟨g, c.val, b.val, c.property, b.property,
      (mul_inv_eq_iff_eq_mul.mp (by simpa only [map_inv] using h₁)), h₂.symm, h₃.symm⟩
  · rintro ⟨g, c, b, hc, hb, h₁, h₂, h₃⟩
    refine ⟨⟨⟨g, ⟨c, hc⟩⟩, ⟨b, hb⟩⟩, Prod.ext ?_ (Prod.ext h₂.symm h₃.symm)⟩
    change g * x.form.unit * (σ).units g * AlgebraInvolution.scalarUnits c⁻¹ = _
    rw [map_inv, h₁, mul_inv_cancel_right] <;> rfl

/-- The transporter map acts on frame units by left multiplication
by the inverse of its ordinary group element. -/
def translate {K L : CompactOpenLevel Gf} (f : K ⟶ L) :
    Classes D C K.subgroup → Classes D C L.subgroup :=
  Quotient.lift (fun x => classOf D C L.subgroup (translateFrame D C f.element⁻¹ x))
    (fun x y h => by
      obtain ⟨g, c, b, hc, hb, h₁, h₂, h₃⟩ :=
        (classOf_eq_iff D C K.subgroup x y).mp (Quotient.sound h)
      refine (classOf_eq_iff D C L.subgroup _ _).mpr
        ⟨g, c, f.element⁻¹ * b * f.element, hc, f.respects b hb, h₁, h₂, ?_⟩
      change ρ f.element⁻¹ * y.frame =
        ρ (f.element⁻¹ * b * f.element) * (ρ f.element⁻¹ * x.frame) *
          (regularUnitDiagonal Af g)⁻¹
      rw [h₃, map_mul ρ, map_mul ρ, map_inv ρ]
      group)

end HarrisRegularPeriod
end Langlands.Shimura.PEL
