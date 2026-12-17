import Langlands.Endoscopy.Weighted.RegularOrbit
import Langlands.Endoscopy.Weighted.TameGrading

/-! # Rational regular parameters in a Levi quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard LocalGalois.Separable

universe u v

/-- A continuous finite quotient of the absolute Galois group killing inertia. -/
structure UnramifiedQuotient (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Γ : Type v) [Group Γ] [Finite Γ] where
  proj : Gal(SeparableClosure F/F) →* Γ
  surj : Function.Surjective proj
  open_ker : IsOpen (proj.ker : Set Gal(SeparableClosure F/F))
  inertia : separableInertia F ≤ proj.ker

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum}

/-- Galois on the values of a toral Lie vector, with its additive structure. -/
def galoisValues (σ : Gal(SeparableClosure F/F)) :
    SeparableClosure F →ₗ[ℤ] SeparableClosure F :=
  σ.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap

/-- A rational Levi parameter with regular generic point in the ambient group.
The action on characters can include an endoscopic Weyl twist. -/
abbrev RegularParameter (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut) (S : Set D.I) :=
  {o : ToralOrbit D S (SeparableClosure F) // o.Regular ∧
    ∀ σ : Gal(SeparableClosure F/F), o.IsFixedBy (ρ (π.proj σ)).weightEquiv (galoisValues σ)}

variable {π : UnramifiedQuotient F Γ} {ρ ρ' : Γ →* D.datum.Aut} {S S' : Set D.I}

/-- Integral in the quotient. There is no condition of regular reduction. -/
def RegularParameter.Integral (b : RegularParameter π ρ S) : Prop :=
  ∃ X, toralOrbit S X = b.val ∧
    ∀ x, 0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (X x)

/-- The integral locus of the rational regular parameters. -/
abbrev IntegralRegularParameter (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut)
    (S : Set D.I) := {b : RegularParameter π ρ S // b.Integral}

/-- It suffices to check a single prescribed representative. -/
theorem RegularParameter.integral_iff (b : RegularParameter π ρ S)
    {X : ToralPoint D (SeparableClosure F)} (hx : toralOrbit S X = b.val) :
    b.Integral ↔ ∀ x, 0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (X x) := by
  refine ⟨?_, fun h => ⟨X, hx, h⟩⟩
  rintro ⟨Y, hy, h⟩
  obtain ⟨w, _, rfl⟩ := toralOrbit_eq_iff.mp (hy.trans hx.symm)
  exact fun x => h (w.symm x)

/-- A tame representative detects integrality in the depth-zero piece of the
chosen grading. This comparison needs no assumption on its reduction. -/
theorem RegularParameter.integral_iff_inPiece (b : RegularParameter π ρ S)
    {k : Type*} [Field k] [Finite k] {A : FieldFrame k F} {E : TameFrame A}
    (P : TameGrading E) (X : ToralPoint D E.tameField)
    (hX : toralOrbit S ((E.tameField.val.toLinearMap.restrictScalars ℤ).comp X) = b.val) :
    b.Integral ↔ (toralOrbit S X).InPiece P.graded 0 := by
  rw [b.integral_iff hX]
  have test (x : D.X) : 0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
      (X x).val ↔ X x ∈ P.graded.piece 0 := by
    rw [← P.val_eq, P.graded.mem_piece]
    cases P.graded.val (X x) <;> simp
  refine ⟨fun h => ⟨X, rfl, fun x => (test x).mp (h x)⟩, ?_⟩
  rintro ⟨Y, hy, h⟩ x
  obtain ⟨w, _, hw⟩ := toralOrbit_eq_iff.mp hy
  apply (test x).mpr
  rw [← hw]
  exact h (w.symm x)

/-- On geometric parameters the endoscopic image forgets part of the Weyl orbit data. -/
def IsParameterProjection (p : RegularParameter π ρ' S' → RegularParameter π ρ S) : Prop :=
  ∀ b X, toralOrbit S' X = b.val → toralOrbit S X = (p b).val

/-- The projection from the endoscopic Levi quotient is well defined over the
base field and detects integrality. The two actions may differ by the Levi Weyl group. -/
def ParameterProjectionStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {D : BasedDatum} (π : UnramifiedQuotient F Γ) (ρ ρ' : Γ →* D.datum.Aut)
    (S S' : Set D.I) : Prop :=
  S' ⊆ S → (∀ γ, (ρ γ).indexEquiv '' S = S) →
    (∀ γ, (ρ' γ).weightEquiv * (ρ γ).weightEquiv⁻¹ ∈ leviWeyl D S) →
    (∃! p : RegularParameter π ρ' S' → RegularParameter π ρ S, IsParameterProjection p) ∧
    ∀ p : RegularParameter π ρ' S' → RegularParameter π ρ S, IsParameterProjection p →
      ∀ b, (p b).Integral ↔ b.Integral

end Langlands.Endoscopy.Weighted
