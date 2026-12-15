import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Topology.Instances.Matrix

/-! # Local parameters for the general linear group -/

noncomputable section
namespace Langlands.Endoscopy.Parameter

universe u

abbrev SL₂ := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev ComplexGL (N : ℕ) := Matrix.GeneralLinearGroup (Fin N) ℂ

inductive LocalKind
  | archimedean
  | nonarchimedean

open LocalKind

/-- At a finite place the second coordinate is the Deligne factor. -/
abbrev LSource (k : LocalKind) (W : Type u) : Type u :=
  match k with
  | archimedean => W
  | nonarchimedean => W × SL₂

instance (k : LocalKind) (W : Type u) [Group W] : Group (LSource k W) := by
  cases k <;> unfold LSource <;> exact inferInstance

/-- The final coordinate is always the Arthur factor. -/
abbrev ASource (k : LocalKind) (W : Type u) := LSource k W × SL₂

variable (k : LocalKind) (W : Type u) [Group W]

def weilIn : W →* LSource k W := by
  cases k
  · exact MonoidHom.id W
  · exact MonoidHom.inl W SL₂

def weilProj : LSource k W →* W := by
  cases k
  · exact MonoidHom.id W
  · exact MonoidHom.fst W SL₂

/-- Trivial at infinity, so a uniform polynomial test there has a dummy argument. -/
def deligneIn : SL₂ →* LSource k W := by
  cases k
  · exact 1
  · exact MonoidHom.inr W SL₂

variable {k W} {N : ℕ}

abbrev LHom (k : LocalKind) (W : Type u) [Group W] (N : ℕ) := LSource k W →* ComplexGL N
abbrev AHom (k : LocalKind) (W : Type u) [Group W] (N : ℕ) := ASource k W →* ComplexGL N

def entries (s : SL₂) (x : Fin 2 × Fin 2) : ℂ := s.val x.1 x.2

def jointEntries (d a : SL₂) (x : Bool × Fin 2 × Fin 2) : ℂ :=
  if x.1 then entries a x.2 else entries d x.2

/-- Regular matrix entries on the Deligne group (constant at infinity). -/
def AlgebraicL (φ : LHom k W N) : Prop :=
  ∀ i j : Fin N, ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ, ∀ d : SL₂,
    (φ (deligneIn k W d)).val i j = MvPolynomial.eval (entries d) p

/-- Joint regularity on the special linear factors. -/
def AlgebraicA (ψ : AHom k W N) : Prop :=
  ∀ i j : Fin N, ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ, ∀ d a : SL₂,
    (ψ (deligneIn k W d, a)).val i j = MvPolynomial.eval (jointEntries d a) p

def lWeil (φ : LHom k W N) (w : W) := φ (weilIn k W w)
def aWeil (ψ : AHom k W N) (w : W) := ψ (weilIn k W w, 1)

def SemisimpleOnWeil (r : W → ComplexGL N) : Prop :=
  ∀ w, Module.End.IsSemisimple (Matrix.toLin' (r w).val)

def BoundedOnWeil (r : W → ComplexGL N) : Prop := IsCompact (closure (Set.range r))

/-- The setoid for simultaneous change of basis on the given family of maps. -/
def conjugacy {X G : Type*} (f : X → G → ComplexGL N) : Setoid X where
  r x y := ∃ g : ComplexGL N, ∀ t, g * f x t = f y t * g
  iseqv := by
    constructor
    · exact fun x => ⟨1, fun t => by simp⟩
    · rintro x y ⟨g, h⟩
      exact ⟨g⁻¹, fun t => by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]⟩
    · rintro x y z ⟨g, h⟩ ⟨g', h'⟩
      exact ⟨g' * g, fun t => by rw [mul_assoc, h, ← mul_assoc, h', mul_assoc]⟩

variable [TopologicalSpace W]

def IsL (φ : LHom k W N) : Prop :=
  SemisimpleOnWeil (lWeil φ) ∧ Continuous (lWeil φ) ∧ AlgebraicL φ

def IsRepresentation (ψ : AHom k W N) : Prop :=
  SemisimpleOnWeil (aWeil ψ) ∧ Continuous (aWeil ψ) ∧ AlgebraicA ψ

def IsA (ψ : AHom k W N) : Prop := IsRepresentation ψ ∧ BoundedOnWeil (aWeil ψ)

abbrev LRep (k : LocalKind) (W : Type u) [Group W] [TopologicalSpace W] (N : ℕ) :=
  {φ : LHom k W N // IsL φ}

abbrev ARep (k : LocalKind) (W : Type u) [Group W] [TopologicalSpace W] (N : ℕ) :=
  {ψ : AHom k W N // IsA ψ}

abbrev lSetoid (k : LocalKind) (W : Type u) [Group W] [TopologicalSpace W] (N : ℕ) :=
  conjugacy (fun φ : LRep k W N => fun t => φ.val t)

abbrev aSetoid (k : LocalKind) (W : Type u) [Group W] [TopologicalSpace W] (N : ℕ) :=
  conjugacy (fun ψ : ARep k W N => fun t => ψ.val t)

abbrev LClass (k : LocalKind) (W : Type u) [Group W] [TopologicalSpace W] (N : ℕ) :=
  Quotient (lSetoid k W N)

abbrev AClass (k : LocalKind) (W : Type u) [Group W] [TopologicalSpace W] (N : ℕ) :=
  Quotient (aSetoid k W N)

def lClassOf (φ : LRep k W N) : LClass k W N := Quotient.mk _ φ
def aClassOf (ψ : ARep k W N) : AClass k W N := Quotient.mk _ ψ

def TemperedL (φ : LRep k W N) : Prop := BoundedOnWeil (lWeil φ.val)
def TemperedA (ψ : ARep k W N) : Prop := ∀ a : SL₂, ψ.val (1, a) = 1

def TemperedLClass (c : LClass k W N) : Prop := ∃ φ, lClassOf φ = c ∧ TemperedL φ
def TemperedAClass (c : AClass k W N) : Prop := ∃ ψ, aClassOf ψ = c ∧ TemperedA ψ

/-- Nonarchimedean Aubert interchange. -/
def swapHom (ψ : AHom nonarchimedean W N) : AHom nonarchimedean W N :=
  ψ.comp { toFun := fun x => ((x.1.1, x.2), x.1.2)
           map_one' := rfl
           map_mul' := fun _ _ => rfl }

def swapRep (ψ : ARep nonarchimedean W N) : ARep nonarchimedean W N := by
  refine ⟨swapHom ψ.val, ⟨ψ.property.1.1, ψ.property.1.2.1, ?_⟩, ψ.property.2⟩
  intro i j
  obtain ⟨p, hp⟩ := ψ.property.1.2.2 i j
  refine ⟨MvPolynomial.rename (fun x => (!x.1, x.2)) p, fun d a => ?_⟩
  rw [MvPolynomial.eval_rename]
  have he : jointEntries d a ∘ (fun x => (!x.1, x.2)) = jointEntries a d := by
    funext ⟨b, x⟩
    cases b <;> rfl
  rw [he]
  exact hp a d

def swapClass : AClass nonarchimedean W N → AClass nonarchimedean W N :=
  Quotient.map swapRep (by
    rintro ψ ψ' ⟨g, h⟩
    exact ⟨g, fun x => h ((x.1.1, x.2), x.1.2)⟩)

/-- A specified positive continuous norm on the Weil group. -/
structure WeilNorm (W : Type u) [Group W] [TopologicalSpace W] [IsTopologicalGroup W] where
  norm : W →ₜ* ℝ
  positive : ∀ w, 0 < norm w

variable [IsTopologicalGroup W]

/-- The positive square root character. -/
def WeilNorm.half (ν : WeilNorm W) : W →ₜ* ℝ where
  toFun w := Real.sqrt (ν.norm w)
  map_one' := by simp
  map_mul' x y := by rw [map_mul, Real.sqrt_mul (ν.positive x).le]
  continuous_toFun := ν.norm.continuous.sqrt

def WeilNorm.diagonal (ν : WeilNorm W) : W →* SL₂ where
  toFun w := Matrix.SpecialLinearGroup.diag2 (ν.half w : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive w)).ne')
  map_one' := by
    apply Subtype.ext
    simp [Matrix.SpecialLinearGroup.diag2n_coe]
  map_mul' x y := by
    apply Subtype.ext
    simp [Matrix.SpecialLinearGroup.diag2n_coe, mul_comm]

/-- The formula of §1.5, with the Deligne coordinate retained in `x`. -/
def associatedHom (ν : WeilNorm W) (ψ : AHom k W N) : LHom k W N :=
  ψ.comp ((MonoidHom.id (LSource k W)).prod (ν.diagonal.comp (weilProj k W)))

/-- Restrict at Arthur coordinate one. -/
def restrictHom (ψ : AHom k W N) : LHom k W N :=
  ψ.comp (MonoidHom.inl (LSource k W) SL₂)

/-- Inflate by ignoring the Arthur coordinate. -/
def inflateHom (φ : LHom k W N) : AHom k W N :=
  φ.comp (MonoidHom.fst (LSource k W) SL₂)

/-- Specification of the associated map with certified L-parameter values. -/
def RealizesAssociated (ν : WeilNorm W) (f : AClass k W N → LClass k W N) : Prop :=
  ∀ ψ : ARep k W N, ∃ h : IsL (associatedHom ν ψ.val),
    f (aClassOf ψ) = lClassOf ⟨associatedHom ν ψ.val, h⟩

/-- Descent once the formula is known to have L-parameter values. -/
def associatedClass (ν : WeilNorm W)
    (h : ∀ ψ : ARep k W N, IsL (associatedHom ν ψ.val)) : AClass k W N → LClass k W N :=
  Quotient.map (fun ψ => ⟨associatedHom ν ψ.val, h ψ⟩) (by
    rintro ψ ψ' ⟨g, hg⟩
    exact ⟨g, fun x => hg (x, ν.diagonal (weilProj k W x))⟩)

end Langlands.Endoscopy.Parameter
