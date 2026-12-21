import Langlands.Endoscopy.Data.Basic
import Langlands.Weil.Local.Assembly

/-! # Inflation from the residue Galois group in the unramified convention -/

noncomputable section

namespace Langlands.Stabilization.Conventions

open Endoscopy Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data
open Weil.Local.SepClosed

universe u

variable {W Γ : Type u} [Group W] [Group Γ] [TopologicalSpace W] [TopologicalSpace Γ]
  (π : W →ₜ* Γ) (L : MatrixLGroup Γ)

/-- Pull back the matrix L-group along the residue morphism. -/
def residuePullback : MatrixLGroup W where
  n := L.n
  group := L.group.comap ((MonoidHom.id (ComplexGL L.n)).prodMap π.toMonoidHom)
  connected := by
    change IsConnected {x : ComplexGL L.n | (x, π 1) ∈ L.group}
    rw [map_one]
    exact L.connected

/-- The continuous central cocycle represents a class in the image of inflation.
Cohomology is taken on the Weil side after pullback. -/
def inInflationImage (a : W → ComplexGL L.n) : Prop :=
  IsCocycle (residuePullback π L) a ∧
  ∃ b : Γ → ComplexGL L.n, IsCocycle L b ∧
    Cohomologous (residuePullback π L) (b ∘ π) a

/-- Restriction of the residue action to the Weil group, with its Weil topology. -/
def weilResidue (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : localWeilGroup F (AlgebraicClosure F) →ₜ*
      Field.absoluteGaloisGroup (localResidueField F) :=
  (localResidueMap F (AlgebraicClosure F)).comp (localProjection F (AlgebraicClosure F))

/-- MW I.6.1 (3), in a matrix presentation of the unramified L-action. -/
def classUnramified {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (L : MatrixLGroup (Field.absoluteGaloisGroup (localResidueField F)))
    (a : localWeilGroup F (AlgebraicClosure F) → ComplexGL L.n) : Prop :=
  inInflationImage (weilResidue F) L a

/-- Inflation respects cocycles and their classes. Its image is invariant under
change of representative and restricts trivially to inertia. -/
def ResidueInflationStatement : Prop :=
  (∀ (W Γ : Type u) [Group W] [Group Γ] [TopologicalSpace W] [TopologicalSpace Γ]
    (π : W →ₜ* Γ) (L : MatrixLGroup Γ),
    (∀ b : Γ → ComplexGL L.n, IsCocycle L b →
      IsCocycle (residuePullback π L) (b ∘ π) ∧ inInflationImage π L (b ∘ π)) ∧
    (∀ b c : Γ → ComplexGL L.n, Cohomologous L b c →
      Cohomologous (residuePullback π L) (b ∘ π) (c ∘ π)) ∧
    (∀ a a' : W → ComplexGL L.n, IsCocycle (residuePullback π L) a →
      IsCocycle (residuePullback π L) a' → Cohomologous (residuePullback π L) a a' →
      (inInflationImage π L a ↔ inInflationImage π L a'))) ∧
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (L : MatrixLGroup (Field.absoluteGaloisGroup (localResidueField F))),
    classUnramified (F := F) L 1 ∧
    ∀ a : localWeilGroup F (AlgebraicClosure F) → ComplexGL L.n, classUnramified L a →
      ∀ w ∈ localInertia F (AlgebraicClosure F), a w = 1

end Langlands.Stabilization.Conventions
