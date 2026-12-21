import Langlands.Endoscopy.GenericIntertwining.MatrixWeightPairs
import Langlands.Endoscopy.GenericIntertwining.PinnedRootMatrices
import Langlands.Endoscopy.GenericIntertwining.LeviRootMatrices
import Langlands.Endoscopy.GenericIntertwining.PadicClassical
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

/-! # Classical local parameters from ambient adjoint matrices -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ClassicalPinned LiftScalar MatrixWeight PinnedRoot OppositeRoot
open WeilDeligneRepresentation.LinearAlgebra
open scoped Classical

universe u v

namespace ClassicalMatrix

variable {k : Kind} {m n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] {ν : G →* ℂˣ}
  {A : WeilDeligneRepresentation.{0,u,v} ℂ G ν}

/-- The weight cut out by the split centre on the ambient matrix model. -/
abbrev fibre (L : Levi k n) (R : A →ₗ[ℂ] Mat m) (ξ : Fin m → Lattice n) (β : Weight n) :=
  space R (fun i => restrict L (ξ i)) β

/-- An ambient diagram action preserving the split weight spaces. -/
structure Diagram (L : Levi k n) (R : A →ₗ[ℂ] Mat m) (ξ : Fin m → Lattice n) (η : G →ₜ* ℂˣ) where
  ρ : Representation ℂ G A
  kernel : ∀ g, η g = 1 → ρ g = 1
  stable : ∀ β g x, x ∈ fibre L R ξ β → ρ g x ∈ fibre L R ξ β

variable {L : Levi k n} {R : A →ₗ[ℂ] Mat m} {ξ : Fin m → Lattice n} {η : G →ₜ* ℂˣ}

def Diagram.sub (D : Diagram L R ξ η) (β : Weight n) : Subrepresentation D.ρ where
  toSubmodule := fibre L R ξ β
  apply_mem_toSubmodule g := fun {_} hx => D.stable β g _ hx

abbrev Diagram.pin (D : Diagram L R ξ η) (β : Weight n) :=
  FiniteRepresentation.of (D.sub β).toRepresentation

/-- Use `R` for the original action and `read` in coordinates adapted to
triangularizing the Levi factor at `w`. -/
structure Model (L : Levi k n) (P : Path (Weight n)) (w : G) (η : G →ₜ* ℂˣ)
    (R : A →ₗ[ℂ] Mat m) (ξ : Fin m → Lattice n) (τ : Lattice n →+ Additive ℂˣ) where
  adjoint : Adjoint A R (fun i => restrict L (ξ i))
  diagram : Diagram L R ξ η
  pinned : ∀ β ∈ P.returning, SplitModel L β (diagram.pin β) ∨
    UnitaryModel L η β (diagram.pin β) ∨ OrthogonalModel L η β (diagram.pin β)
  read : A →ₗ[ℂ] Mat m
  injective : Function.Injective read
  basis : ∀ β ∈ P.returning, ∃ B : Module.Basis ↥(lines L β) ℂ (fibre L R ξ β),
    ∀ a : ↥(lines L β), ∀ i j, read (B a).val i j ≠ 0 → ξ i - ξ j = a.val
  U : Matrix.GeneralLinearGroup (Fin m) ℂ
  triangular : U.val.IsUpperTriangular
  diagonal : ∀ i, U.val i i = ((τ (ξ i)).toMul : ℂ)
  conjugation : ∀ x, read (A.representation w x) = U.val * read (diagram.ρ w x) * (U⁻¹).val

end ClassicalMatrix

open ClassicalMatrix

/-- Construct both kinds of classical parameter, specifying their actual
weight representations, pinned representations and torus values. -/
def ClassicalMatrixParameterStatement : Prop :=
  (∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {ψ : AdditiveCharacter F E} {k : Kind} {m n : ℕ} (L : Levi k n), L.Standard →
   ∀ (P : Path (Weight n)) (w : weilSubgroup F E) (S : PadicClassical.Splitting F E ψ),
     (S = .split → ∀ α, L.galois.act α = α) →
   ∀ (A : Pair.{u,v} F E), A.toFiniteRepresentation.IsContinuous →
   ∀ (R : A →ₗ[ℂ] Mat m) (ξ : Fin m → Lattice n) (τ : Lattice n →+ Additive ℂˣ)
     (M : Model L P w S.sign R ξ τ),
     ∃ (h : ∀ β, IsStable A (fibre L R ξ β)) (J : PadicClassical.Parameter.{u,v} ψ w L P),
       J.pair = (fun β => subpair (fibre L R ξ β) (h β)) ∧ J.pinned = M.diagram.pin ∧
       J.splitting = S ∧ J.torus = τ) ∧
  (∀ {G : Type} [Group G] [TopologicalSpace G] {k : Kind} {m n : ℕ}
     (L : Levi k n), L.Standard →
   ∀ (P : Path (Weight n)) (w : G) (η : G →ₜ* ℂˣ), η ^ 2 = 1 →
   ∀ (V : ArchimedeanLift.Continuous G),
     let A := WeilDeligneRepresentation.zeroMonodromy (1 : G →* ℂˣ) V.val
     ∀ (R : A →ₗ[ℂ] Mat m) (ξ : Fin m → Lattice n) (τ : Lattice n →+ Additive ℂˣ)
       (M : Model L P w η R ξ τ),
       ∃ (h : ∀ β, IsStable A (fibre L R ξ β)) (J : ArchimedeanClassical.Parameter w η L P),
         (∀ β, (J.V β).val = (subpair (fibre L R ξ β) (h β)).toFiniteRepresentation) ∧
         (∀ β, (J.pinned β).val = M.diagram.pin β) ∧ J.torus = τ)

end Langlands.Endoscopy.GenericIntertwining
