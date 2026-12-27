import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointTransport
import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointTriangular
import Langlands.Endoscopy.GenericIntertwining.ClassicalMatrixParameterProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalPresentation

/-! # The archimedean parameter on the actual adjoint constituents -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight OppositeRoot
open CentralBlocks LiftScalar ClassicalMatrix
open ArchimedeanClassical (component)
open Langlands.Weil.Archimedean Langlands.LocalFactor.Archimedean
open scoped _root_.Matrix Classical

variable {k : Kind} {n : ℕ} {L : Levi k n} {t : Twist} {G : Type} [Group G]
  [TopologicalSpace G] {η : G →ₜ* ℂˣ}

/-- Choose a triangularization of the cocycle value at `w` within the dual Levi. -/
def Parameter.triangularizer (φ : Parameter L t η) (w : G) :
    {h : GL (Fin (size k n)) ℂ // h ∈ group k n ∧
      Blocks (fun a => restrict L (weight k n a)) false h.val ∧
      (h⁻¹ * φ.toFun w * h).val.IsUpperTriangular} :=
  let h := triangularizable L (φ.toFun w) (φ.dual w) (φ.levi w)
  ⟨h.choose, h.choose_spec⟩

/-- The classical parameter with its Weil and pinned actions on the same
weight spaces, using a triangularization only to compute the torus and
exhibit the Levi part at `w`. -/
def Parameter.toClassical (hL : L.Standard) (ht : t.Fits L) (hη : η ^ 2 = 1)
    (φ : Parameter L t η) (P : Path (Weight n)) (hP : P.P₁ ⊆ positiveWeights L) (w : G) :
    ArchimedeanClassical.Parameter w η L P :=
  let h := φ.triangularizer w
  let M := adjointModel hL ht hη φ P hP w h.property.1 h.property.2.1 h.property.2.2
  { V := fun β => ⟨(constituent hη ht φ β).toFiniteRepresentation,
      constituent_continuous ht hη φ β⟩
    opposite := fun β _ => ((adjointPair_adjoint hη ht φ).dual β).map
      fun e => e.representationEquiv
    torus := torusOf (diagUnit h.property.2.2)
    pinned := fun β => ⟨(adjointDiagram hη ht φ).pin β, M.diagram.continuous hη β⟩
    basis := fun β hb => pinnedRootMatrices _ hη L hL β _ (M.pinned β hb)
    levi := fun β hb => M.levi β hb ((adjointPair_adjoint hη ht φ).stable β) }

variable (hL : L.Standard) (ht : t.Fits L) (hη : η ^ 2 = 1)
  (φ : Parameter L t η) (P : Path (Weight n)) (hP : P.P₁ ⊆ positiveWeights L)

theorem Parameter.toClassical_V (w : G) (β : Weight n) :
    ((φ.toClassical hL ht hη P hP w).V β).val =
      (constituent hη ht φ β).toFiniteRepresentation := rfl

theorem Parameter.toClassical_pinned (w : G) (β : Weight n) :
    ((φ.toClassical hL ht hη P hP w).pinned β).val =
      (adjointDiagram hη ht φ).pin β := rfl

/-- The signed block value for the general linear, symplectic and orthogonal cases. -/
theorem Parameter.toClassical_block (w : G) (htu : t ≠ .unitary)
    (i : Fin n) (hi : coord L i ≠ 0) :
    ∃ (B : ArchimedeanLift.Continuous G) (e : B.val ≃ₗ[ℂ] (Block L i → ℂ)),
      (∀ g v, e (B.val.representation g v) = (φ.blockMatrix i g).mulVec (e v)) ∧
      ((φ.toClassical hL ht hη P hP w).torus (block L i)).toMul =
        B.val.determinantCharacter w :=
  let h := φ.triangularizer w
  block_clause ht htu φ w h.property.1 h.property.2.1 h.property.2.2 i hi

theorem component_square : component ^ 2 = 1 := by
  ext g
  have e : component g = if g.parity then -1 else 1 := rfl
  simp [pow_two, e]
  split <;> simp

/-- The signed block value for a real unitary group uses the complex Weil
parameter at `-1`, since the square of the distinguished lift `j` is `-1`. -/
theorem Parameter.toClassical_unitary_block (hu : Twist.unitary.Fits L)
    (ψ : Parameter L .unitary component) (i : Fin n) :
    ∃ (B : ArchimedeanLift.Continuous ComplexWeil) (e : B.val ≃ₗ[ℂ] (Block L i → ℂ)),
      (∀ z v, e (B.val.representation z v) =
        (ψ.blockMatrix i (RealWeil.ofComplex z)).mulVec (e v)) ∧
      ((ψ.toClassical hL hu component_square P hP RealWeil.j).torus (block L i)).toMul =
        B.val.determinantCharacter (-1) := by
  let h := ψ.triangularizer RealWeil.j
  have hj : component RealWeil.j ≠ 1 := by
    change (-1 : ℂˣ) ≠ 1
    intro e
    have eq := congrArg Units.val e
    norm_num at eq
  exact block_clause_unitary hu ψ RealWeil.j hj h.property.1 h.property.2.1
    h.property.2.2 i RealWeil.ofComplex (fun _ => rfl) (-1) RealWeil.j_sq.symm

/-- The actual complex weight presentations at the distinguished element `-1`. -/
def Parameter.complexPresentations (φ ψ : Parameter L t (1 : ComplexWeil →ₜ* ℂˣ))
    (hψ : ψ.Bounded) (χ : Weight n → ComplexWeil →ₜ* ℂˣ)
    (he : ∀ z, (φ.toFun z).val = twistDiagonal L χ z * (ψ.toFun z).val) :
    ∀ β, ComplexPresentation ((φ.toClassical hL ht (one_pow 2) P hP (-1)).V β) :=
  (φ.toClassical hL ht (one_pow 2) P hP (-1)).complexPresentations
    (fun β z => constituent_semisimple ht (one_pow 2) φ ψ hψ χ he β z rfl)

/-- The actual real weight presentations at the distinguished lift `j`. -/
def Parameter.realPresentations (φ ψ : Parameter L t component)
    (hψ : ψ.Bounded) (χ : Weight n → RealWeil →ₜ* ℂˣ)
    (he : ∀ g, (φ.toFun g).val = twistDiagonal L χ g * (ψ.toFun g).val) :
    ∀ β, RealPresentation ((φ.toClassical hL ht component_square P hP RealWeil.j).V β) :=
  (φ.toClassical hL ht component_square P hP RealWeil.j).realPresentations
    (fun β z => constituent_semisimple ht component_square φ ψ hψ χ he β
      (RealWeil.ofComplex z) rfl)

end Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint
