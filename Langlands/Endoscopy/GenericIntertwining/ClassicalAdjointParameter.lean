import Langlands.Endoscopy.GenericIntertwining.ClassicalMatrixParameter
import Langlands.Endoscopy.GenericIntertwining.ClassicalCentralBlocks
import Langlands.Endoscopy.GenericIntertwining.ClassicalOrbitFibre
import Langlands.Endoscopy.Classical.TitsCompatibility
import Langlands.Weil.Representation.Determinant

/-! # Archimedean classical parameters as dual cocycles and their adjoint matrix models -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight PinnedRoot OppositeRoot
open ClassicalMatrix CentralBlocks LiftScalar
open scoped Matrix Classical

namespace ClassicalAdjoint

variable {k : Kind} {n : ℕ}

/-- Size of the standard representation of the dual group: `n` for `GL n`,
`2n` for `Sp 2n` and `SO 2n`, and `2n+1` for `SO (2n+1)`. -/
abbrev size (k : Kind) (n : ℕ) : ℕ := k.dual.dim n

/-- Weight of a standard dual coordinate: the axes first, the negated axes in
reverse order last, and zero on the middle coordinate of `SO (2n+1)`. -/
def weight (k : Kind) (n : ℕ) (a : Fin (size k n)) : Lattice n :=
  if h : a.val < n then axis ⟨a.val, h⟩
  else if h' : a.rev.val < n then -axis ⟨a.rev.val, h'⟩ else 0

/-- Antidiagonal Gram matrix of the standard dual form. It is symmetric for the
orthogonal dual groups; for `Sp 2n` the entries are `1` in the first `n` rows
and `-1` in the last `n` rows. -/
def gram (k : Kind) (n : ℕ) : Mat (size k n) :=
  Matrix.of fun a b => if b = a.rev then (if k = .odd ∧ n ≤ a.val then -1 else 1) else 0

/-- The dual Lie algebra in the standard representation: all matrices in the
linear case, otherwise the Lie algebra of the isometry group of `gram`. -/
def lie (k : Kind) (n : ℕ) : Submodule ℂ (Mat (size k n)) where
  carrier := {X | k ≠ .linear → Xᵀ * gram k n + gram k n * X = 0}
  zero_mem' := fun _ => by simp
  add_mem' := by
    intro X Y hX hY h
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc _ = (Xᵀ * gram k n + gram k n * X) + (Yᵀ * gram k n + gram k n * Y) := by abel
      _ = 0 := by rw [hX h, hY h, add_zero]
  smul_mem' := by
    intro c X hX h
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX h, smul_zero]

/-- The connected dual group in the standard representation: all of `GL n` in
the linear case, otherwise the isometries of `gram` of determinant one. -/
def group (k : Kind) (n : ℕ) : Subgroup (GL (Fin (size k n)) ℂ) where
  carrier := {g | k ≠ .linear → g.valᵀ * gram k n * g.val = gram k n ∧ g.val.det = 1}
  one_mem' := fun _ => by simp
  mul_mem' := by
    intro g h hg hh hk
    obtain ⟨hg1, hg2⟩ := hg hk
    obtain ⟨hh1, hh2⟩ := hh hk
    refine ⟨?_, ?_⟩
    · calc (g * h).valᵀ * gram k n * (g * h).val
          = h.valᵀ * (g.valᵀ * gram k n * g.val) * h.val := by
            simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = gram k n := by rw [hg1, hh1]
    · rw [Units.val_mul, Matrix.det_mul, hg2, hh2, one_mul]
  inv_mem' := by
    intro g hg hk
    obtain ⟨hg1, hg2⟩ := hg hk
    refine ⟨?_, ?_⟩
    · calc (g⁻¹).valᵀ * gram k n * (g⁻¹).val
          = (g⁻¹).valᵀ * (g.valᵀ * gram k n * g.val) * (g⁻¹).val := by rw [hg1]
        _ = (g.val * (g⁻¹).val)ᵀ * gram k n * (g.val * (g⁻¹).val) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = gram k n := by rw [Units.mul_inv, Matrix.transpose_one, Matrix.one_mul,
            Matrix.mul_one]
    · have h1 := congrArg Matrix.det (Units.inv_mul g)
      rw [Matrix.det_mul, hg2, mul_one, Matrix.det_one] at h1
      exact h1

/-- The three quasi-split forms: split, nonsplit even orthogonal and unitary. -/
inductive Twist where
  | split
  | orthogonal
  | unitary
  deriving DecidableEq

/-- The Galois action of the Levi matches the form, as in `ClassicalFold.Form`. -/
def Twist.Fits : Twist → Levi k n → Prop
  | .split, L => ∀ x, L.galois.act x = x
  | .orthogonal, L => k = .even ∧ ∀ x (i : Fin n), L.galois.act x i =
      if i.val + 1 = n then -x i else x i
  | .unitary, L => k = .linear ∧ ∀ x (i : Fin n), L.galois.act x i = -x i.rev

/-- Exchange of the two middle coordinates `n - 1` and `n` of `SO 2n`. -/
def middle (k : Kind) (n : ℕ) : Equiv.Perm (Fin (size k n)) :=
  if h : n < size k n then Equiv.swap ⟨n - 1, by omega⟩ ⟨n, h⟩ else 1

/-- Alternating antidiagonal matrix defining the unitary diagram automorphism. -/
def unitaryGram (m : ℕ) : Mat m :=
  Matrix.of fun a b => if b = a.rev then (-1 : ℂ) ^ a.val else 0

/-- The diagram automorphism of the dual group for the form, on matrices:
trivial, conjugation by the middle exchange, or `g ↦ J (g⁻¹)ᵀ J⁻¹` with
`J = unitaryGram`, whose inverse is `(-1) ^ (m - 1) • J`. -/
def twistGroup (t : Twist) (g : GL (Fin (size k n)) ℂ) : Mat (size k n) :=
  match t with
  | .split => g.val
  | .orthogonal => g.val.submatrix (middle k n) (middle k n)
  | .unitary => unitaryGram _ * (g⁻¹).valᵀ * ((-1 : ℂ) ^ (size k n - 1) • unitaryGram _)

/-- The differential of `twistGroup` on the dual Lie algebra. -/
def twistLie (t : Twist) (X : Mat (size k n)) : Mat (size k n) :=
  match t with
  | .split => X
  | .orthogonal => X.submatrix (middle k n) (middle k n)
  | .unitary => PinnedRoot.unitary X

/-- A continuous cocycle with values in the dual Levi of `L`. The action uses
the diagram automorphism when `η g ≠ 1`. An archimedean L-parameter representative
gives such a cocycle. Admissibility, including semisimplicity of Weil values on
the general linear blocks, is not required here. -/
structure Parameter (L : Levi k n) (t : Twist) {G : Type} [Group G] [TopologicalSpace G]
    (η : G →ₜ* ℂˣ) where
  toFun : G → GL (Fin (size k n)) ℂ
  continuous : Continuous toFun
  dual : ∀ g, toFun g ∈ group k n
  levi : ∀ g, Blocks (fun a => restrict L (weight k n a)) false (toFun g).val
  cocycle : ∀ g h, (toFun (g * h)).val =
    (toFun g).val * (if η g = 1 then (toFun h).val else twistGroup t (toFun h))

variable {G : Type} [Group G] [TopologicalSpace G] {L : Levi k n} {t : Twist}
  {η : G →ₜ* ℂˣ}

/-- The values of the cocycle have compact closure in `GL`. -/
def Parameter.Bounded (φ : Parameter L t η) : Prop :=
  IsCompact (closure (Set.range φ.toFun))

/-- The adjoint action of `g` on matrices through the parameter. -/
def adjoint (φ : Parameter L t η) (g : G) (X : Mat (size k n)) : Mat (size k n) :=
  (φ.toFun g).val * (if η g = 1 then X else twistLie t X) * (φ.toFun g)⁻¹.val

/-- Diagonal matrix of a family of characters evaluated on restricted weights. -/
def twistDiagonal (L : Levi k n) (χ : Weight n → G →ₜ* ℂˣ) (g : G) : Mat (size k n) :=
  Matrix.diagonal fun a => ((χ (restrict L (weight k n a)) g : ℂˣ) : ℂ)

/-- Dual standard coordinates whose restricted weight is that of the axis `i`. -/
abbrev Block (L : Levi k n) (i : Fin n) :=
  {a : Fin (size k n) // restrict L (weight k n a) = restrict L (axis i)}

/-- The block of the parameter on the coordinates of `Block L i`. -/
def Parameter.blockMatrix (φ : Parameter L t η) (i : Fin n) (g : G) :
    Matrix (Block L i) (Block L i) ℂ :=
  (φ.toFun g).val.submatrix Subtype.val Subtype.val

end ClassicalAdjoint

open ClassicalAdjoint

/-- The adjoint representation of a continuous dual Levi cocycle on the dual Lie
algebra gives a classical matrix model at any `w`, conjugating by an element
of the dual Levi that triangularizes the cocycle value at `w`. Its torus is
the diagonal of the triangular matrix, given on the signed central blocks by
determinants of the block Weil representations at `w`, or at `w * w` through a
subgroup on which the form character is trivial in the unitary case. For twists
of bounded cocycles by characters of the restricted weights, the elements
where the form character is trivial act semisimply. -/
def ClassicalAdjointParameterStatement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] {k : Kind} {n : ℕ} (L : Levi k n), L.Standard →
  ∀ (t : Twist), t.Fits L → ∀ (η : G →ₜ* ℂˣ), η ^ 2 = 1 →
  ∀ (φ : Parameter L t η) (P : Path (Weight n)), P.P₁ ⊆ positiveWeights L → ∀ w : G,
  ∃ (V : ArchimedeanLift.Continuous G) (ι : V.val ≃ₗ[ℂ] lie k n),
    (∀ g x, (ι (V.val.representation g x) : Mat (size k n)) = adjoint φ g (ι x)) ∧
    ((∃ ψ : Parameter L t η, ψ.Bounded ∧ ∃ χ : Weight n → G →ₜ* ℂˣ,
        ∀ g, (φ.toFun g).val = twistDiagonal L χ g * (ψ.toFun g).val) →
      ∀ g, η g = 1 → Module.End.IsSemisimple (V.val.representation g)) ∧
    let A := WeilDeligneRepresentation.zeroMonodromy (1 : G →* ℂˣ) V.val
    let R : A →ₗ[ℂ] Mat (size k n) := (lie k n).subtype ∘ₗ ι.toLinearMap
    ∃ (τ : Lattice n →+ Additive ℂˣ) (M : Model L P w η R (weight k n) τ)
      (h : GL (Fin (size k n)) ℂ), h ∈ group k n ∧
      Blocks (fun a => restrict L (weight k n a)) false h.val ∧
      (∀ x, M.read x = (h⁻¹).val * R x * h.val) ∧ M.U = h⁻¹ * φ.toFun w * h ∧
      (∀ g x, R (M.diagram.ρ g x) = if η g = 1 then R x else twistLie t (R x)) ∧
      (∀ i, coord L i ≠ 0 → t ≠ .unitary →
        ∃ (B : ArchimedeanLift.Continuous G) (e : B.val ≃ₗ[ℂ] (Block L i → ℂ)),
          (∀ g v, e (B.val.representation g v) = (φ.blockMatrix i g).mulVec (e v)) ∧
          (τ (block L i)).toMul = B.val.determinantCharacter w) ∧
      (∀ i, coord L i ≠ 0 → t = .unitary → η w ≠ 1 →
        ∀ {H : Type} [Group H] [TopologicalSpace H] (j : H →ₜ* G), (∀ x, η (j x) = 1) →
        ∀ u : H, j u = w * w →
        ∃ (B : ArchimedeanLift.Continuous H) (e : B.val ≃ₗ[ℂ] (Block L i → ℂ)),
          (∀ x v, e (B.val.representation x v) = (φ.blockMatrix i (j x)).mulVec (e v)) ∧
          (τ (block L i)).toMul = B.val.determinantCharacter u)

end Langlands.Endoscopy.GenericIntertwining
