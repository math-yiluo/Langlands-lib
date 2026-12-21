import Langlands.Endoscopy.GenericIntertwining.ClassicalMatrixParameter
import Langlands.Endoscopy.GenericIntertwining.ClassicalFold

/-! # One family of Weil–Deligne pairs for all signed Weyl paths -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight LiftScalar MatrixWeight OppositeRoot ClassicalMatrix
open WeilDeligneRepresentation.LinearAlgebra
open scoped Classical

universe u v

/-- An auxiliary path can index all the positive fibres. For any such index, the
same ambient model supplies the weight parameters for every composable pair
from `L`, including the same pairs on weights that do not return. -/
def PadicMatrixPathsStatement : Prop :=
  ∀ {k : Kind} {n : ℕ} (L : Levi k n), L.Standard →
    (∃ Q : Path (Weight n), Q.returning = positiveWeights L) ∧
  ∀ (Q : Path (Weight n)), Q.returning = positiveWeights L →
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {ψ : AdditiveCharacter F E} {m : ℕ} (w : weilSubgroup F E)
    (S : PadicClassical.Splitting F E ψ), (S = .split → ∀ α, L.galois.act α = α) →
  ∀ (φ : Pair.{u,v} F E), φ.toFiniteRepresentation.IsContinuous →
  ∀ (ρ : φ →ₗ[ℂ] Mat m) (ξ : Fin m → Lattice n) (τ : Lattice n →+ Additive ℂˣ)
    (Y : Model L Q w S.sign ρ ξ τ),
  ∃ hs : ∀ β, IsStable φ (fibre L ρ ξ β),
    let pair := fun β => subpair (fibre L ρ ξ β) (hs β)
    (∀ β, (pair β).toFiniteRepresentation.IsContinuous) ∧
    ∀ (M N : Levi k n), M.Standard → N.Standard →
    ∀ (a b : Signed n), L.Relative M a → M.Relative N b →
    ∃ (P : Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter)
      (A R : Path (Lattice n)) (Mo : Model L P w S.sign ρ ξ τ)
      (J : PadicClassical.Parameter.{u,v} ψ w L P),
      ClassicalWeight.Realizes L M N a b P x c ∧ ClassicalFold.Realizes L M N a b A R ∧
      Mo.diagram = Y.diagram ∧ Mo.read = Y.read ∧ Mo.U = Y.U ∧
      J.pair = pair ∧ J.pinned = Mo.diagram.pin ∧ J.splitting = S ∧ J.torus = τ

end Langlands.Endoscopy.GenericIntertwining
