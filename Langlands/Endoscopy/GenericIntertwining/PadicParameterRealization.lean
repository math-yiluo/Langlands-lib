import Langlands.Endoscopy.GenericIntertwining.PadicScalarData
import Langlands.Endoscopy.GenericIntertwining.ClassicalMatrixParameter
import Langlands.Endoscopy.GenericIntertwining.ClassicalGLBlocks
import Mathlib.RepresentationTheory.Irreducible

/-! # Realizing p-adic weight parameters and their split central character -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ClassicalMatrix CentralBlocks LiftScalar MatrixWeight OppositeRoot
open Aubert.General Correspondence WeilDeligneRepresentation.LinearAlgebra
open scoped Classical

universe u v a b l g d

/-- At every nonzero signed block, one matching GL occurrence with nonzero image. -/
def GLBlocks.Occurs (p : ℕ) [Fact p.Prime] {k : Kind} {n : ℕ} (L : Levi k n)
    (B : Type b) [Field B] {K : Type l} [Field K] [Algebra B K]
    {G : Type g} [Group G] [TopologicalSpace G] (U : Frame k n K G) (D : Parabolic G)
    (τ : Lattice n →+ Additive ℂˣ) {V : Type d} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ D.M V) : Prop :=
  ∀ i : Fin n, coord L i ≠ 0 → ∃ (m : D.M) (F : PadicField.{u} p) (c : FullMap.{u,v,a} F),
    U.read (m : G) = torus k K (block L i) (Units.map (algebraMap B K).toMonoidHom (-1)) ∧
    IsFullCorrespondence F c ∧ ∃ z ∈ generators F c π m τ (block L i), z ≠ 0

/-- Choose arithmetic data before the matrix model. For every compatible
model and irreducible representation recover the actual subpairs and the
value of the split centre at minus one. -/
def PadicParameterRealizationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    (ψ : AdditiveCharacter F E), ∃ C : PadicClassical.Constants.{u,v} F E ψ,
  ∀ {k : Kind} {m n : ℕ} (L : Levi k n) (P : Path (Weight n))
    (S : PadicClassical.Splitting F E ψ), (S = .split → ∀ α, L.galois.act α = α) →
  ∀ (A : Pair.{u,v} F E), A.toFiniteRepresentation.IsContinuous →
  ∀ (R : A →ₗ[ℂ] Mat m) (ξ : Fin m → Lattice n) (τ : Lattice n →+ Additive ℂˣ)
    (M : Model L P C.w S.sign R ξ τ)
    {B : Type b} [Field B] {K : Type l} [Field K] [Algebra B K]
    {G : Type g} [Group G] [TopologicalSpace G] {U : Frame k n K G} {D : Parabolic G}
    (h : U.Realizes L D B) {V : Type d} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ D.M V), π.IsIrreducible → GLBlocks.Occurs.{u,v,a,b,l,g,d} p L B U D τ π →
    ∃ (hs : ∀ β, IsStable A (fibre L R ξ β)) (J : PadicClassical.Parameter.{u,v} ψ C.w L P),
      J.pair = (fun β => subpair (fibre L R ξ β) (hs β)) ∧ J.pinned = M.diagram.pin ∧
      J.splitting = S ∧ J.torus = τ ∧
      ∀ (y : L.splitCenter) (v : V), π (Frame.eval h y (-1)) v = ((J.torus y.val).toMul : ℂ) • v

end Langlands.Endoscopy.GenericIntertwining
