import Langlands.Endoscopy.GenericIntertwining.ClassicalGLBlocks
import Langlands.Endoscopy.GenericIntertwining.ClassicalGLParameter
import Langlands.Endoscopy.GenericIntertwining.ClassicalInducingModel

/-! # The general linear constituents of a block tensor inducing model -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Correspondence Weil.Local Parameter Parameter.LocalKind GLNormalization GLBlocks
open scoped Classical

universe u v a x d z t

/-- In a block tensor model a GL factor with an Artin parameter and matching
triangular coordinates supplies the required generators for the central action
at minus one. The homomorphism `e` maps the block product to the Levi. -/
def ClassicalTensorGeneratorsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (c : FullMap.{u,v,a} F)
    {ι : Type x} [DecidableEq ι] (s : ι → ℕ+) (k : ι) {H M : Type u} [Group H] [Group M]
    (e : ((i : ι) → GeneralLinear (s i) F.Carrier) × H →* M)
    {V : Type d} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V)
    {W : ι → Type z} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (s i) F.Carrier) (W i))
    {U : Type z} [AddCommGroup U] [Module ℂ U] (δ : Representation ℂ H U),
    IsBlockTensorModel e π σ δ →
  ∀ {D : Type t} [Group D] [TopologicalSpace D] (f : localWeilGroup F →* D)
    (φ : LRep nonarchimedean D (s k)), IsGLParameterOf F (artinMap F c) (s k) f φ (σ k) →
  ∀ (r : ReciprocityCandidate F) (w : localWeilGroup F), reciprocityHom F r w = -1 →
  ∀ {n : ℕ} (τ : Lattice n →+ Additive ℂˣ) (y : Lattice n),
    (Coordinates τ y (φ.val (f w,1)) ∨ Coordinates τ (-y) (φ.val (f w,1))) →
    Submodule.span ℂ (generators F c π (e (Pi.mulSingle k (GeneralLinear.scalar (-1)),1)) τ y) = ⊤

end Langlands.Endoscopy.GenericIntertwining
