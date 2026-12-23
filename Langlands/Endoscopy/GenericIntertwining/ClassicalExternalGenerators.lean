import Langlands.Endoscopy.GenericIntertwining.ClassicalTensorGenerators

/-! # One general linear occurrence in a pure external tensor product -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Correspondence Weil.Local Parameter Parameter.LocalKind GLNormalization GLBlocks
open scoped Classical

universe u v a x d z t

/-- In a general linear product without a residual tensor factor, the
maps from a chosen slot span the inducing representation. -/
def ClassicalExternalGeneratorsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (c : FullMap.{u,v,a} F)
    {ι : Type x} [DecidableEq ι] (s : ι → ℕ+) (k : ι) {M : Type u} [Group M]
    (e : ((i : ι) → GeneralLinear (s i) F.Carrier) →* M)
    {V : Type d} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V)
    {W : ι → Type z} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (s i) F.Carrier) (W i)),
    Nonempty (Representation.Equiv (π.comp e) (FiniteTensor.external σ)) →
  ∀ {D : Type t} [Group D] [TopologicalSpace D] (f : localWeilGroup F →* D)
    (φ : LRep nonarchimedean D (s k)), IsGLParameterOf F (artinMap F c) (s k) f φ (σ k) →
  ∀ (r : ReciprocityCandidate F) (w : localWeilGroup F), reciprocityHom F r w = -1 →
  ∀ {n : ℕ} (τ : Lattice n →+ Additive ℂˣ) (y : Lattice n),
    (Coordinates τ y (φ.val (f w,1)) ∨ Coordinates τ (-y) (φ.val (f w,1))) →
    Submodule.span ℂ (generators F c π (e (Pi.mulSingle k (GeneralLinear.scalar (-1)))) τ y) = ⊤

end Langlands.Endoscopy.GenericIntertwining
