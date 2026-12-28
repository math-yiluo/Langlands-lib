import Langlands.Global.Adelic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Instances.Matrix

/-! # Simultaneous isolation in archimedean Cartan coordinates -/

noncomputable section

open Set Topology

namespace Langlands.Endoscopy.LieGlobal

open Global

universe u t b

/-- Projection of the rational diagonal to the finite adeles. -/
def finiteScalar (k : Type u) [Field k] [NumberField k] : k →+* FiniteAdeles k :=
  (RingHom.snd (InfiniteAdeles k) (FiniteAdeles k)).comp (diagonal k)

/-- The characteristic polynomial at the finite support and at all archimedean
Cartan coordinates comes from a single rational polynomial. The archimedean
coordinates are evaluated in the weights of the representation. -/
def spectralSupport {k : Type u} [Field k] [NumberField k]
    {T : InfinitePlace k → Type t} {n : ℕ}
    (C : Set (Matrix (Fin n) (Fin n) (FiniteAdeles k)))
    (w : ∀ v, T v → Fin n → InfiniteCompletion k v) : Set (∀ v, T v) :=
  {z | ∃ (p : Polynomial k) (A : Matrix (Fin n) (Fin n) (FiniteAdeles k)), A ∈ C ∧
    p.map (finiteScalar k) = A.charpoly ∧
    ∀ v, p.map ((infiniteProjection k v).comp (diagonal k)) =
      (Matrix.diagonal (w v (z v))).charpoly}

/-- A finite family of weight systems and compact finite-place bounds admits a
common isolating product of compact neighborhoods inside any prescribed open
region. The center need not occur in the support. -/
def SupportIsolationStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {T : InfinitePlace k → Type t} [∀ v, TopologicalSpace (T v)]
    [∀ v, T2Space (T v)] [∀ v, LocallyCompactSpace (T v)]
    {B : Type b} [Finite B] (n : B → ℕ)
    (C : ∀ a, Set (Matrix (Fin (n a)) (Fin (n a)) (FiniteAdeles k)))
    (w : ∀ a v, T v → Fin (n a) → InfiniteCompletion k v),
    (∀ a, IsCompact (C a)) → (∀ a v, Continuous (w a v)) →
    (∀ a v, Function.Injective (w a v)) →
    (∀ L : Set (∀ v, T v), IsCompact L →
      (L ∩ ⋃ a, spectralSupport (C a) (w a)).Finite) ∧
    ∀ (x : ∀ v, T v) (O : Set (∀ v, T v)), O ∈ 𝓝 x →
      ∃ U : ∀ v, Set (T v), (∀ v, U v ∈ 𝓝 (x v) ∧ IsCompact (U v)) ∧
        univ.pi U ⊆ O ∧ ∀ a, ∀ z ∈ univ.pi U, z ∈ spectralSupport (C a) (w a) → z = x

end Langlands.Endoscopy.LieGlobal
