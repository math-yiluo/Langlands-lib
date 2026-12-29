import Langlands.Stabilization.Descent.NonstandardTruncation
import Langlands.Stabilization.Descent.NonstandardWeightedScale

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Endoscopy.Weighted Finset

namespace Scale

attribute [local instance] Parabolic.affineLeft

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- The unipotent term at the distinguished truncation parameter, with
an adelic test on the full group. -/
def continued {A : Pinned F} (D : Parabolic.Truncation A) (f : Parabolic.AdelicTest A) : ℂ :=
  D.chamber.polynomial D.degree (D.integrated D.identityAction 1 (Parabolic.unip A) f.val)
    D.origin

/-- Paired unipotent expansions over the Levi intervals. The rows `J`
use the original tests, and `K` use the pullbacks under homothety. -/
structure Expansion (V : Finset (Place F)) where
  Λ : Type
  [order : PartialOrder Λ]
  [bot : LocallyFiniteOrderBot Λ]
  [intervals : LocallyFiniteOrder Λ]
  group : Λ → Pinned F
  pins : Λ → Pins V
  trunc : ∀ G, Parabolic.Truncation (group G)
  orderW : Λ → ℕ
  nonzero : ∀ G, orderW G ≠ 0
  U : Λ → Type
  [finite : ∀ M, Fintype (U M)]
  perm : ∀ M, Equiv.Perm (U M)
  a : ∀ M, U M → ℂ
  Test : Λ → Type
  lie : ∀ G, Test G → LieFamily (pins G) → ℂ
  first : ∀ G, Test G → Parabolic.AdelicTest (group G)
  second : ∀ G, Test G → Parabolic.AdelicTest (group G)
  J : ∀ G M, U M → Test G → ℂ
  K : ∀ G M, U M → Test G → ℂ
  independent : ∀ G, LinearIndependent ℂ (J G G)

namespace Expansion

attribute [instance] order bot intervals finite

variable (E : Expansion V)

def weight (G : E.Λ) : ℂ := E.orderW G

/-- Evaluation on a single Levi block, before multiplying by its Weyl ratio. -/
def block (R : ∀ G M, E.U M → E.Test G → ℂ) (G M : E.Λ) (t : E.Test G) : ℂ :=
  ∑ x, E.a M x * R G M x t

def total (R : ∀ G M, E.U M → E.Test G → ℂ) (G : E.Λ) (t : E.Test G) : ℂ :=
  ∑ M ∈ Iic G, E.weight M / E.weight G * E.block R G M t

/-- Two geometric expansions, a common Lie unfolding of their kernels,
and the two perturbation formulas for each corresponding pair of orbits. -/
structure Compatible (q : ℚ) : Prop where
  ordinary : ∀ G t, E.total E.J G t = continued (E.trunc G) (E.first G t)
  dilated : ∀ G t, E.total E.K G t = continued (E.trunc G) (E.second G t)
  unfolds : ∀ G t, Parabolic.Unfolds (E.trunc G) (E.pins G) (E.first G t) (E.second G t)
    (E.lie G t) (Parabolic.pull q (E.lie G t))
  limits : ∀ G M, M ≤ G → ∀ x t, Perturbation.Limits (E.pins G) q (E.lie G t)
    (E.J G M (E.perm M x) t) (E.K G M x t)

end Expansion
end Scale

/-- The proper Levi step of VI.5.7. Invariance of the orbit coefficients
implies the comparison block by block, including the ambient block. -/
def NonstandardLeviScaleStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (q : ℚ), q ≠ 0 →
    (∀ w : InfinitePlace F, (Sum.inl w : Place F) ∈ V) →
    (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → IsScaleUnit v q) →
    ∀ E : Scale.Expansion V, E.Compatible q →
    (∀ G M, M ≤ G → ∀ x t, E.K G M x t = E.J G M (E.perm M x) t) ∧
    (∀ M x, E.a M (E.perm M x) = E.a M x) ∧
    ∀ G M, M ≤ G → ∀ t, E.block E.K G M t = E.block E.J G M t

end Langlands.Stabilization.Descent.Nonstandard
