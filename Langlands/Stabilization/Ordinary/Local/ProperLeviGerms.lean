import Langlands.Endoscopy.Weighted.OrbitalGerm

/-! # Comparison of proper Levi germs by triangularity in Arthur III §3 -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v x l w

namespace Langlands.Stabilization.Ordinary.Local.Germs

/-- Uniformity in a finite space of geometric distributions. Restrictions to
an infinite-dimensional space of tests may be checked one test at a time. -/
def UniformGermAnnihilation : Prop :=
  ∀ (A : Tests.{u,v}) (U : Submodule ℂ (Dist A)) [FiniteDimensional ℂ U]
    (N : Submodule ℂ A.Q) (X : Type x) (F : Filter X) (d : X → U),
    (∀ f ∈ N, ∀ᶠ i in F, (d i).val f = 0) →
    ∀ᶠ i in F, (d i).val ∈ N.dualAnnihilator

/-- Compare the two expansions inside each proper Levi after applying the
local induction hypothesis to the regular argument and to lower singular terms.
The top term is evaluated directly on the orbital quotient. -/
def ProperLeviGermComparison : Prop :=
  ∀ (X : Type x) (F : Filter X) (L : Type l) (below : L → Finset L) (rank : L → ℕ),
    (∀ a, ∀ b ∈ below a, rank b < rank a) →
    ∀ (A : L → Tests.{u,v}) (U : ∀ a, Submodule ℂ (Dist (A a)))
    [∀ a, FiniteDimensional ℂ (U a)] (g gE : ∀ a, X → U a)
    (w wE : ∀ a b, U b → (A a).Q → ℂ),
    (∀ a, ∀ b ∈ below a, ∀ δ f, wE a b δ f = w a b δ f) →
    (∀ a (f : (A a).Q), ∀ᶠ i in F,
      (gE a i).val f + ∑ b ∈ below a, wE a b (gE b i) f =
      (g a i).val f + ∑ b ∈ below a, w a b (g b i) f) →
    ∀ a, gE a =ᶠ[F] g a

/-- For a proper group in (3.5)–(3.6), test the expansion on the whole
orbital quotient or its stably null subspace. The allowed part of the extended
basis must span the annihilator within the geometric space. -/
def ProperLeviStableGermSupport : Prop :=
  ∀ (A : Tests.{u,v}) (U : Submodule ℂ (Dist A)) (J : Type w) [Fintype J]
    (b : Module.Basis J ℂ U) (N : Submodule ℂ A.Q) (allowed : Set J),
    (∀ δ : U, δ.val ∈ N.dualAnnihilator → δ ∈ Submodule.span ℂ (b '' allowed)) →
    ∀ (X : Type x) (F : Filter X) (h : X → U) (K : Type l) [Fintype K]
    (k : K → X → ℂ) (s : K → A.Q → ℂ),
    (∀ f ∈ N, ∀ r, s r f = 0) →
    (∀ f ∈ N, ∀ᶠ i in F, (h i).val f + ∑ r, k r i * s r f = 0) →
    ∀ᶠ i in F, (h i).val ∈ N.dualAnnihilator ∧ ∀ j, j ∉ allowed → b.repr (h i) j = 0

end Langlands.Stabilization.Ordinary.Local.Germs

namespace Langlands.Stabilization.Ordinary.Local

/-- The common finite-dimensional step and the two comparisons. -/
def ProperLeviGermsStatement : Prop :=
  Germs.UniformGermAnnihilation.{u,v,x} ∧ Germs.ProperLeviGermComparison.{u,v,x,l} ∧
    Germs.ProperLeviStableGermSupport.{u,v,x,l,w}

end Langlands.Stabilization.Ordinary.Local
