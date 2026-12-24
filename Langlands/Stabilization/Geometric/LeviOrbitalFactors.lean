import Langlands.Stabilization.Geometric.LeviOrbitMeasure
import Langlands.Stabilization.Geometric.LeviProductSupport

/-! # Normalized ordinary orbital coordinates of products on the Levi -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula MeasureTheory
open scoped Classical CategoryTheory.MonObj

universe u t

namespace Langlands.Stabilization.Geometric

open GeometricTests OrbitalLift
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

/-- Convert raw local integrals to the invariant coordinate, retaining both
the global and the local normalization factors. -/
theorem DistributionBasis.OrbitalRatio.product_value
    {c : ζ.OrbitalClass V} {j : M.Indices V} {x : W.domain V j}
    {m : ∀ i : V, QuotientMeasure (x.val i)} {a : ℂˣ}
    (ha : D.OrbitalRatio c (productMeasure T.arch x m) a)
    (f : T.space) (r : ∀ i : V, ((M.localGroup i.val).component (j i)).points → ℂ)
    (hf : ∀ y : W.domain V j, f.val ⟨j,y⟩ = ∏ i, r i (y.val i))
    (b : V → ℂˣ) (z : V → ℂ)
    (hb : ∀ i, orbitalIntegral (x.val i) (m i).ν (r i) = (b i : ℂ) * z i) :
    (a : ℂ) * D.invariant (D.orbital c) f = ((∏ i, b i : ℂˣ) : ℂ) * ∏ i, z i := by
  rw [← ha.value_eq, OrbitalLift.value, funext hf, orbitalIntegral_product]
  simp_rw [hb]
  rw [Finset.prod_mul_distrib, Units.coe_prod]

namespace HeightDomainProducts

variable {Γ : V → Type t} {v : V} (P : HeightDomainProducts T Γ v)

/-- A lift of one orbital class with product normalization. Only compact
representatives at the distinguished place require a local integral formula. -/
structure OrbitModel (D : DistributionBasis ζ V T) (c : ζ.OrbitalClass V) (q : ∀ i, Γ i) where
  j : M.Indices V
  x : W.domain V j
  m : ∀ i : V, QuotientMeasure (x.val i)
  b : V → ℂˣ
  normalized : D.OrbitalRatio c (productMeasure T.arch x m) (∏ i, b i)
  r : ∀ i : V, P.H i →ₗ[ℂ] (((M.localGroup i.val).component (j i)).points → ℂ)
  restrict : ∀ i f (y : W.domain V j), P.r i f ⟨j,y⟩ = r i f (y.val i)
  localValue : ∀ i (f : P.H i), (∀ h : i = v, h ▸ f ∈ P.C) →
    orbitalIntegral (x.val i) (m i).ν (r i f) = (b i : ℂ) * P.o i f (q i)

variable {P} {c : ζ.OrbitalClass V} {q : ∀ i, Γ i}

theorem OrbitModel.compact (L : P.OrbitModel D c q) (f : ∀ i, P.H i) (hf : f v ∈ P.C) :
    D.invariant (D.orbital c) ⟨domainProduct P.r f, P.compactMem f hf⟩ =
      ∏ i, P.o i (f i) (q i) := by
  apply mul_left_cancel₀ (Units.ne_zero (∏ i, L.b i))
  apply L.normalized.product_value _ (fun i => L.r i (f i)) _ L.b
  · intro i
    apply L.localValue
    intro h
    subst i
    exact hf
  · intro y
    exact Finset.prod_congr rfl fun i _ => L.restrict i (f i) y

variable {A : Type*} (c : A → ζ.OrbitalClass V) (loc : A → ∀ i, Γ i)

theorem orbital_compactFactors (L : ∀ a, P.OrbitModel D (c a) (loc a)) :
    P.CompactFactors loc (fun a => D.invariant (D.orbital (c a))) :=
  fun f hf a => (L a).compact f hf

/-- The compact replacement preserves a given orbital coordinate, even when
the distinguished local representative is only almost compact. -/
theorem orbital_product (L : ∀ a, P.OrbitModel D (c a) (loc a)) (f : ∀ i, P.H i) (a : A) :
    D.invariant (D.orbital (c a)) (P.tests.prod f) = ∏ i, P.o i (f i) (loc a i) :=
  P.product loc _ (orbital_compactFactors c loc L) f a

end HeightDomainProducts

end Langlands.Stabilization.Geometric
