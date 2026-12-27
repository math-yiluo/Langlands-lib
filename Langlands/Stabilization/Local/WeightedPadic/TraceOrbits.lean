import Langlands.Stabilization.Local.WeightedPadic.TwistedInduction
import Langlands.Stabilization.Local.WeightedPadic.PaleyWienerRealization

/-! # Virtual tempered traces and inducing orbits in the rational Levi -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : SourceSpace F)
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (e : Weighted.HeightImage M.α ≃+ Λ)

/-- Virtual classes modulo equality of twisted trace distributions. -/
def traceSpan : Submodule ℂ (Distribution (rationalPoints M.G)) :=
  Submodule.span ℂ (Set.range fun p : TemperedOmega.{u} M × RealTorus Λ => p.1.traceAt e p.2)

variable {M}

def traceVector (τ : TemperedOmega.{u} M) (s : RealTorus Λ) : traceSpan.{u} M e :=
  ⟨τ.traceAt e s, Submodule.subset_span ⟨(τ, s), rfl⟩⟩

/-- The full linear space killed by the level condition on generators. -/
def withoutFixed (H : CompactOpenSubgroup (rationalPoints M.G)) :
    Submodule ℂ (traceSpan.{u} M e) :=
  Submodule.span ℂ {x | ∃ (τ : TemperedOmega.{u} M) (s : RealTorus Λ), x = traceVector e τ s ∧
    ∀ v : τ.π, (∀ h : H.toSubgroup, τ.π.representation h.val v = v) → v = 0}

/-- A virtual family uses normalized twisted induction from a rational Levi.
The monomial with exponent `y` compensates for the image of its origin. -/
structure OrbitSource (O : InducedOrbit.{v,0,0} Λ (traceSpan.{u} M e)) where
  N : SourceSpace F
  character : AdmissibleCharacter N
  Q : SourceLevi M N
  d : Weighted.HeightImage N.α ≃+ O.lattice
  projection : O.q = projectLinear Q d e
  y : O.lattice
  offset : O.q y = e ((Weighted.twistedHeight M.α).height Q.L.z)
  n : ℕ
  τ : Fin n → TemperedOmega.{u} N
  c : Fin n → ℂ
  action : ∀ i, InducedAction O.lattice (rationalPoints M.G) (sections Q d (τ i) 0)
  induces : ∀ i, ∃ R, SameRestriction Q d (τ i) R ∧ Induces Q d (τ i) R (action i)
  formula : ∀ ν, (O.induce ν).val = phase y ν • ∑ i, c i •
    BaseChange.twistedDistribution M.D.dg ((action i).ρ ν) ((action i).admissible ν)
      ((action i).origin ν)

/-- A separating collection of inducing orbits with finite support at every
level, and the uniform image assertion for the trace transform. -/
structure TraceOrbits where
  T : Type
  orbit : T → InducedOrbit.{v,0,0} Λ (traceSpan.{u} M e)
  source : ∀ j, OrbitSource e (orbit j)
  spans : Submodule.span ℂ {x | ∃ j ν, x = (orbit j).induce ν} = ⊤
  finite : ∀ H : CompactOpenSubgroup (rationalPoints M.G), ∃ A : Finset T,
    ∀ j ∉ A, ∀ ν, (orbit j).induce ν ∈ withoutFixed e H
  image : ∀ H : CompactOpenSubgroup (rationalPoints M.G),
    ∃ U : CompactOpenSubgroup (rationalPoints M.G), ∀ a : traceSpan.{u} M e →ₗ[ℂ] ℂ,
      (∀ x ∈ withoutFixed e H, a x = 0) → (∀ j, (orbit j).Polynomial a) →
      ∃ f : SchwartzBruhat (rationalPoints M.G), IsBiInvariant U.toSubgroup f ∧
        ∀ x, x.val f = a x

/-- Rational twisted Paley–Wiener in virtual trace coordinates, with the
action of twists compatible with normalized induction. -/
def TraceOrbitsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F)
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : Weighted.HeightImage M.α ≃+ Λ), FullLattice Λ → AdmissibleCharacter M →
    Nonempty (TraceOrbits.{u,v} e) ∧
    (∃! T : RealTorus Λ → Module.End ℂ (traceSpan.{u} M e),
      ∀ s τ t, T s (traceVector e τ t) = traceVector e τ (t + s)) ∧
    ∀ T : RealTorus Λ → Module.End ℂ (traceSpan.{u} M e),
      (∀ s τ t, T s (traceVector e τ t) = traceVector e τ (t + s)) →
      ∀ (O : InducedOrbit.{v,0,0} Λ (traceSpan.{u} M e)), OrbitSource e O →
      ∀ ν s, T s (O.induce ν) = O.induce (ν + O.pull s)

#check TraceOrbitsStatement

end Langlands.Stabilization.Local.WeightedPadic
