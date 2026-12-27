import Langlands.Stabilization.Geometric.LeviPlaceTests
import Langlands.Stabilization.Geometric.LeviEpsilonOrbits

/-! # Measured local orbits for the regular epsilon coordinates -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open Langlands.TraceFormula.Ordinary Langlands.HarmonicAnalysis Langlands.HarishChandraSchwartz
open Langlands.Endoscopy.SimultaneousTransfer MeasureTheory
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open scoped Classical CategoryTheory.MonObj

universe u w

namespace Langlands.Stabilization.Geometric

open GeometricTests OrbitalLift
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace

/-- At a finite place convergence on compact tests suffices. -/
structure FinitePlaceOrbit (H : Type u) [Group H] [TopologicalSpace H] where
  y : H
  m : QuotientMeasure y
  integrable : ∀ f : SchwartzBruhat H,
    Integrable (twistedOrbitFunction (MonoidHom.id _) y f) m.ν

theorem FinitePlaceOrbit.integrable_ac {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    {B : Type*} [AddCommGroup B] (t : FinitePlaceOrbit H) (D : HeightChart H B) (φ : D.ac) :
    Integrable (twistedOrbitFunction (MonoidHom.id _) t.y φ.val) t.m.ν := by
  have he : twistedOrbitFunction (MonoidHom.id _) t.y (D.slice (D.height t.y) φ) =
      twistedOrbitFunction (MonoidHom.id _) t.y φ.val := by
    funext q
    refine Quotient.inductionOn q fun g => ?_
    change point (D.height t.y) (D.height (g⁻¹ * t.y * g)) * φ.val (g⁻¹ * t.y * g) =
      φ.val (g⁻¹ * t.y * g)
    rw [HeightChart.height_conj D]
    simp [point]
  rw [← he]
  exact t.integrable _

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character} {K : ArchCompact W V}

private local instance (v : FinitePlace F) : ValuativeRel (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance (v : FinitePlace F) : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).localField

attribute [local instance] RationalTest.component_group RationalTest.component_hausdorff
  RationalTest.component_locallyCompact RationalTest.component_disconnected

/-- Indexed orbits with quotient measures at all the places. -/
structure LeviMeasuredPlaces (ζ : W.Character) (K : ArchCompact W V) where
  unitary : ζ.IsUnitary
  frame : V → HaarFrame.{u}
  arch : ∀ a : InfinitePlace F, Sum.inl a ∈ V → Type w
  orbit : ∀ a ha, arch a ha → FactorOrbit ζ K ⟨.inl a, ha⟩
  indices : ∀ v : FinitePlace F, Sum.inr v ∈ V → (M.localGroup (.inr v)).Index → Type w
  finite : ∀ v hv j, indices v hv j →
    FinitePlaceOrbit ((M.localGroup (.inr v)).component j).points

namespace LeviMeasuredPlaces

variable (D : LeviMeasuredPlaces.{u,w} ζ K)

def places : LeviPlaceTests.{u,w} ζ K where
  unitary := D.unitary
  frame := D.frame
  arch := D.arch
  orbit := D.orbit
  indices := D.indices
  chart v hv j := orbitChart _ (D.frame ⟨.inr v, hv⟩)
    (fun t => (D.finite v hv j t).y) (fun t => (D.finite v hv j t).m)
    (fun t => (D.finite v hv j t).integrable)

structure Argument (M : GlobalKGroup F) (p : Place F) where
  j : (M.localGroup p).Index
  y : ((M.localGroup p).component j).points
  m : QuotientMeasure y

def argument : ∀ i : V, (D.places.tests i).Index → Argument M i.val
  | ⟨.inl a, ha⟩, q =>
    let t := D.orbit a ha q
    ⟨t.j, t.x, t.m⟩
  | ⟨.inr v, hv⟩, ⟨j,q⟩ =>
    let t := D.finite v hv j q
    ⟨j, t.y, t.m⟩

theorem local_value (i : V) (q : (D.places.tests i).Index) (g : (D.places.tests i).Test) :
    let t := D.argument i q
    let f := fun y => D.places.embed i g ⟨t.j, y⟩
    Integrable (twistedOrbitFunction (MonoidHom.id _) t.y f) t.m.ν ∧
      orbitalIntegral t.y t.m.ν f = (D.places.tests i).orbital q g := by
  rcases i with ⟨a | v, h⟩
  · exact ⟨(D.orbit a h q).integrable g, rfl⟩
  rcases q with ⟨j,t⟩
  refine ⟨(D.finite v h j t).integrable_ac
    ((M.localGroup (.inr v)).component j).padicChart (g j).val, ?_⟩
  exact (orbitChart_almost ((M.localGroup (.inr v)).component j).padicChart
    (D.frame ⟨.inr v, h⟩) (fun a => (D.finite v h j a).y)
    (fun a => (D.finite v h j a).m) (fun a => (D.finite v h j a).integrable) t (g j).val).symm

variable (q : ∀ i, (D.places.tests i).Index)

def components : M.Indices V := fun i => (D.argument i (q i)).j

def tuple : M.ComponentPoints V (D.components q) := fun i => (D.argument i (q i)).y

variable (hq : D.tuple q ∈ W.domain V (D.components q))

def lift : W.domain V (D.components q) := ⟨D.tuple q, hq⟩

def measures (i : V) : QuotientMeasure ((D.lift q hq).val i) := (D.argument i (q i)).m

theorem row : LeviEpsilon.OrbitalRow D.places.tests D.places.embed
    (fun i => regularValues (D.places.tests i)) q (D.lift q hq) (D.measures q hq) (fun _ => 1) where
  integrable i g := (D.local_value i (q i) g).1
  value i g := by
    rw [Units.val_one, one_mul]
    exact (D.local_value i (q i) g).2

variable {G : GlobalKGroup F} (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

/-- The regular coordinate is the raw orbital integral of the restriction
for every tuple satisfying the central height condition. -/
theorem integral (f : D.places.functions l s) :
    let t := D.lift q hq
    let m := productMeasure hV t (D.measures q hq)
    let g := fun y : W.domain V (D.components q) => f.val ⟨D.components q, y.val⟩
    Integrable (twistedOrbitFunction (MonoidHom.id _) t g) m.ν ∧
      orbitalIntegral t m.ν g = D.places.regular l s f q := by
  have h := (D.row q hq).integral D.places.faithful s (D.places.special l s)
    D.places.ordinary hV f
  rw [Finset.prod_const_one, Units.val_one, one_mul, LeviEpsilon.distribution_regular] at h
  exact h

theorem invariant {T : GeometricTests ζ V} {B : DistributionBasis ζ V T}
    {c : ζ.OrbitalClass V} {a : ℂˣ}
    (ratio : B.OrbitalRatio c (productMeasure T.arch (D.lift q hq) (D.measures q hq)) a)
    (f : D.places.functions l s) (hf : f.val ∘ forgetHeight W V ∈ T.space) :
    (a : ℂ) * B.invariant (B.orbital c) ⟨_, hf⟩ = D.places.regular l s f q := by
  rw [← ratio.value_eq]
  exact (D.integral q hq l s T.arch f).2

end LeviMeasuredPlaces
end Langlands.Stabilization.Geometric
