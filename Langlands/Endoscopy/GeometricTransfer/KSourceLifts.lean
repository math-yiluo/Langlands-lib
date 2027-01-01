import Langlands.Endoscopy.GeometricTransfer.KSourceGluing
import Langlands.Endoscopy.GeometricTransfer.KSourceTerms

/-! # Lifting a degree of the real source filtration -/

noncomputable section
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer KDiagram KOrbital
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

namespace KOrbital
variable {K J : MW.KSpace} {C : Data K} (B : Data J)

/-- Density on the regular locus of each real component separately. -/
def DenseColumns (s : Set (Column J)) : Prop :=
  ∀ j,
    letI := (B j).affine
    letI := (B j).finiteType
    Dense {p | (⟨j, p⟩ : Column J) ∈ s}

theorem eq_of_dense (hz : ClosedZeros B) {s : Set (Column J)} (hd : DenseColumns B s)
    {x y : I B} (h : ∀ p ∈ s, (invariant B).tests.eval p x = (invariant B).tests.eval p y) :
    x = y := by
  obtain ⟨f, rfl⟩ := (invariant B).proj_surjective x
  obtain ⟨g, rfl⟩ := (invariant B).proj_surjective y
  change (invariant B).tests.classOf f = (invariant B).tests.classOf g
  rw [← LinearMap.sub_mem_ker_iff, (invariant B).tests.ker_classOf]
  apply (Submodule.mem_iInf _).mpr
  rintro ⟨j, p⟩
  let _ := (B j).affine
  let _ := (B j).finiteType
  have he : {q | (⟨j, q⟩ : Column J) ∈ s} ⊆
      {q | (B j).orbital.tests.orbital q (f j - g j) = 0} := by
    intro q hq
    change (B j).orbital.tests.orbital q (f j - g j) = 0
    rw [map_sub, sub_eq_zero]
    exact h ⟨j, q⟩ hq
  exact closure_minimal he (hz j _) (hd j p)

variable {B}
theorem Terms.DenseCommon.columns {T : Terms C B} (h : T.DenseCommon) :
    DenseColumns B T.regular := by
  intro j
  let _ := (B j).affine
  let _ := (B j).finiteType
  apply (h j).mono
  rintro p ⟨q, hq⟩
  exact ⟨_, q, hq, rfl⟩

end KOrbital

namespace KDiagram
variable {K : MW.KSpace} {C : Data K} (Z : KDiagram C)

/-- Integral and regular comparison data for all proper source Levis, including
those with no occurrence among the stable targets. -/
structure SourceRows where
  orbit : Transfer.Archimedean.ParabolicOrbitStatement.{0}
  T : ∀ p, Terms C (Z.components p)
  dense : ∀ p, (T p).DenseCommon
  closed : ∀ p, ClosedZeros (Z.components p)
  realizes : ∀ p, (T p).Realizes (Z.constant p)

namespace SourceRows
variable {Z} (D : Z.SourceRows) (G : Layers Z.diagram)

/-- A Levi column and a choice of ambient realization of that column. -/
abbrev Pair (p : Z.Proper) := {z : Column K × Column (Z.levi p) // (D.T p).Pairs z.1 z.2}

theorem eval (p : Z.Proper) (z : D.Pair p) (x : I C) :
    (KOrbital.invariant (Z.components p)).tests.eval z.val.2 (Z.constant p x) =
      (KOrbital.invariant C).tests.eval z.val.1 x := z.property.eval D.orbit (D.realizes p) x

theorem constant_eq (p : Z.Proper) {x : I C} {a : I (Z.components p)}
    (h : ∀ z : D.Pair p, (KOrbital.invariant C).tests.eval z.val.1 x =
      (KOrbital.invariant (Z.components p)).tests.eval z.val.2 a) : Z.constant p x = a := by
  apply KOrbital.eq_of_dense _ (D.closed p) (D.dense p).columns
  rintro q ⟨u, hu⟩
  exact (D.eval p ⟨(u, q), hu⟩ x).trans (h ⟨(u, q), hu⟩)

/-- Higher Levis and the other representatives in the same degree. -/
def off (p : Z.Proper) : Set Z.Proper :=
  {r | G.degree p < G.degree r ∨ r ∈ G.reps ∧ G.degree r = G.degree p ∧ r ≠ p}

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (τ : SmoothInvariant C P)

/-- Local prescription for a single cuspidal piece. Parameter compatibility
is required only on common regular columns. -/
def Germs : Prop :=
  ∀ p ∈ G.reps, (∃ σ : SmoothInvariant (Z.components p) P,
    ∀ z : D.Pair p, τ.index z.val.1 = σ.index z.val.2) ∧
    ∀ a : G.cusp p, ∀ t : P, ∃ U ∈ 𝓝 t, ∃ x : I C,
      (∀ z : D.Pair p, τ.index z.val.1 ∈ U → (KOrbital.invariant C).tests.eval z.val.1 x =
        (KOrbital.invariant (Z.components p)).tests.eval z.val.2 a.val) ∧
      ∀ r ∈ off G p, ∀ z : D.Pair r, τ.index z.val.1 ∈ U →
        (KOrbital.invariant C).tests.eval z.val.1 x = 0

variable {D G τ} [FiniteDimensional ℝ P]

theorem Germs.liftOne (H : D.Germs G τ) (p : Z.Proper) (hp : p ∈ G.reps) (a : G.cusp p) :
    ∃ x : I C, Z.constant p x = a.val ∧ ∀ r ∈ off G p, Z.constant r x = 0 := by
  obtain ⟨⟨σ, he⟩, localSol⟩ := H p hp
  let J := D.Pair p ⊕ (Σ r : off G p, D.Pair r.val)
  let q : J → Column K := Sum.elim (fun z => z.val.1) (fun u => u.2.val.1)
  let b : J → ℂ := Sum.elim (fun z => (KOrbital.invariant (Z.components p)).tests.eval z.val.2 a.val)
    (fun _ => 0)
  have bound : ∃ s : Set P, IsCompact s ∧ ∀ i, b i ≠ 0 → τ.index (q i) ∈ s := by
    obtain ⟨s, hs, hb⟩ := σ.bound a.val
    refine ⟨s, hs, ?_⟩
    rintro (z | z) hn
    · exact (he z).symm ▸ hb z.val.2 hn
    · exact (hn rfl).elim
  obtain ⟨x, hx⟩ := τ.glue q b bound (by
    intro t
    obtain ⟨U, hu, y, hy, hz⟩ := localSol a t
    refine ⟨U, hu, y, ?_⟩
    rintro (z | ⟨r, z⟩)
    · exact hy z
    · exact hz r.val r.property z)
  refine ⟨x, D.constant_eq p (fun z => hx (.inl z)), fun r hr => D.constant_eq r ?_⟩
  intro z
  rw [map_zero]
  exact hx (.inr ⟨⟨r, hr⟩, z⟩)

/-- Assemble all representatives at a fixed degree by finite summation. -/
theorem Germs.lift (H : D.Germs G τ) (hf : G.reps.Finite) (n : ℕ)
    (a : ∀ p : G.AtDegree n, G.cusp p.val) :
    ∃ x : I C, G.sourceBelow (n+1) x ∧ ∀ p : G.AtDegree n, Z.constant p.val x = (a p).val := by
  classical
  have : Finite (G.AtDegree n) := (hf.subset (fun _ h => h.1)).to_subtype
  let _ := Fintype.ofFinite (G.AtDegree n)
  choose x hx hz using fun p : G.AtDegree n => H.liftOne p.val p.property.1 (a p)
  refine ⟨∑ p, x p, ?_, ?_⟩
  · intro r hr
    change Z.constant r (∑ p, x p) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun p _ => hz p r (Or.inl (lt_of_eq_of_lt p.property.2 hr))
  · intro p
    rw [map_sum, Finset.sum_eq_single p]
    · exact hx p
    · intro r _ h
      exact hz r p.val (Or.inr ⟨p.property.1, p.property.2.trans r.property.2.symm,
        fun he => h (Subtype.ext he.symm)⟩)
    · simp

end SourceRows
end KDiagram
end Langlands.Endoscopy.GeometricTransfer
