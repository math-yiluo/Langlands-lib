import Langlands.Stabilization.Global.HeckeConnectedProof
import Langlands.Stabilization.Global.HeckeComponentProof
import Langlands.Stabilization.Global.HeckeProperProof
import Langlands.Stabilization.Global.HeckeComparisonProof
import Langlands.Stabilization.Global.HeckeCorollaryProof
import Langlands.Stabilization.Global.HeckeLevelsProof
import Langlands.Stabilization.Global.HeckeDescentProof
import Langlands.Stabilization.Global.HeckeTermProof
import Langlands.Stabilization.Global.HeckeSumProof
import Langlands.Stabilization.Ordinary.Spectral.LevelElimination

/-! # Ordinary comparison from covers of the discrete levels -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2400000

open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction DiscreteDomain DiscreteCoverage AdelicDiscrete

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe w u v y z

namespace HeckeDiagram
variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{w,u} F Idx}
  (D : HeckeDiagram A) {P : Diagram.Parameters.{w,u,v} A} (R : P.Radii)

/-- A comparison of the stable rows on the Hecke test space with those
at a finite level of the ordinary discrete system. -/
def ReadsRows (i : Idx) (L : (A.site i).data.Level) (N : Model L) : Prop :=
  ∀ (f : (D.X i).D.space) (a : L.Tests),
    extend L a = (D.C i).extend f → (D.X i).stable f = 0 →
    ∀ δ, N.stableRow δ a = 0

/-- The trace and transfer data at the Hecke levels, with spectral covers
for the ordinary comparison on the proper and ambient groups. -/
structure Covers : Prop where
  admissible : ∀ i, (D.proper i).Admissible
  realizes : ∀ i c, D.Realizes i c
  normalized : ∀ i c, (A.link i c).shift = 0
  trace : ∀ i t, 0 ≤ t → ExpandsAt (D.X i).V ((D.C i).invariant t) (D.R i t)
  spherical : ∀ i, (D.X i).Spherical
  auxiliary : ∃ B : ∀ i, A.Auxiliary i, R.AuxiliaryCovers.{w,u,v,y} B
  quasi : ∀ i (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (t : ℝ), 0 ≤ t →
    ∃ W : Finset (Place F), ∀ L, Refines (A.site i).level L → W ⊆ L.V →
      ∃ N : Model L, R.StableCover.{w,u,v,y} hq t N ∧ D.ReadsRows i L N
  other : ∀ i, ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit → ∀ t : ℝ, 0 ≤ t →
    ∃ W : Finset (Place F), ∀ L, Refines (A.site i).level L → W ⊆ L.V →
      R.DifferenceCover.{w,u,v,y} (i := i) t L

namespace Covers

variable {D R} (h : D.Covers.{w,u,v,y} R)

include h

theorem stable (i : Idx) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ) (ht : 0 ≤ t) : (D.X i).Stable (D.residual i t) := by
  intro f g he
  obtain ⟨B, hb⟩ := h.auxiliary
  obtain ⟨W, hw⟩ := h.quasi i hq t ht
  obtain ⟨L, hL, hW, a, ha, _⟩ := (heckeComponent (D.C i) (f - g)).2.2.2 W
  obtain ⟨N, hc, rows⟩ := hw L hL hW
  have hu : a ∈ N.unstable := by
    rw [N.unstable_eq_rows hc.1, Submodule.mem_iInf]
    exact rows (f - g) a ha (by rw [map_sub, he, sub_self])
  have hz := (hc.vanishes (hb.step.nullThrough (A.rank i))).total ht hu
  change A.residual i t (extend L a) = 0 at hz
  rw [ha] at hz
  exact sub_eq_zero.mp ((map_sub (D.residual i t) f g).symm.trans hz)

theorem inputs : D.Inputs := by
  obtain ⟨B, hb⟩ := h.auxiliary
  exact ⟨h.admissible, h.realizes, h.normalized, h.trace, h.spherical,
    hb.step.lowerNull, h.stable⟩

theorem comparison (i : Idx) (hn : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ) (ht : 0 ≤ t) : Comparison A i t := by
  obtain ⟨B, hb⟩ := h.auxiliary
  obtain ⟨W, hw⟩ := h.other i hn t ht
  refine ⟨W, fun L hL hW a => R.difference_eq_zero i t ht L a ?_⟩
  exact (hw L hL hW).zero (hb.step.nullThrough (A.rank i)) a

theorem levels (i : Idx) (t : ℝ) (ht : 0 ≤ t) :
    ∃ W : Finset (Place F), ∀ L, Refines (A.site i).level L → W ⊆ L.V →
      Nonempty (R.StableLevels (i := i) t L) ∧
      (¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
        ∀ a ν, R.height i ν = t → P.differenceSliceAt i t L a ν = 0) := by
  obtain ⟨B, hb⟩ := h.auxiliary
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · obtain ⟨W, hw⟩ := h.quasi i hq t ht
    refine ⟨W, fun L hL hW => ?_⟩
    obtain ⟨N, hc, _⟩ := hw L hL hW
    exact ⟨⟨hb.levels ht (fun _ => N) (fun _ => hc)⟩, fun hn => (hn hq).elim⟩
  · obtain ⟨W, hw⟩ := h.other i hq t ht
    refine ⟨W, fun L hL hW => ?_⟩
    exact ⟨⟨hb.levels.{w,u,v,y,y} ht (fun hp => (hq hp).elim) (fun hp => (hq hp).elim)⟩,
      fun _ => (hw L hL hW).zero (hb.step.nullThrough (A.rank i))⟩

end Covers

/-- The zero extension is represented above any prescribed set of places.
The ordinary and grouped spectral sums use stable classes on that level. -/
def AtComponent (i : Idx) (t : ℝ) (ht : 0 ≤ t) (f : (D.X i).D.space) : Prop :=
  (D.C i).extend f (D.C i).index = (D.C i).restrict f ∧
  (∀ j, j ≠ (D.C i).index → (D.C i).extend f j = 0) ∧
  (D.C i).OnComponent t f ∧
  ∀ W : Finset (Place F), ∃ L : (A.site i).data.Level, Refines (A.site i).level L ∧
    W ⊆ L.V ∧ ∃ (a : L.Tests) (C : R.StableLevels (i := i) t L),
      extend L a = (D.C i).extend f ∧
      (∀ s, discreteAt (A.site i).data L s a = (D.C i).invariant s f) ∧
      Nonempty (∀ c, (A.link i c).Matching (extend L a)) ∧
      ∀ m : ∀ c, (A.link i c).Matching (extend L a),
        C.value ht a m = A.evaluation i t ((D.C i).extend f) ∧
        HasSum (fun d => ((A.site i).S.iota d : ℂ) * C.value ht a m d)
          ((D.C i).invariant t f) ∧
        ∀ {Λ : Type z} (p : P.Ω i → Λ) (ω : Λ),
          HasSum (fun d => ((A.site i).S.iota d : ℂ) * C.sliceValue ht a m p ω d)
            (P.traceSlice i p ω t ((D.C i).extend f))

theorem Covers.component {D : HeckeDiagram A} {R : P.Radii} (h : D.Covers.{w,u,v,y} R)
    (i : Idx) (Q : D.Principal i) (t : ℝ) (ht : 0 ≤ t) (f : (D.X i).D.space) :
    D.AtComponent.{w,u,v,z} R i t ht f := by
  obtain ⟨h₁, h₂, h₃, hl⟩ := heckeComponent (D.C i) f
  refine ⟨h₁, h₂, (h₃ t).1, fun W => ?_⟩
  obtain ⟨S, hs⟩ := h.levels i t ht
  obtain ⟨L, hL, hw, a, ha, he⟩ := hl (W ∪ S)
  obtain ⟨⟨C⟩, hd⟩ := hs L hL (Finset.subset_union_right.trans hw)
  refine ⟨L, hL, Finset.subset_union_left.trans hw, a, C, ha, he,
    ⟨fun c => ((A.link i c).nonempty_matching _).some⟩, fun m => ?_⟩
  have hz := fun hn => hd hn a
  refine ⟨(C.value_eq ht a m).trans (congrArg (A.evaluation i t) ha), ?_, ?_⟩
  · rw [← he t]
    exact C.hasSum_discreteAt ht a m Q.relevant Q.unit hz
  · intro Λ p ω
    rw [← ha]
    exact C.hasSum_traceSlice ht a m Q.relevant Q.unit hz p ω

end HeckeDiagram

universe k

/-- Connected stabilization on the designated component, with arbitrary
groupings of the spectral slices and specialization along each embedding. -/
def HeckeCoversStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{w,u} F Idx}
    (D : HeckeDiagram A) {P : Diagram.Parameters.{w,u,v} A} (R : P.Radii),
    D.Covers.{w,u,v,y} R →
    D.Inputs ∧ ∀ i (Q : D.Principal i),
      (∀ t (ht : 0 ≤ t), Q.Identity t ∧ ∀ f, D.AtComponent.{w,u,v,z} R i t ht f) ∧
      Q.system.Stabilizes (D.C i).invariant (D.R i) Q.forms ∧
      ∀ {E : Type} [Field E] [NumberField E] [Algebra F E]
        {B : CuspidalData.{k}} {n : ℕ} {Z : HeckeStage F} (Φ : HeckeParameter Z E B n),
        ∃ W R' W', Q.system.Expansions (D.C i).invariant (D.R i) Q.forms W R' W' ∧
          ∀ ξ : HeckeTransfer (D.X i).U (D.X i).D Z.U Z.D,
            Q.system.Specializes Φ ξ.transfer.val W W'

end Langlands.Stabilization.Global
