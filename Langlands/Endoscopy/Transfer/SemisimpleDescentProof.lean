import Langlands.Endoscopy.Transfer.SemisimpleDescent
import Langlands.Endoscopy.Transfer.MatchingProof

/-! # Proof of semisimple descent and localization of transfer -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Descent

open Langlands.GroupScheme SimultaneousTransfer QuotientIntegration HarmonicAnalysis
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u v z w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]
  {A : LocalMatching X Y} {C : Parameters A S T} {t : T}

private def stableForm (Y : StableSpace F) (p : Regular Y.φ) : Y.tests.Test →ₗ[ℂ] ℂ :=
  ∑ q ∈ (Y.S.representatives p).reps, integrateForms (Y.S.measures q).ν
    (Y.E.restriction Y.S.χ Y.S.action q (Y.S.projection q)) (Y.s q)

private theorem stableForm_apply (Y : StableSpace F) (p : Regular Y.φ) (g : Y.tests.Test) :
    stableForm Y p g = stable Y p g := by
  rw [stableForm, LinearMap.sum_apply]
  rfl

namespace Chart
variable (D : Chart.{u,v,z,w} C t)

theorem constants (h : D.Relative) : ∃ c : D.I → ℂˣ, D.Absolute c := by
  have each (i : D.I) : ∃ a : ℂˣ, ∀ p (x : D.Rep i p),
      D.upperFactor i p x = (a : ℂ) * D.lowerFactor i p x := by
    by_cases inhabited : ∃ p, Nonempty (D.Rep i p)
    · obtain ⟨p, ⟨x⟩⟩ := inhabited
      obtain ⟨ha,hb,cross⟩ := h i p x
      refine ⟨Units.mk0 _ (div_ne_zero ha hb), fun r y => ?_⟩
      change _ = D.upperFactor i p x / D.lowerFactor i p x * _
      rw [div_mul_eq_mul_div]
      exact ((div_eq_iff hb).mpr (cross r y)).symm
    · exact ⟨1, fun p x => (inhabited ⟨p, ⟨x⟩⟩).elim⟩
  choose c hc using each
  exact ⟨c, hc⟩

theorem expansion {c : D.I → ℂˣ} (hc : D.Absolute c)
    (f : X.tests.Test) (h : ∀ i, (D.M i).tests.Test) (r : D.Restricts f h) :
    ∀ᶠ p in D.filter, transferSum X.D (rawFactor A.A) p.val.val (D.reps p) f =
      (D.weight p : ℂ) * ∑ i, (c i : ℂ) * sum (D.lower i) (D.row i p) (h i) := by
  classical
  filter_upwards [r] with p hp
  let term (y : ↥(D.reps p).reps) := rawFactor A.A p.val.val y.val * sourceOrbital X.D y.val f
  have he : transferSum X.D (rawFactor A.A) p.val.val (D.reps p) f =
      ∑ i, ∑ x : D.Rep i p, term (D.classes p ⟨i,x⟩) := by
    calc
      _ = ∑ y, term y := (Finset.sum_attach (D.reps p).reps
        (fun y => rawFactor A.A p.val.val y * sourceOrbital X.D y f)).symm
      _ = ∑ z, term (D.classes p z) := (Equiv.sum_comp (D.classes p) term).symm
      _ = _ := Fintype.sum_sigma _
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold sum transferSum
  rw [← Finset.sum_attach ((D.lower i).reps (D.row i p)).reps, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change D.upperFactor i p x * sourceOrbital X.D (D.classes p ⟨i,x⟩).val f = _
  rw [hc i p x, hp i x, lowerFactor]
  change (c i : ℂ) * ((D.weight p : ℂ) * rawFactor (D.lower i).A (D.q p) x.val) *
    sourceOrbital (D.M i).D x.val (h i) = (D.weight p : ℂ) * ((c i : ℂ) *
      (rawFactor (D.lower i).A (D.q p) x.val * sourceOrbital (D.M i).D x.val (h i)))
  ring

private theorem ambient {P : Rows A → Prop}
    (h : ∀ᶠ p in D.filter, P p.val) : ∀ᶠ p in C.near t, P p := by
  filter_upwards [eventually_comap.mp h, D.large] with p hp hu
  exact hp ⟨p,hu⟩ rfl

theorem localSum (data : D.LocalData) (f : X.tests.Test) :
    ∃ g : Y.tests.Test, ∀ᶠ p in D.filter,
      stable Y p.val.val g = transferSum X.D (rawFactor A.A) p.val.val (D.reps p) f := by
  obtain ⟨rel, source, lift, localSol⟩ := data
  obtain ⟨c, hc⟩ := D.constants rel
  obtain ⟨h, hh⟩ := source f
  choose k hk using fun i => localSol i (h i)
  obtain ⟨g, hg⟩ := lift (∑ i, (c i : ℂ) • k i)
  have eq : ∀ᶠ p in D.filter, ∀ i,
      stable D.V (D.q p) (k i) = sum (D.lower i) (D.row i p) (h i) := by
    refine eventually_all.mpr fun i => ?_
    have tends : Tendsto (D.row i) D.filter
        (comap (fun r : Rows (D.lower i) => r.val.val) (𝓝 1)) :=
      tendsto_comap_iff.mpr D.specializes
    exact tends.eventually (hk i)
  refine ⟨g, ?_⟩
  filter_upwards [hg, eq, D.expansion hc f h hh] with p hp he hd
  rw [hp, hd, ← stableForm_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, stableForm_apply, he i, smul_eq_mul]

end Chart

private theorem compactSupport (C : Parameters A S T) (f : X.tests.Test) :
    ∃ K : Set T, IsCompact K ∧ ∀ p : Rows A, A.rows.row p f ≠ 0 → C.label p ∈ K := by
  obtain ⟨K, hK, bound⟩ := C.source.support X.d (X.tests.classOf f)
  refine ⟨C.norm ⁻¹' K, C.compact K hK, ?_⟩
  intro p hp
  by_contra hn
  apply hp
  apply A.row_zero
  intro i hi
  by_contra he
  apply hn
  change C.norm (C.target.value (Y.E.project p.val.val)) ∈ K
  rw [C.compatible p i hi]
  exact bound i he

private theorem glue [ZeroDimensionalSpace T] (C : Parameters A S T)
    (germs : ∀ t, ∀ f : X.tests.Test, ∃ g : Y.tests.Test,
      ∀ᶠ p in C.near t, Y.tests.orbital p.val g = A.rows.row p f) : A.rows.ExistsMatches := by
  intro f
  refine glueEvaluations C.label (fun p => Y.tests.orbital p.val)
    (fun {_} h g => C.target.cut (S := Y.S) h g) ?_ (fun p => A.rows.row p f)
    (compactSupport C f) ?_
  · intro U h g p dec
    let _ : Decidable (C.target.value (Y.E.project p.val.val) ∈ U) := dec
    exact C.target.orbital Y.s h g p.val
  · intro t
    obtain ⟨g, hg⟩ := germs t f
    obtain ⟨U, hU, ho, ht⟩ := eventually_nhds_iff.mp (eventually_comap.mp hg)
    exact ⟨U, ht, ho, g, fun p hp => hU (C.label p) hp p rfl⟩

theorem descentOfMatching (conversion : MatchingStatement.{u}) :
    SemisimpleDescentStatement.{u,v,z,w} := by
  intro F _ _ _ _ _ X Y A S T _ _ C
  have eqs := (conversion X.G Y.H Y.J X.α Y.θ Y.φ A.N X.D Y.E Y.S A.A
    A.measures).2.2 X.d Y.s (fun p => NormData.consistent (A.reps p))
  have germs (t : T) (D : Chart.{u,v,z,w} C t) (data : D.LocalData) (f : X.tests.Test) :
      ∃ g : Y.tests.Test, ∀ᶠ p in C.near t, Y.tests.orbital p.val g = A.rows.row p f := by
    obtain ⟨g, hg⟩ := D.localSum data f
    refine ⟨g, D.ambient ?_⟩
    filter_upwards [hg] with p hp
    obtain ⟨left, right⟩ := eqs.1 p.val (D.reps p) (Y.S.representatives p.val.val) f g
    exact left.trans ((congrArg (fun a => sqrtDiscriminant Y.θ (Y.E.project p.val.val.val) * a)
      hp).trans right.symm)
  refine ⟨?_, germs, ?_⟩
  · intro t D h
    obtain ⟨c, hc⟩ := D.constants h
    exact ⟨c, hc, D.expansion hc⟩
  · intro zeroDim cover
    apply eqs.2.2.mpr
    apply glue C
    intro t f
    rcases cover t with empty | ⟨D, data⟩
    · refine ⟨0, empty.mono fun p hp => ?_⟩
      exact (map_zero (Y.tests.orbital p.val)).trans
        (A.row_zero p f (fun i hi => (Set.notMem_empty i.val (hp ▸ hi)).elim)).symm
    · exact germs t D data f

/-- The semisimple descent formula, local transfer near each chart and global transfer
under the chart and compactness hypotheses. -/
theorem semisimpleDescent : SemisimpleDescentStatement.{u,v,z,w} :=
  descentOfMatching matching

end Langlands.Endoscopy.Transfer.Descent
