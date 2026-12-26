import Langlands.Endoscopy.Transfer.CentralizerTransfer

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Centralizer

open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis Langlands.Endoscopy.Transfer.Descent
open scoped SimultaneousTransfer.PointInstances Weighted.RationalLie LieKernel.Instances
universe z w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

private theorem compose (ordinary : LieTrace.OrdinaryImplicationStatement.{0})
    (nonstandard : LieTrace.NonstandardImplicationStatement)
    {I : Type} (B : Branch F I) (f : SchwartzBruhat (Weighted.RationalLie.Space B.O.G)) :
    B.O.matching f ∈ Submodule.span ℂ {r | ∃ b k, r = B.W.pull b * B.N.first k} := by
  obtain ⟨g, hg⟩ := (ordinary B.O.C B.O.D B.O.P B.O.R B.O.Q B.O.geometry B.O.measures
    B.O.comparison).2.2 f
  have e : B.O.matching f = B.O.stable g := by
    funext i
    exact (hg (B.O.y i) (B.O.regular i)).2.2 (B.O.source i) (B.O.target i)
  rw [e]
  refine (Submodule.span_mono ?_) (B.split g)
  rintro r ⟨b, k, rfl⟩
  obtain ⟨l, hl⟩ := (nonstandard B.N.T B.N.P B.N.Q B.N.measures B.N.comparison).2.2.2 k
  have h : B.N.first l = B.N.second k := by
    funext i
    exact (hl (B.N.x i) (B.N.regular i) (B.N.rationalLeft i)
      (B.N.rationalRight i)).2.2 (B.N.left i) (B.N.right i)
  exact ⟨b, l, by rw [h]⟩

variable {X : SourceSpace F} {Y : StableSpace F} {S : Type w} {T : Type z}
  [TopologicalSpace S] [TopologicalSpace T] {A : LocalMatching X Y}

private def germs (C : Parameters A S T) (t : T) (U : Set (Rows A)) : Submodule ℂ (U → ℂ) where
  carrier := {r | ∃ g : Y.tests.Test, ∀ᶠ i in comap (fun i : U => i.val) (C.near t),
    Y.tests.orbital i.val.val g = r i}
  zero_mem' := by
    refine ⟨0, Eventually.of_forall fun i => ?_⟩
    exact map_zero _
  add_mem' := by
    rintro r s ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨g + h, ?_⟩
    filter_upwards [hg, hh] with i hi hj
    rw [map_add, hi, hj, Pi.add_apply]
  smul_mem' := by
    rintro a r ⟨g, hg⟩
    refine ⟨a • g, ?_⟩
    filter_upwards [hg] with i hi
    rw [map_smul, hi, Pi.smul_apply]

private theorem realize (ordinary : LieTrace.OrdinaryImplicationStatement.{0})
    (nonstandard : LieTrace.NonstandardImplicationStatement)
    (C : Parameters A S T) (t : T) (U : Set (Rows A)) (hu : U ∈ C.near t)
    (f : X.tests.Test) (hf : Expands C t U f) :
    ∃ g : Y.tests.Test, ∀ᶠ p in C.near t, Y.tests.orbital p.val g = A.rows.row p f := by
  have h : (fun i : U => A.rows.row i.val f) ∈ germs C t U := by
    refine (Submodule.span_le.mpr ?_) hf
    rintro r ⟨B, lift, a, h, rfl⟩
    let L : (U → ℂ) →ₗ[ℂ] (U → ℂ) := LinearMap.mul ℂ _ (B.Z.pull a)
    suffices B.O.matching h ∈ (germs C t U).comap L from this
    refine (Submodule.span_le.mpr ?_) (compose ordinary nonstandard B h)
    rintro r ⟨b, k, rfl⟩
    obtain ⟨g, hg⟩ := lift a b k
    refine ⟨g, ?_⟩
    filter_upwards [hg] with i hi
    change Y.tests.orbital i.val.val g = B.Z.pull a i * (B.W.pull b i * B.N.first k i)
    rw [hi, mul_assoc]
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  filter_upwards [eventually_comap.mp hg, hu] with p hp hpu
  exact hp ⟨p,hpu⟩ rfl

omit [CharZero F]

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

theorem centralizerTransfer : CentralizerTransferStatement.{z,w} := by
  intro matching ordinary nonstandard F _ _ _ _ _
  refine ⟨fun B f => compose ordinary nonstandard B f, ?_⟩
  intro X Y A S T _ _ C
  refine ⟨realize ordinary nonstandard C, ?_⟩
  intro zeroDim cover
  have eqs := (matching X.G Y.H Y.J X.α Y.θ Y.φ A.N X.D Y.E Y.S A.A
    A.measures).2.2 X.d Y.s (fun p => NormData.consistent (A.reps p))
  apply eqs.2.2.mpr
  apply glue C
  intro t f
  obtain ⟨U, hu, hf⟩ := cover t f
  exact realize ordinary nonstandard C t U hu f hf

end Langlands.Endoscopy.Transfer.Centralizer
