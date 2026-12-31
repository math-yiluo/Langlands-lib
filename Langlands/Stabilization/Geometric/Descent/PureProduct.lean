import Langlands.Stabilization.Geometric.Descent.PureParameters
import Langlands.Stabilization.Geometric.DerivedImageRealPlacesProof
import Langlands.Endoscopy.Global.KGroupLevels
import Langlands.Endoscopy.Global.GlobalKGroupExistence

/-! # A global product of pure families with prescribed closure maps -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.MW
open Langlands.Endoscopy.Global Langlands.Stabilization
open scoped ValuativeRel CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.PureFamily

variable {F : Type} [Field F] [NumberField F] {A : Component F}
  {c : ∀ v : Place F, ClosureMap F (AtPlace F v)} {J : Place F → Type}
  (T : TupleSystem A c J)
  (L : ∀ i, PureChart A (T.globalReps.p i))
  (M : ∀ v j, PureChart (At A v) ((T.localReps v).p j))

namespace TupleSystem

/-- A choice of chart changes at every index with the finite level comparison
needed for the restricted product. -/
structure Comparisons where
  atPlace : ∀ (v : Place F) (i : ∀ w, J w), Adjusted (c v) (L i) (M v (i v))
  levels : ∀ i, ∀ᶠ v : FinitePlace F in cofinite,
    HEq (atPlace (.inr v) i).loc.level (atPlace (.inr v) T.globalReps.base).loc.level

variable (hd : LocalAlgebraicPointDensityStatement)
  (hf : ∀ v, Subsingleton (J (.inr v)))
  (hL : ∀ i, IsIso (L i).B.π) (hM : ∀ v j, IsIso (M v j).B.π)

private theorem compare_index (v : FinitePlace F) (i : ∀ w, J w)
    {j k : J (.inr v)} (e : j = k)
    (a : Adjusted (c (.inr v)) (L i) (M (.inr v) j))
    (b : Adjusted (c (.inr v)) (L T.globalReps.base) (M (.inr v) k)) (hb : b.change = 1)
    (h : ∀ m : ComponentLocalization (L T.globalReps.base).B (M (.inr v) j).B,
      Compares (c (.inr v)) (L T.globalReps.base) (M (.inr v) j) m → a.loc.level = m.level) :
    HEq a.loc.level b.loc.level := by
  subst k
  exact heq_of_eq (h b.loc (b.compares_original hb))

include hd hf hL hM in
/-- Choose all changes for one global chart at once at finite places.
The reference chart needs no change. -/
private theorem finite_comparisons :
    ∃ a : ∀ (v : FinitePlace F) (i : ∀ w, J w), Adjusted (c (.inr v)) (L i) (M (.inr v) (i (.inr v))),
      ∀ i, ∀ᶠ v : FinitePlace F in cofinite,
        HEq (a v i).loc.level (a v T.globalReps.base).loc.level := by
  classical
  let i₀ := T.globalReps.base
  have hr (v : FinitePlace F) (j : J (.inr v)) :
      Matches (c (.inr v)) (T.globalReps.p i₀) ((T.localReps (.inr v)).p j) := by
    have h := T.restricts (.inr v) j
    rw [T.finite_section c v (hf v) j] at h
    exact h
  have hq (i : ∀ w, J w) (v : FinitePlace F) :
      Related (c (.inr v)) (T.globalReps.p i) (T.globalReps.p i₀) := by
    have h := T.related (.inr v) i
    rw [T.finite_section c v (hf v) _] at h
    exact h
  choose b hb using fun v : FinitePlace F => Adjusted.of_matches (c (.inr v)) (L i₀)
    (M (.inr v) (i₀ (.inr v))) (hL i₀) (hM _ _) (hr v _)
  choose a ha using fun i : ∀ w, J w => finite_adjusted hd (fun v => c (.inr v))
    (L i) (L i₀) (fun v => M (.inr v) (i (.inr v))) (T.globalReps.cocycle i)
    (T.globalReps.cocycle i₀) (hL i) (fun v => hM _ _) (hq i) (fun v => hr v _)
  have he (i : ∀ w, J w) : ∀ᶠ v : FinitePlace F in cofinite,
      HEq (a i v).loc.level (b v).loc.level := by
    filter_upwards [ha i] with v hv
    exact compare_index T L M v i ((hf v).elim _ _) (a i v) (b v) (hb v) hv
  refine ⟨fun v i => a i v, fun i => ?_⟩
  filter_upwards [he i, he i₀] with v hi h₀
  exact hi.trans h₀.symm

include hd hf hL hM in
theorem comparisons : Nonempty (Comparisons T L M) := by
  classical
  obtain ⟨a, ha⟩ := finite_comparisons T L M hd hf hL hM
  have h (w : NumberField.InfinitePlace F) (i : ∀ v, J v) :
      Nonempty (Adjusted (c (.inl w)) (L i) (M (.inl w) (i (.inl w)))) :=
    exists_adjusted hd (.inl w) (c _) (L i) (L (T.sectionIndex (.inl w) (i (.inl w))))
      (M _ _) (T.globalReps.cocycle i) (T.globalReps.cocycle _) (hL _) (hM _ _)
      (T.related _ _) (T.restricts _ _)
  exact ⟨⟨fun v => match v with
    | .inl w => fun i => Classical.choice (h w i)
    | .inr v => a v, ha⟩⟩

variable [∀ v, Finite (J v)] [Finite (∀ v, J v)]

/-- Use coordinate projections on the index sets. The comparison maps certify
compatibility with the full frames. -/
def Comparisons.localize (a : Comparisons T L M) (hA : IsDerivedSubgroup (A.π ≫ A.d))
    (v : Place F) : Localization (T.globalReps.family L).toMultipleGroup
      ((T.localReps v).family (M v)).toMultipleGroup :=
  localization (c v) hA T.globalReps (T.localReps v) L (M v) (fun i => i v)
    (fun i => (a.atPlace v i).change) (fun i => (a.atPlace v i).matchesLocal)
    (fun i => (a.atPlace v i).loc) (fun i => (a.atPlace v i).compares)

end TupleSystem

/-- Construction from the two local inputs of algebraic approximation
and existence of reductive integral models for unramified groups. -/
theorem global_of_local_inputs (hd : LocalAlgebraicPointDensityStatement)
    (models : ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] (G : GroupScheme (Spec (CommRingCat.of K))),
        Conventions.groupUnramified G → ∃ M : IntegralModel ↥𝒪[K] K G, IsReductive M.group) :
    GlobalKGroupExistenceStatement := by
  intro F _ _ U hU _ hD c
  obtain ⟨D, d, hd', hD⟩ := hD
  let A := component hU hd' hD
  have hA : IsDerivedSubgroup (A.π ≫ A.d) := by
    change IsDerivedSubgroup (𝟙 D ≫ d)
    rwa [Category.id_comp]
  have hπ : IsIso A.π := by change IsIso (𝟙 D); infer_instance
  let J := fun v => Classes (At A v)
  have hf : ∀ v, Subsingleton (J (.inr v)) := finitePlace_subsingleton A
  let : ∀ v, Finite (J v) := finite_classes A
  let : Finite (∀ v, J v) := finite_tuples hf
  obtain ⟨T⟩ := exists_tuples c derivedImageRealPlaces hA
  obtain ⟨L, h₀, hL⟩ := T.globalReps.charts hA hπ
  have hπv (v : Place F) : IsIso (At A v).π := by
    change IsIso ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map A.π)
    infer_instance
  choose M hM using fun v => (T.localReps v).charts (change_derived hA) (hπv v)
  obtain ⟨a⟩ := T.comparisons L M hd hf hL (fun v => (hM v).2)
  exact KGroupAssembly.exists_of_localizations (T.globalReps.family L)
    (fun v => (T.localReps v).family (M v)) (a.localize T L M hA)
    (Function.bijective_id) hf T.globalReps.base a.levels models U
    (congrArg Component.G h₀) hL c (fun _ => rfl)

end Langlands.Stabilization.Geometric.Descent.PureFamily
