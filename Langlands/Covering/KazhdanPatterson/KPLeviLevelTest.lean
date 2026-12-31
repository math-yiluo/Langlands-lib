import Langlands.Covering.KazhdanPatterson.KPLeviInducedTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreUnitFixed

/-! # The image of a cut integral with spherical outside factors -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Filter TraceFormula.RestrictedTensor
open scoped Classical _root_.Topology
attribute [local instance] trivialCoefficientAction

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace RestrictedProductCocycleData
variable {ι : Type} [Nonempty ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)]
  {U : ∀ i, Subgroup (G i)} {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData U A) [∀ i, TopologicalSpace (D.localCocycle i).Extension]

/-- A vector with continuous orbit fixed by all individual lifted levels away
from a set is fixed by their whole adelic product. -/
theorem fixed_liftedLevelAway (S : Set ι) (R : D.cocycle.Extension →* H →L[ℂ] H) (x : H)
    (hc : letI := D.adelicTopology
          Continuous fun g => R g x)
    (h : ∀ i ∉ S, ∀ g ∈ D.liftedLevel i, R (D.localEmbedding i g) x = x) :
    x ∈ fixedSubspace (R.comp (D.liftedLevelAway S).subtype) := by
  let := D.adelicTopology
  intro g
  change R g.val x = x
  obtain ⟨u,hu,hs,he⟩ := D.mem_liftedLevelAway_iff.mp g.property
  rw [← he]
  let L : ∀ i, Set (D.localCocycle i).Extension := fun i => D.liftedLevel i
  let j : (∀ i, L i) → D.RestrictedLocalCovers := RestrictedProduct.structureMap _ L cofinite
  have hj : Continuous j := RestrictedProduct.isEmbedding_structureMap.continuous
  let a (i) : L i := ⟨u i, hu i⟩
  let t (s : Finset ι) (i) : L i := if i ∈ s then a i else ⟨1,(D.liftedLevel i).one_mem⟩
  have ht : Tendsto t atTop (𝓝 a) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop {i}] with s hh
    exact ite_eq_left (hh (Finset.mem_singleton_self i))
  have hf (s : Finset ι) : R (D.coverMap (j (t s))) x = x := by
    induction s using Finset.induction_on with
    | empty =>
      have e : j (t ∅) = 1 := by
        apply RestrictedProduct.ext
        intro i
        change (t ∅ i).val = 1
        simp [t]
      rw [e,map_one,map_one]
      rfl
    | @insert i s hi ih =>
      have e : j (t (insert i s)) = RestrictedProduct.mulSingle D.liftedLevel i (u i) * j (t s) := by
        apply RestrictedProduct.ext
        intro k
        change (t (insert i s) k).val = RestrictedProduct.mulSingle D.liftedLevel i (u i) k * (t s k).val
        by_cases hk : k = i
        · subst k
          simp [t,hi,a]
        · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hk, one_mul]
          simp [t,hk]
      rw [e,map_mul,map_mul,mul_apply_eq_comp,ih]
      change R (D.localEmbedding i (u i)) x = x
      by_cases his : i ∈ S
      · rw [hs i his,map_one,map_one]
        rfl
      exact h i his _ (hu i)
  exact tendsto_nhds_unique ((hc.comp (D.continuous_coverMap.comp hj)).continuousAt.tendsto.comp ht)
    (tendsto_nhds_of_eventually_eq (Eventually.of_forall hf))
end RestrictedProductCocycleData

namespace KPTraceCoverData.AdelicUnitaryAction
open Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open WeilHilbertSymbol (kpRootLevelPlaces)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {r : ℕ}
  {C : KPTraceCoverData hζ (r+1) c} {V : Finset (Global.FinitePlace K)}
  (π : C.AdelicUnitaryAction H)

/-- It suffices to test the lifted levels separately at all omitted places. -/
theorem fixed_outsideLift (V : Finset (Global.FinitePlace K)) (x : H)
    (h : ∀ v : {w // w ∉ V}, ∀ g ∈ C.datum.liftedLevel (.inl v.val),
      π.action (C.datum.localEmbedding (.inl v.val) g) x = x) :
    x ∈ fixedSubspace (π.action.comp (C.outsideLift V).subtype) := by
  let := C.topology
  apply C.datum.fixed_liftedLevelAway (kpRootLevelPlaces V) π.action x (π.continuous x)
  rintro (v|v) hv
  · exact h ⟨v,hv⟩
  · exact (hv trivial).elim

variable [CompleteSpace H] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ]
  (q : C.datum.cocycle.Extension →* G) (t : KPTraceCentralTest Γ) (dg : Measure G)

/-- The operator integrates the central cut in an action through `q` on which
central elements in the rational subgroup act trivially. -/
def HasCutAction (T : H →L[ℂ] H) : Prop :=
  ∃ R : G →* H →L[ℂ] H, π.action = R.comp q ∧ (∀ y, Continuous fun g => R g y) ∧
    (∀ z : Subgroup.center G, z.val ∈ Γ → ∀ y, R z.val y = y) ∧
    ∀ y, T y = ∫ g, t.cut g • R g y ∂dg

variable {π q t dg} [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [t.μ.IsHaarMeasure]
  {T : H →L[ℂ] H} {F : ∀ i, (C.datum.localCocycle i).Extension → ℂ}
  {f : ∀ i : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K i) → ℂ}

/-- The product identity on the full average suffices to control the image of the cut. -/
theorem HasCutAction.fixed (hT : π.HasCutAction q t dg T) (hq : Function.Surjective q)
    (hp : HasKPTestProduct (q.comp C.datum.coverMap) t.full F) (hu : C.HasOutsideUnits V f F)
    (y : H) : T y ∈ fixedSubspace (π.action.comp (C.outsideLift V).subtype) := by
  obtain ⟨R,he,hc,hΓ,ht⟩ := hT
  apply π.fixed_outsideLift V
  intro v k hk
  rw [he]
  exact hp.fixed (hq.comp C.datum.coverMap_surjective) (.inl v.val) k
    (hu.cover C v k hk) R hc hΓ dg (T := T) ht y

end KPTraceCoverData.AdelicUnitaryAction
end Langlands.KazhdanPatterson
