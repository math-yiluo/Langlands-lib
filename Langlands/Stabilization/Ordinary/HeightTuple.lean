import Langlands.Stabilization.Ordinary.RealizedDiscrete
import Langlands.Stabilization.Ordinary.RealizedFamily
import Langlands.Stabilization.Ordinary.RealizedDomains

/-! # Simultaneous central projections on the ordinary height domain -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.Spectral Langlands.Stabilization.Ordinary.RealizedTests

namespace Langlands.Stabilization.Ordinary.RealizedLevels

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {Lv : TransferLevels G}
  {A : ∀ i : G.Index, CentralDatum F (G.component i).G} {V W : Finset (Place F)}

/-- A central projection level on each component, with a common set of places. -/
structure TupleLevel (Lv : TransferLevels G) (ζ : Z.Character)
    (A : ∀ i : G.Index, CentralDatum F (G.component i).G) (V : Finset (Place F)) where
  arch : ∀ w, Sum.inl w ∈ V
  test : ∀ i, (A i).Level
  places : ∀ i, (test i).V = V
  outside : ∀ i, OutsideFits (coordinates Lv ζ) i (test i)

namespace TupleLevel

variable (C : ∀ i, Comparison Lv ζ i (A i))

private def oneProjection {i : G.Index} (c : Comparison Lv ζ i (A i)) (M : (A i).Level)
    (e : M.V = V) (ha : ∀ w, Sum.inl w ∈ V) :
    (Lv.tests ζ).At V →ₗ[ℂ] (A i).project.range := by
  subst V
  exact M.adelic.comp (realize c.fits c.datum c.arch M ha)

/-- The projected test on the entire K-group. -/
def project (L : TupleLevel Lv ζ A V) :
    (Lv.tests ζ).At V →ₗ[ℂ] (∀ i, (A i).project.range) :=
  LinearMap.pi fun i => oneProjection (C i) (L.test i) (L.places i) L.arch

private theorem oneProjection_zero {i : G.Index} (c : Comparison Lv ζ i (A i)) (M : (A i).Level)
    (e : M.V = V) (ha : ∀ w, Sum.inl w ∈ V) {f : (Lv.tests ζ).At V}
    (h : oneProjection c M e ha f = 0) (x : Z.domain V (G.indices V i)) :
    (LocalLabels.ofLevels Lv ζ).geometric ha Z f ⟨G.indices V i, x⟩ = 0 := by
  subst V
  rw [← realize_domainEquiv c.fits c.datum c.arch M ha f x]
  have hz : realize c.fits c.datum c.arch M ha f = 0 :=
    M.adelic_injective (h.trans (map_zero M.adelic).symm)
  rw [hz]
  rfl

/-- A tuple of zero projections gives zero on the entire geometric height domain. -/
theorem geometric_zero (L : TupleLevel Lv ζ A V) {f : (Lv.tests ζ).At V}
    (h : project C L f = 0) : (LocalLabels.ofLevels Lv ζ).geometric L.arch Z f = 0 := by
  funext x
  rcases x with ⟨j, y⟩
  obtain ⟨i, rfl⟩ := G.onto V j
  exact oneProjection_zero (C i) (L.test i) (L.places i) L.arch (congrFun h i) y

private theorem oneProjection_transition {i : G.Index} (c : Comparison Lv ζ i (A i))
    (L M : (A i).Level) (e : L.V = V) (e' : M.V = W)
    (ha : ∀ w, Sum.inl w ∈ V) (hb : ∀ w, Sum.inl w ∈ W)
    (hL : OutsideFits (coordinates Lv ζ) i L) (hM : OutsideFits (coordinates Lv ζ) i M)
    (h : V ⊆ W) (hg : ∀ p : FinitePlace F, Sum.inr p ∈ W → Sum.inr p ∉ V → (Lv.tests ζ).Good p)
    (f : (Lv.tests ζ).At V) :
    oneProjection c M e' hb (transition (Lv.tests ζ).unit (blocks_mono h) f) =
      oneProjection c L e ha f := by
  subst V W
  exact Subtype.ext (adelic_transition c.fits c.datum c.arch c.enlargement h ha hL hM hg f)

theorem project_transition (L : TupleLevel Lv ζ A V) (M : TupleLevel Lv ζ A W)
    (h : V ⊆ W) (hg : ∀ p : FinitePlace F, Sum.inr p ∈ W → Sum.inr p ∉ V → (Lv.tests ζ).Good p)
    (f : (Lv.tests ζ).At V) :
    project C M (transition (Lv.tests ζ).unit (blocks_mono h) f) = project C L f := by
  funext i
  exact oneProjection_transition (C i) (L.test i) (M.test i) (L.places i) (M.places i)
    L.arch M.arch (L.outside i) (M.outside i) h hg f

private theorem oneProjection_select (j i : G.Index) (c : Comparison Lv ζ j (A j))
    (M : (A j).Level) (e : M.V = V) (ha : ∀ w, Sum.inl w ∈ V) (f : (Lv.tests ζ).At V) :
    oneProjection c M e ha (Discrete.select Lv ζ V i f) =
      if j = i then oneProjection c M e ha f else 0 := by
  subst V
  by_cases h : j = i
  · rw [ite_eq_left h]
    apply congrArg M.adelic
    apply Subtype.ext
    funext y
    rw [realize_apply, realize_apply, level_apply, level_apply, Discrete.eval_select, ite_eq_left h]
  · rw [ite_eq_right h, ← map_zero M.adelic]
    apply congrArg M.adelic
    apply Subtype.ext
    funext y
    rw [realize_apply, level_apply, Discrete.eval_select, ite_eq_right h]
    rfl

private theorem assemble (L : TupleLevel Lv ζ A V) (x : ∀ i, (A i).project.range)
    (hx : ∀ i, ∃ f, project C L f i = x i) : ∃ f, project C L f = x := by
  have : Finite G.Index := G.finite
  let := Fintype.ofFinite G.Index
  choose f hf using hx
  refine ⟨∑ i, Discrete.select Lv ζ V i (f i), ?_⟩
  funext j
  rw [map_sum, Finset.sum_apply]
  simp only [project, LinearMap.pi_apply, oneProjection_select, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact hf j

include C in
/-- Each projected tuple is realized at every sufficiently large compatible level. -/
theorem threshold (L₀ : TupleLevel Lv ζ A V) (x : ∀ i, (A i).project.range) :
    ∃ E : Finset (Place F), ∀ W, E ⊆ W → ∀ L : TupleLevel Lv ζ A W, ∃ f, project C L f = x := by
  have : Finite G.Index := G.finite
  let := Fintype.ofFinite G.Index
  choose g hg using fun i => (x i).property
  choose E he using fun i => (C i).threshold ⟨L₀.test i, L₀.outside i⟩ (fun _ : Unit => g i)
  refine ⟨Finset.univ.biUnion E, fun W hw L => assemble C L x fun i => ?_⟩
  have h : E i ⊆ (L.test i).V := by
    rw [L.places]
    exact (Finset.subset_biUnion_of_mem E (Finset.mem_univ i)).trans hw
  have ha : ∀ w, Sum.inl w ∈ (L.test i).V := fun w => by rw [L.places]; exact L.arch w
  obtain ⟨t, ht⟩ := he i (L.test i) h ha (L.outside i) ()
  suffices h : ∀ W (e : (L.test i).V = W) (hb : ∀ w, Sum.inl w ∈ W),
      ∃ f, oneProjection (C i) (L.test i) e hb f = x i from h W (L.places i) L.arch
  intro U e hb
  subst U
  exact ⟨t, Subtype.ext (ht.symm.trans (hg i))⟩

end TupleLevel
end Langlands.Stabilization.Ordinary.RealizedLevels
