import Langlands.Endoscopy.TransferFactor.ArchCentralLocalMatching
import Langlands.Endoscopy.TransferFactor.ArchCentralOrbitalPieces

/-! # Local factors in orbital product measures -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral

universe u v w z y

/-- One integration space in a product piece. -/
structure Fibre (V : Type v) where
  X : Type z
  [mx : MeasurableSpace X]
  volume : Measure X
  [sf : SigmaFinite volume]
  weight : X → ℂ
  point : X → V

attribute [local instance] Fibre.mx Fibre.sf

namespace Fibre
variable {V : Type v} (a : Fibre.{v,z} V)

def eval (f : V → ℂ) : ℂ := ∫ x, a.weight x * f (a.point x) ∂a.volume

def Good (f : V → ℂ) : Prop := Integrable (fun x => a.weight x * f (a.point x)) a.volume

def form (S : Submodule ℂ (V → ℂ)) (h : ∀ f : S, a.Good f.val) : S →ₗ[ℂ] ℂ where
  toFun f := a.eval f.val
  map_add' f g := by
    simp only [eval, Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (h f) (h g)
  map_smul' c f := by
    simp only [eval, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      mul_left_comm _ c, RingHom.id_apply]
    exact integral_const_mul c _

variable {J : Type y} (b : J → Fibre.{v,z} V)

/-- Measurable sets on the disjoint union are tested on each component. -/
@[instance_reducible] def measurableSum : MeasurableSpace (Σ j, (b j).X) where
  MeasurableSet' s := ∀ j, MeasurableSet (Sigma.mk j ⁻¹' s)
  measurableSet_empty _ := MeasurableSet.empty
  measurableSet_compl _ h j := (h j).compl
  measurableSet_iUnion f h j := by
    rw [Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun n => h n j

theorem embedding (j : J) :
    letI := measurableSum b
    MeasurableEmbedding (Sigma.mk (β := fun k => (b k).X) j) := by
  let := measurableSum b
  have hinj : Function.Injective (Sigma.mk (β := fun k => (b k).X) j) :=
    fun _ _ he => eq_of_heq (Sigma.mk.inj he).2
  refine ⟨hinj, fun _ hs => hs j, ?_⟩
  · intro s hs k
    change MeasurableSet (Sigma.mk (β := fun l => (b l).X) k ⁻¹' (Sigma.mk j '' s))
    by_cases h : j = k
    · subst k
      rwa [Set.preimage_image_eq _ hinj]
    · have he : Sigma.mk (β := fun l => (b l).X) k ⁻¹' (Sigma.mk j '' s) = (∅ : Set (b k).X) := by
        ext x
        exact ⟨fun ⟨_, _, hx⟩ => (h (Sigma.mk.inj hx).1).elim, fun hx => hx.elim⟩
      rw [he]
      exact MeasurableSet.empty

variable [Fintype J]

/-- The measure is the sum of the pushforwards by the component inclusions. -/
def disjoint : Fibre.{v,max y z} V :=
  letI := measurableSum b
  letI : ∀ j, SigmaFinite ((b j).volume.map (Sigma.mk (β := fun k => (b k).X) j)) :=
    fun j => (embedding b j).sigmaFinite_map
  { X := Σ j, (b j).X
    volume := Measure.sum fun j => (b j).volume.map (Sigma.mk j)
    weight := fun x => (b x.1).weight x.2
    point := fun x => (b x.1).point x.2 }

theorem good_disjoint (f : V → ℂ) : (disjoint b).Good f ↔ ∀ j, (b j).Good f := by
  let := measurableSum b
  let F (x : Σ j, (b j).X) := (b x.1).weight x.2 * f ((b x.1).point x.2)
  change Integrable F (Measure.sum fun j => (b j).volume.map (Sigma.mk j)) ↔ _
  rw [Measure.sum_fintype, integrable_finsetSum_measure]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun j => (embedding b j).integrable_map_iff

theorem eval_disjoint (f : V → ℂ) (h : ∀ j, (b j).Good f) :
    (disjoint b).eval f = ∑ j, (b j).eval f := by
  let := measurableSum b
  let F (x : Σ j, (b j).X) := (b x.1).weight x.2 * f ((b x.1).point x.2)
  change (∫ x, F x ∂(Measure.sum fun j => (b j).volume.map (Sigma.mk j))) = _
  have hF : Integrable F (Measure.sum fun j => (b j).volume.map (Sigma.mk j)) :=
    (good_disjoint b f).mpr h
  rw [Measure.sum_fintype] at hF ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hF)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(embedding b j).integral_map]
  rfl

end Fibre

variable {I : Type w} {V : I → Type v} {Y : Type z} [MeasurableSpace Y]

attribute [local instance] Piece.my Piece.mz Piece.sy Piece.sz

def Piece.fibre (p : Piece.{v,w,z} V) (i : I) : Fibre.{v,z} (V i) where
  X := p.Z i
  volume := p.localMeasure i
  weight := p.weight i
  point := p.point i

theorem Piece.fibre_eval (p : Piece.{v,w,z} V) (i : I) (f : V i → ℂ) :
    (p.fibre i).eval f = p.value i f := rfl

def Piece.assemble (ν : Measure Y) [SigmaFinite ν] (tail : Y → ℂ)
    (a : ∀ i, Fibre.{v,z} (V i)) : Piece V where
  Y := Y
  Z := fun i => (a i).X
  ν := ν
  localMeasure := fun i => (a i).volume
  tail := tail
  weight := fun i => (a i).weight
  point := fun i => (a i).point

open Langlands.Analysis GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl

namespace Local
variable {Z : Type u} [Group Z] {K : Type v} [RCLike K] (L : Local Z K)
  (a : Fibre.{v,z} (rationalPoints L.C.G)) (b : Fibre.{v,y} (rationalPoints L.C.J))

def samples : L.Sample → ℂ :=
  Sum.elim (fun f => a.eval f.val) (fun g => b.eval g.val)

variable [FiniteDimensional ℝ L.C.V] [FiniteDimensional ℝ L.C.W]
  (ha : ∀ f : L.Src, a.Good f.val) (hb : ∀ g : L.Tgt, b.Good g.val)

include ha hb in
theorem samples_iff_matches :
    Interpolates L.regular (L.samples a b) ↔
      ∀ (f : L.Src) (g : L.Tgt), Matches L.C.N L.C.D L.C.S L.C.b f g →
        a.eval f.val = b.eval g.val :=
  L.interpolates_iff_matches
    (a.form (manifoldTestFunctions 𝓘(ℝ, L.C.V) (rationalPoints L.C.G)) ha)
    (b.form (auxiliaryTests L.C.S L.C.W) hb)

end Local
end Langlands.Endoscopy.TransferFactor.ArchCentral
