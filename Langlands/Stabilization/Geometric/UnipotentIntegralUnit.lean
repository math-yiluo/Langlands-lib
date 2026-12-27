import Langlands.Stabilization.Geometric.UnipotentSphericalUnit
import Langlands.Stabilization.Geometric.CentralHeightProof
import Langlands.GroupScheme.AffinePointClosedImmersion

/-! # The unit on the distinguished integral subgroups at the added places -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology Set
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.Ordinary.RationalTest
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.PlaceProjection

open Descent
attribute [local instance] Component.pointTopology component_group

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {V W : Finset (Place F)}

namespace IntegralUnit

def level (G : GlobalKGroup F) : ∀ v : Place F, ∀ j : (G.localGroup v).Index,
    Subgroup ((G.localGroup v).component j).points
  | .inl _, _ => ⊤
  | .inr q, j => G.integral q j

def box (j : G.Indices W) : Subgroup (G.ComponentPoints W j) :=
  Subgroup.pi univ (fun v => level G v.val (j v))

theorem compact_open (hw : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∉ W)
    (j : G.Indices W) :
    IsCompact (box j : Set (G.ComponentPoints W j)) ∧
    IsOpen (box j : Set (G.ComponentPoints W j)) := by
  have h (v : W) :
      IsCompact (level G v.val (j v) : Set ((G.localGroup v.val).component (j v)).points) ∧
      IsOpen (level G v.val (j v) : Set ((G.localGroup v.val).component (j v)).points) := by
    rcases v with ⟨w|q,hq⟩
    · exact (hw w hq).elim
    · exact G.compactOpen q _
  exact ⟨isCompact_univ_pi (fun v => (h v).1), isOpen_set_pi finite_univ (fun v _ => (h v).2)⟩

variable (ζ : Z.Character)

/-- Triviality on the stabilizer of the integral box follows from the
closed immersion of the central torus into each global component. -/
theorem trivial (hv : ∀ w, Sum.inl w ∈ V) (hw : ∀ v : W, v.val ∉ V)
    (hζ : ζ.TrivialOnBoundedOutside V) (j : G.Indices W) (z : Z.Points W)
    (hz : Z.embedAt W j z ∈ box j) : ζ.onPlaces W z = 1 := by
  obtain ⟨i,rfl⟩ := (show Function.Surjective (G.indices W) from G.onto W) j
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  let := (G.component i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component i).G.X.hom
  have : IsClosedImmersion (Z.embed i).hom.hom.left := Z.closed i
  change ∏ v : W, ζ.atPlace v.val (Z.toPlacePoints v.val (z v)) = 1
  refine Finset.prod_eq_one fun v _ => hζ v.val (hw v) _ ?_
  let ψ := affinePointsTarget Z.Z.toGrp (Z.embed i) (placeCompletion F v.val)
  have hψ : IsClosedEmbedding ψ :=
    GroupScheme.isClosedEmbedding_affinePointsTarget _ _ _ (Z.embed i)
  let U := level G v.val (G.indices W i v)
  have hc : IsCompact (U : Set ((G.localGroup v.val).component (G.indices W i v)).points) := by
    change IsCompact (level G v.val (G.indices W i v) :
      Set ((G.localGroup v.val).component (G.indices W i v)).points)
    rcases v with ⟨w|q,hq⟩
    · exact (hw ⟨_,hq⟩ (hv w)).elim
    · exact (G.compactOpen q _).1
  let l := (G.localization v.val).component i
  refine ⟨(U.map l.toPlacePoints).comap ψ,
    hψ.isCompact_preimage (hc.image l.continuous_toPlacePoints), ?_⟩
  exact ⟨_, hz v (mem_univ _), (centralHeight Z).1 i v.val (z v)⟩

/-- If `z x` lies in the box, the inverse-character convention assigns
the value `ζ(z)` at `x`. -/
def value (W : Finset (Place F)) (p : G.Points W) : ℂ :=
  if h : ∃ z : Z.Points W, Z.embedAt W p.1 z * p.2 ∈ box p.1 then
    (ζ.onPlaces W h.choose : ℂ)
  else 0

theorem support (j : G.Indices W) (x : G.ComponentPoints W j) :
    value ζ W ⟨j,x⟩ ≠ 0 ↔ ∃ z : Z.Points W, Z.embedAt W j z * x ∈ box j := by
  unfold value
  split
  · exact iff_of_true (Units.ne_zero _) (by assumption)
  · exact iff_of_false (not_not.mpr rfl) (by assumption)

variable {ζ} (hv : ∀ w, Sum.inl w ∈ V) (hw : ∀ v : W, v.val ∉ V)
    (hζ : ζ.TrivialOnBoundedOutside V)
include hv hw hζ

theorem value_of_mem {j : G.Indices W} {x : G.ComponentPoints W j} (z : Z.Points W)
    (hz : Z.embedAt W j z * x ∈ box j) : value ζ W ⟨j,x⟩ = (ζ.onPlaces W z : ℂ) := by
  have h : ∃ t : Z.Points W, Z.embedAt W j t * x ∈ box j := ⟨z,hz⟩
  have he := trivial ζ hv hw hζ j (h.choose * z⁻¹) (by
    rw [map_mul, map_inv]
    simpa only [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] using
      (box j).mul_mem h.choose_spec ((box j).inv_mem hz))
  rw [map_mul, map_inv, mul_inv_eq_one] at he
  rw [value, dite_eq_left h, he]

theorem equivariant (j : G.Indices W) (x : G.ComponentPoints W j) (z : Z.Points W) :
    value ζ W ⟨j,Z.embedAt W j z * x⟩ =
      ((ζ.onPlaces W z : ℂ)⁻¹) * value ζ W ⟨j,x⟩ := by
  by_cases h : value ζ W ⟨j,x⟩ ≠ 0
  · obtain ⟨t,ht⟩ := (support ζ j x).mp h
    have hm : Z.embedAt W j (t * z⁻¹) * (Z.embedAt W j z * x) ∈ box j := by
      rwa [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
    rw [value_of_mem hv hw hζ _ hm, value_of_mem hv hw hζ _ ht, map_mul, map_inv,
      Units.val_mul, Units.val_inv_eq_inv_val, mul_comm]
  · rw [not_ne_iff.mp h, mul_zero]
    by_contra hn
    obtain ⟨t,ht⟩ := (support ζ j _).mp hn
    exact h ((support ζ j x).mpr ⟨t * z, by rwa [map_mul, mul_assoc]⟩)

theorem right_invariant (j : G.Indices W) (x k : G.ComponentPoints W j) (hk : k ∈ box j) :
    value ζ W ⟨j,x * k⟩ = value ζ W ⟨j,x⟩ := by
  by_cases h : value ζ W ⟨j,x⟩ ≠ 0
  · obtain ⟨z,hz⟩ := (support ζ j x).mp h
    rw [value_of_mem hv hw hζ _ hz]
    exact value_of_mem hv hw hζ z (by rw [← mul_assoc]; exact (box j).mul_mem hz hk)
  · rw [not_ne_iff.mp h]
    by_contra hn
    obtain ⟨z,hz⟩ := (support ζ j _).mp hn
    rw [← mul_assoc] at hz
    exact h ((support ζ j x).mpr ⟨z, ((box j).mul_mem_cancel_right hk).mp hz⟩)

theorem locallyConstant : IsLocallyConstant (value ζ W) := by
  intro s
  rw [isOpen_sigma_iff]
  intro j
  have hc : IsLocallyConstant (fun x : G.ComponentPoints W j => value ζ W ⟨j,x⟩) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ho := (compact_open (W := W) (fun w h => hw ⟨_,h⟩ (hv w)) j).2
    have hh : Continuous (fun y => x⁻¹ * y) := continuous_const.mul continuous_id
    filter_upwards [(ho.preimage hh).mem_nhds (x := x) (by
      change x⁻¹ * x ∈ box j
      rw [inv_mul_cancel]
      exact (box j).one_mem)] with y hy
    simpa only [mul_inv_cancel_left] using right_invariant hv hw hζ j x (x⁻¹ * y) hy
  exact hc s

theorem compact_mod :
    ∃ C : Set (G.Points W), IsCompact C ∧ ∀ p ∈ closure (Function.support (value ζ W)),
      ∃ z : Z.Points W, (⟨p.1,Z.embedAt W p.1 z * p.2⟩ : G.Points W) ∈ C := by
  let : Finite G.Index := G.finite
  have : Finite (G.Indices W) := Finite.of_surjective _ (G.onto W)
  let C (j : G.Indices W) := (Sigma.mk j : G.ComponentPoints W j → G.Points W) ''
    (box j : Set (G.ComponentPoints W j))
  have hc (j) : IsCompact (C j) :=
    (compact_open (W := W) (fun w h => hw ⟨_,h⟩ (hv w)) j).1.image continuous_sigmaMk
  refine ⟨⋃ j, C j, isCompact_iUnion hc, ?_⟩
  have hs : IsClosed (Function.support (value ζ W)) :=
    ((locallyConstant hv hw hζ).isOpen_fiber 0).isClosed_compl
  rw [hs.closure_eq]
  rintro ⟨j,x⟩ hx
  obtain ⟨z,hz⟩ := (support ζ j x).mp hx
  exact ⟨z, mem_iUnion.mpr ⟨j, _,hz,rfl⟩⟩

omit hv hw hζ in
theorem integral_level (i : G.Index) (q : FinitePlace F) :
    localLevel (G := G) (i := i) (G.integralLevels i) (.inr q) =
      level G (.inr q) ((G.localization (.inr q)).index i) := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (G.mem_integralLevels i q a).mp ha
  · intro hx
    let l := (G.localization (.inr q)).component i
    exact ⟨l.toPlacePoints x, ⟨x,hx,rfl⟩, l.fromPlacePoints_toPlacePoints x⟩

theorem spherical {K : ∀ i, Levels (G.component i).G}
    (he : ∀ i, ∀ v : W, K i v.val = G.integralLevels i v.val) :
    SphericalUnit Z W K (value ζ W) := by
  intro i x
  have hl (v : W) : localLevel (G := G) (i := i) (K i) v.val =
      level G v.val (G.indices W i v) := by
    rcases v with ⟨w|q,hq⟩
    · exact (hw ⟨_,hq⟩ (hv w)).elim
    · unfold localLevel
      rw [he i ⟨_,hq⟩]
      exact integral_level i q
  constructor
  · intro hx
    have h : Z.embedAt W (G.indices W i) 1 * x ∈ box (G.indices W i) := by
      rw [map_one, one_mul]
      intro v _
      change x v ∈ level G v.val (G.indices W i v)
      rw [← hl v]
      exact hx v
    rw [value_of_mem hv hw hζ _ h, map_one, Units.val_one]
  · intro hx
    obtain ⟨z,hz⟩ := (support ζ _ _).mp hx
    refine ⟨z, fun v => ?_⟩
    rw [hl v]
    exact hz v (mem_univ _)

end IntegralUnit
end Langlands.Stabilization.Geometric.PlaceProjection
