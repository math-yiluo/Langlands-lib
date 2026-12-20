import Langlands.Covering.KazhdanPatterson.KPLeviSeparateParameter
import Langlands.Analysis.PolynomialExponentialLimitOneDim

/-! # Cyclic coefficient bounds for a product of commuting subgroups -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Submodule
open scoped _root_.InnerProductSpace

variable {G M H J E : Type} [Group G] [Group M] [Group H] [Group J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Functions on the ambient group whose slices along the two given maps
belong to prescribed spaces of functions. -/
def jointCoefficientSpace (f : H →* G) (g : J →* G) (V : Submodule ℂ (H → ℂ))
    (W : Submodule ℂ (J → ℂ)) : Submodule ℂ (G → ℂ) where
  carrier := {p | (∀ b, (fun a => p (f a * g b)) ∈ V) ∧ (∀ a, (fun b => p (f a * g b)) ∈ W)}
  zero_mem' := ⟨fun _ => V.zero_mem, fun _ => W.zero_mem⟩
  add_mem' := fun h k => ⟨fun b => V.add_mem (h.1 b) (k.1 b),fun a => W.add_mem (h.2 a) (k.2 a)⟩
  smul_mem' := fun c _ h => ⟨fun b => V.smul_mem c (h.1 b), fun a => W.smul_mem c (h.2 a)⟩

theorem jointCoefficientSpace.finite (f : H →* G) (g : J →* G)
    (hs : ∀ x, ∃ a b, x = f a * g b) (V : Submodule ℂ (H → ℂ)) (W : Submodule ℂ (J → ℂ))
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    FiniteDimensional ℂ (jointCoefficientSpace f g V W) := by
  let ev : H → Module.Dual ℂ V := fun a => (LinearMap.proj a).comp V.subtype
  obtain ⟨s,hs'⟩ := PolyExpLimit.exists_finset_separating ev fun p hp => Subtype.ext (funext hp)
  let L : jointCoefficientSpace f g V W →ₗ[ℂ] (s → W) := {
    toFun := fun p a => ⟨_,p.property.2 a.val⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective L
  apply (injective_iff_map_eq_zero L).mpr
  intro p hp
  apply Subtype.ext
  funext x
  obtain ⟨a,b,rfl⟩ := hs x
  have hv := hs' ⟨_,p.property.1 b⟩ (fun t ht =>
    congrArg (fun u : s → W => (u ⟨t,ht⟩).val b) hp)
  exact congrArg (fun q : V => q.val a) hv

theorem IsCentralizerFactor.comp {j : G →* M} {f : H →* G}
    (hj : IsCentralizerFactor j) (hf : IsCentralizerFactor f) : IsCentralizerFactor (j.comp f) := by
  intro m
  obtain ⟨c,hc,x,rfl⟩ := hj m
  obtain ⟨b,hb,a,rfl⟩ := hf x
  exact ⟨c * j b,fun t => (hc (f t)).mul_left ((hb t).map j), a, by simp [mul_assoc]⟩

namespace HasFiniteCyclicCoefficients

private theorem slice {ρ : Representation ℂ G E} (hn : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (f : H →* G) (v : E) (V : Submodule ℂ (H → ℂ))
    (hv : ∀ A : E →L[ℂ] E, (∀ a y, A (ρ (f a) y) = ρ (f a) (A y)) →
      (fun a => ⟪ρ (f a) v, A v⟫_ℂ) ∈ V)
    (b : G) (hc : ∀ a, Commute b (f a)) (A : E →L[ℂ] E)
    (ha : ∀ g y, A (ρ g y) = ρ g (A y)) : (fun a => ⟪ρ (b * f a) v, A v⟫_ℂ) ∈ V := by
  have hw := hv (boundedAction ρ hn b⁻¹ ∘L A) (by
    intro a y
    simp only [ContinuousLinearMap.comp_apply, boundedAction_apply,ha]
    rw [← Module.End.mul_apply,← map_mul,(hc a).inv_left.eq,map_mul,Module.End.mul_apply])
  convert hw using 1
  funext a
  simp only [ContinuousLinearMap.comp_apply, boundedAction_apply,map_mul,Module.End.mul_apply]
  rw [← inner_map_map_of_norm hn b (ρ (f a) v) (ρ b⁻¹ (A v)),map_map_inv]

theorem of_product {ρ : Representation ℂ G E} {v : E}
    (hn : ∀ x y, ‖ρ x y‖ = ‖y‖) (f : H →* G) (g : J →* G)
    (hs : ∀ x, ∃ a b, x = f a * g b) (hc : ∀ a b, Commute (f a) (g b))
    (hv : HasFiniteCyclicCoefficients (ρ.comp f) v) (hw : HasFiniteCyclicCoefficients (ρ.comp g) v) :
    HasFiniteCyclicCoefficients ρ v := by
  obtain ⟨V,hV,hv⟩ := hv
  obtain ⟨W,hW,hw⟩ := hw
  refine ⟨_,jointCoefficientSpace.finite f g hs V W,fun A hA => ⟨fun b => ?_, fun a => ?_⟩⟩
  · simpa only [fun a => (hc a b).eq] using slice hn f v V hv (g b) (fun a => (hc a b).symm) A hA
  · exact slice hn g v W hw (f a) (hc a) A hA

open private invariant from Langlands.Covering.KazhdanPatterson.KPLeviSeparateCoefficients

/-- The two input vectors can be chosen independently when the whole subgroup
and its centralizer generate the ambient irreducible action. -/
theorem exists_of_product [CompleteSpace E] {ρ : Representation ℂ M E}
    (hn : ∀ m y, ‖ρ m y‖ = ‖y‖) (hi : IsIrreducibleAction ρ) (j : G →* M)
    (hj : IsCentralizerFactor j) (f : H →* G) (g : J →* G)
    (hs : ∀ x, ∃ a b, x = f a * g b) (hc : ∀ a b, Commute (f a) (g b))
    (hf : ∃ v, v ≠ 0 ∧ HasFiniteCyclicCoefficients (ρ.comp (j.comp f)) v)
    (hg : ∃ x, x ≠ 0 ∧ HasFiniteCyclicCoefficients (ρ.comp (j.comp g)) x) :
    ∃ y, y ≠ 0 ∧ HasFiniteCyclicCoefficients (ρ.comp j) y := by
  have hjf : IsCentralizerFactor (j.comp f) := hj.comp (by
    intro t
    obtain ⟨a,b,rfl⟩ := hs t
    exact ⟨g b,fun s => (hc s b).symm,a,(hc a b).eq⟩)
  obtain ⟨v,hv,hf⟩ := hf
  obtain ⟨x,hx,hg⟩ := hg
  let W := (commutantOrbit (ρ.comp (j.comp f)) v).topologicalClosure
  obtain ⟨a,ha⟩ := exists_projection hn hi hjf hv hx
  refine ⟨_,ha,of_product (ρ := ρ.comp j) (fun _ y => hn _ y) f g hs hc ?_ ?_⟩
  · exact hf.of_mem_commutantOrbit (fun _ y => hn _ y) (W.starProjection_apply_mem _)
  have hW (b) := invariant hn v (j (g b)) (j := j.comp f) (fun t => (hc t b).symm.map j)
  let T := W.starProjection ∘L boundedAction ρ hn (j (f a))
  refine hg.map (σ := ρ.comp (j.comp g)) (fun _ y => hn _ y) (fun _ y => hn _ y) T ?_
  intro b y
  change W.starProjection (ρ (j (f a)) (ρ (j (g b)) y)) = ρ (j (g b)) (W.starProjection _)
  rw [← Module.End.mul_apply, ← map_mul,((hc a b).map j).eq,map_mul,Module.End.mul_apply]
  exact starProjection_map_comm (ρ.comp (j.comp g)) (fun _ y => hn _ y) hW b _

end HasFiniteCyclicCoefficients
end Langlands.KazhdanPatterson
