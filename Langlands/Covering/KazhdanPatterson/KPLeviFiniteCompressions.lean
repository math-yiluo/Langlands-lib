import Langlands.Covering.KazhdanPatterson.KPLeviCyclicCoefficients
import Langlands.Covering.KazhdanPatterson.KPRestrictedFactorProof

/-! # Finite cyclic coefficients from local Hecke bounds -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.UnitaryOccurrence Filter Topology
open scoped _root_.InnerProductSpace RestrictedProduct

variable {G H E : Type} [Group G] [Group H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- A nonzero fixed space with finite-dimensional compressed Hecke algebra gives
finite cyclic coefficients, also after a surjective change of group. -/
theorem HasFiniteCyclicCoefficients.of_compression (ρ : Representation ℂ G E)
    (f : H →* G) (hf : Function.Surjective f) (π : H →* (E →L[ℂ] E))
    (he : ∀ h x, π h x = ρ (f h) x) (hu : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (K : Subgroup H) (hK : fixedSpace π K ≠ ⊥) (hfin : FiniteDimensional ℂ (heckeAlgebra π K)) :
    ∃ v, v ≠ 0 ∧ HasFiniteCyclicCoefficients ρ v := by
  choose u hu' using hf
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  let X := fixedSpace π K
  let D := heckeAlgebra π K
  let L : Module.Dual ℂ D →ₗ[ℂ] (G → ℂ) := {
    toFun := fun l g => l ⟨heckeOp π K (u g)⁻¹,heckeOp_mem _⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine ⟨v,hv0,L.range,inferInstance,fun A hA => ?_⟩
  have hw : A v ∈ X := mem_fixedSpace.mpr fun k hk => by
    rw [he, ← hA, ← he,mem_fixedSpace.mp hv k hk]
  let w : X := ⟨A v,hw⟩
  let x : X := ⟨v,hv⟩
  let l : Module.Dual ℂ D := {
    toFun := fun B => ⟪x,B.val w⟫_ℂ
    map_add' := fun a b => inner_add_right x (a.val w) (b.val w)
    map_smul' := fun c a => inner_smul_right x (a.val w) c }
  refine ⟨l,funext fun g => ?_⟩
  change ⟪x,heckeOp π K (u g)⁻¹ w⟫_ℂ = ⟪ρ g v,A v⟫_ℂ
  rw [heckeOp_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← UnitaryOccurrence.inner_map_left hu,he,hu']

variable {ι : Type} [DecidableEq ι] {D : ι → Type} [∀ i, Group (D i)]
  [∀ i, TopologicalSpace (D i)] (K : ∀ i, Subgroup (D i))
local notation "B" => (Πʳ i, [D i, K i])

/-- Local finite-dimensional compression at arbitrarily small subgroups and
scalar compression at almost all distinguished levels. -/
def HasLocalHeckeBounds (π : B →* (E →L[ℂ] E)) : Prop :=
  let A := fun i => heckeAlgebra (π.comp (RestrictedProduct.mulSingleMonoidHom K i))
  (∀ i, ∀ U ∈ 𝓝 (1 : D i), ∃ L : Subgroup (D i), (L : Set (D i)) ⊆ U ∧
    FiniteDimensional ℂ (A i L)) ∧
  ∀ᶠ i in cofinite, FiniteDimensional ℂ (A i (K i)) ∧ ∀ a ∈ A i (K i), ∃ c : ℂ, a = c • 1

open private RestrictedFactor.fixed_of_small RestrictedFactor.small_level RestrictedFactor.changeLevel
  from Langlands.Covering.KazhdanPatterson.KPRestrictedFactorProof
open RestrictedFactor

theorem HasLocalHeckeBounds.exists_finite [Nontrivial E] (ρ : Representation ℂ B E)
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => ρ g x)
    (h : HasLocalHeckeBounds K (boundedAction ρ hn)) :
    ∃ v, v ≠ 0 ∧ HasFiniteCyclicCoefficients ρ v := by
  let π := boundedAction ρ hn
  let A := fun i => heckeAlgebra (π.comp (RestrictedProduct.mulSingleMonoidHom K i))
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  have hp := norm_pos_iff.mpr hx
  let U := {b : B | ‖π b x - x‖ < ‖x‖ / 4}
  have hU : U ∈ 𝓝 1 := by
    apply (isOpen_lt ((hc x).sub continuous_const).norm continuous_const).mem_nhds
    change ‖π 1 x - x‖ < ‖x‖ / 4
    rw [map_one]; change ‖x - x‖ < ‖x‖ / 4
    rw [sub_self,norm_zero]; positivity
  obtain ⟨L,hL,hfd,hs⟩ := RestrictedFactor.small_level K (fun i J => FiniteDimensional ℂ (A i J)) h.1
    (h.2.mono fun _ hi => hi.1) U hU
  let e := RestrictedFactor.changeLevel K hL
  let τ := π.comp e.toMonoidHom
  have ht : ∀ b y z, ⟪τ b y,τ b z⟫_ℂ = ⟪y,z⟫_ℂ := fun b => inner_map_map_of_norm hn (e b)
  refine HasFiniteCyclicCoefficients.of_compression ρ e.toMonoidHom e.surjective τ
    (fun _ _ => rfl) ht (kpProductLevel L) (RestrictedFactor.fixed_of_small τ ht _ x hp ?_) ?_
  · intro b hb
    obtain ⟨c,hc,d,hd,hcd⟩ := hs (e b) hb
    change ‖π (e b) x - x‖ < _
    rw [hcd,map_mul]
    change ‖π c (π d x) - x‖ < _
    have he : ‖π c (π d x) - π c x‖ = ‖π d x - x‖ := by rw [← map_sub]; exact hn _ _
    change ‖π c x - x‖ < ‖x‖ / 4 at hc
    change ‖π d x - x‖ < ‖x‖ / 4 at hd
    linarith [norm_sub_le_norm_sub_add_norm_sub (π c (π d x)) (π c x) x]
  · apply kpRestrictedHeckeBound ι D L E τ ht
    · intro i; exact hfd i
    · filter_upwards [hL,h.2] with i hi ha
      let P := fun J : Subgroup (D i) => ∀ a ∈ A i J, ∃ c : ℂ, a = c • 1
      exact (congrArg P hi).mpr ha.2

end Langlands.KazhdanPatterson
