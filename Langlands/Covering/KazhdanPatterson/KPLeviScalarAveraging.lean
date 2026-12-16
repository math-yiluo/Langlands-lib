import Langlands.Representation.OrbitSpan
import Langlands.Representation.Compact.ProjectionProof
import Langlands.Representation.Compact.OrbitMeanTranslation

/-! # Extending an intertwiner by compact scalar averaging -/
noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Compact

variable {H G L : Type*} [Group H] [Group G] [Group L]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Generation by a subgroup image and its centralizer. In the Levi
application the additional elements are lifts of block scalars. -/
def KPScalarGeneration (α : H →* G) : Prop :=
  ∀ g : G, ∃ (h : H) (s : G), g = α h * s ∧ ∀ a, Commute s (α a)

namespace KPScalarGeneration

variable {α : H →* G} {β : H →* L} {τ : Representation ℂ G V} {ρ : Representation ℂ L W}

private theorem commute_apply (τ : Representation ℂ G V) {s t : G} (h : Commute s t) (x : V) :
    τ s (τ t x) = τ t (τ s x) := by
  rw [← Module.End.mul_apply,← map_mul,h.eq,map_mul,Module.End.mul_apply]

/-- A nonzero intertwiner can be translated to be nonzero at a specified
nonzero vector, using only elements centralizing the common group. -/
private theorem translate (ha : KPScalarGeneration α) (hi : τ.IsIrreducible)
    (x : V) (hx : x ≠ 0) (T : V →ₗ[ℂ] W) (ht : ∃ v, T v ≠ 0)
    (he : ∀ h v, T (τ (α h) v) = ρ (β h) (T v)) :
    ∃ s, (∀ h, Commute s (α h)) ∧ T (τ s x) ≠ 0 := by
  by_contra! hn
  obtain ⟨v,hv⟩ := ht
  have hk : ⊤ ≤ LinearMap.ker T := by
    rw [← span_range_orbit_eq_top hi hx]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨h,s,rfl,hs⟩ := ha g
    change T (τ (α h * s) x) = 0
    rw [map_mul,Module.End.mul_apply,he,hn s hs,map_zero]
  exact hv (hk (Submodule.mem_top (x := v)))

section Mean

variable (τ) (U : Subgroup G) (hf : ∀ v, Finite (orbit (τ.comp U.subtype) v))

private def scalarMean : Module.End ℂ V where
  toFun := orbitMean (τ.comp U.subtype)
  map_add' x y := by
    let := hf x
    let := hf y
    let := hf (x+y)
    exact orbitMean_add _ x y
  map_smul' c x := by
    let := hf x
    let := hf (c • x)
    exact orbitMean_smul _ c x

private theorem scalarMean_fixed {x : V} (hx : x ∈ fixedVectors τ U) :
    scalarMean τ U hf x = x := by
  let := hf x
  exact orbitMean_id (τ.comp U.subtype) x hx

private theorem scalarMean_invariant (x : V) (u : U) :
    τ u.val (scalarMean τ U hf x) = scalarMean τ U hf x := by
  let := hf x
  exact orbitMean_invariant (τ.comp U.subtype) x u

private theorem scalarMean_translate (x : V) (u : U) :
    scalarMean τ U hf (τ u.val x) = scalarMean τ U hf x :=
  Compact.orbitMean_apply (τ.comp U.subtype) u x

private theorem scalarMean_commute (hc : ∀ u : U, ∀ h, Commute u.val (α h)) (h : H) (v : V) :
    scalarMean τ U hf (τ (α h) v) = τ (α h) (scalarMean τ U hf v) := by
  let := hf v
  let := hf (τ (α h) v)
  exact (orbitMean_map (τ.comp U.subtype) (τ.comp U.subtype) (τ (α h))
    (fun u x => commute_apply τ (hc u h).symm x) v).symm

end Mean

/-- Given a nonzero intertwiner on a common subgroup, one can make it
nonzero on a chosen fixed vector and both invariant on the source and
fixed on the target under the indicated scalar subgroups. -/
theorem exists_fixed_intertwiner (ha : KPScalarGeneration α) (hb : KPScalarGeneration β)
    (hi : τ.IsIrreducible) (hj : ρ.IsIrreducible) (U : Subgroup G) (S : Subgroup L)
    (hu : ∀ u : U, ∀ h, Commute u.val (α h)) (hs : ∀ s : S, ∀ h, Commute s.val (β h))
    (hU : ∀ v, Finite (orbit (τ.comp U.subtype) v))
    (hS : ∀ w, Finite (orbit (ρ.comp S.subtype) w))
    (x : V) (hx : x ≠ 0) (hxu : x ∈ fixedVectors τ U) (hy : ∃ y, y ≠ 0 ∧ y ∈ fixedVectors ρ S)
    (T : V →ₗ[ℂ] W) (ht : ∃ v, T v ≠ 0) (he : ∀ h v, T (τ (α h) v) = ρ (β h) (T v)) :
    ∃ Q : V →ₗ[ℂ] W, Q x ≠ 0 ∧ (∀ h v, Q (τ (α h) v) = ρ (β h) (Q v)) ∧
      (∀ (u : U) v, Q (τ u.val v) = Q v) ∧ ∀ (s : S) v, ρ s.val (Q v) = Q v := by
  obtain ⟨a,haa,hx'⟩ := ha.translate hi x hx T ht he
  obtain ⟨y,hy,hy'⟩ := hy
  have hne : ∃ w, scalarMean ρ S hS w ≠ 0 := ⟨y,by rw [scalarMean_fixed _ _ _ hy']; exact hy⟩
  obtain ⟨b,hbb,hb'⟩ := hb.translate hj _ hx' _ hne (scalarMean_commute ρ S hS hs)
  let Q := scalarMean ρ S hS ∘ₗ ρ b ∘ₗ T ∘ₗ τ a ∘ₗ scalarMean τ U hU
  refine ⟨Q,?_,?_,?_,?_⟩
  · simpa only [Q,LinearMap.comp_apply,scalarMean_fixed _ _ _ hxu] using hb'
  · intro h v
    simp only [Q,LinearMap.comp_apply,scalarMean_commute τ U hU hu,commute_apply τ (haa h),
      he,commute_apply ρ (hbb h),scalarMean_commute ρ S hS hs]
  · intro u v
    simp only [Q,LinearMap.comp_apply,scalarMean_translate]
  · intro s v
    exact scalarMean_invariant ρ S hS _ s

end KPScalarGeneration
end Langlands.KazhdanPatterson
