import Langlands.Endoscopy.GenericIntertwining.ComponentRestriction
import Langlands.Representation.Induction.OpenAdjunction
import Langlands.Representation.Induction.SmoothTransitivity
import Langlands.Representation.Induction.Equivalences
import Langlands.Representation.Induction.OpenSubgroupRestriction

/-! # Smooth induction across two open components -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Component.Reflection

open Induction

universe g v w

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} {ε : G} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ H V} {ρ : Representation ℂ G W}
    (r : Reflection H ε) (ho : IsOpen (H : Set G)) (hs : IsSmooth σ)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include r in
theorem right_coset (g : G) (hg : g ∉ H) : g * ε ∈ H := by
  have h := H.inv_mem (r.coset g⁻¹ (fun h => hg (H.inv_mem_iff.mp h)))
  rwa [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right r.sq] at h

/-- The section supported on the identity component with prescribed value at one. -/
def supported (ho : IsOpen (H : Set G)) (hs : IsSmooth σ) :
    σ.IntertwiningMap ((smoothInduced H σ).comp H.subtype) where
  toFun x := (unitFunction H ho σ hs x).val
  map_add' x y := congrArg Subtype.val (map_add (unitMap H ho σ hs) x y)
  map_smul' c x := congrArg Subtype.val (map_smul (unitMap H ho σ hs) c x)
  isIntertwining' h := LinearMap.ext fun x =>
    congrArg Subtype.val (Representation.IntertwiningMap.isIntertwining _ _ (unitMap H ho σ hs) h x)

/-- The two evaluations give coordinates for induction from the open subgroup. -/
def values (ε : G) (σ : Representation ℂ H V) : SmoothFunctions H σ →ₗ[ℂ] V × V where
  toFun f := (eval H σ f 1, eval H σ f ε)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include r ho hs in
theorem supported_values (a b : V) :
    values ε σ (supported ho hs a + smoothInduced H σ ε (supported ho hs b)) = (a,b) := by
  have hz (x : V) : eval H σ (supported ho hs x) ε = 0 := by
    change eval H σ (unitFunction H ho σ hs x).val ε = _
    rw [eval_unitFunction, dite_eq_right r.outside]
  have he (x : V) : eval H σ (supported ho hs x) 1 = x := eval_unitFunction_one H ho σ hs x
  change (eval H σ (supported ho hs a) 1 + eval H σ (supported ho hs b) (1 * ε),
    eval H σ (supported ho hs a) ε + eval H σ (supported ho hs b) (ε * ε)) = _
  rw [one_mul, r.sq, he, he, hz, hz, add_zero, zero_add]

omit [IsTopologicalGroup G] in
include r in
theorem values_injective (σ : Representation ℂ H V) : Function.Injective (values ε σ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have h₁ : eval H σ f 1 = 0 := congrArg Prod.fst hf
  have hε : eval H σ f ε = 0 := congrArg Prod.snd hf
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change eval H σ f g = 0
  have hc (h : H) (x : G) : eval H σ f (h.val * x) = σ h (eval H σ f x) := f.val.property h x
  by_cases hg : g ∈ H
  · simpa only [mul_one, h₁, map_zero] using hc ⟨g, hg⟩ 1
  · simpa only [mul_assoc, r.sq, mul_one, hε, map_zero] using hc ⟨g * ε, r.right_coset g hg⟩ ε

include r in
theorem induced_pieces (ho : IsOpen (H : Set G)) (hs : IsSmooth σ) :
    Tempered.ConjugatePieces H ε (smoothInduced H σ) σ (supported ho hs) := by
  let j := (supported ho hs).toLinearMap
  let L := j.coprod (smoothInduced H σ ε ∘ₗ j)
  have hi : Function.LeftInverse (values ε σ) L := fun ⟨a,b⟩ => r.supported_values ho hs a b
  exact ⟨hi.injective, fun f => ⟨values ε σ f, r.values_injective σ (hi _)⟩⟩

/-- A conjugate pair can be realized by induction from either summand. -/
def inductionEquiv (r : Reflection H ε) (ho : IsOpen (H : Set G)) (hs : IsSmooth σ)
    {j : σ.IntertwiningMap (ρ.comp H.subtype)} (hj : Tempered.ConjugatePieces H ε ρ σ j) :
    (smoothInduced H σ).Equiv ρ := by
  let L := (j.toLinearMap.coprod (ρ ε ∘ₗ j.toLinearMap)).comp (values ε σ)
  have hsur : Function.Surjective (values ε σ) := by
    rintro ⟨a,b⟩
    exact ⟨_, r.supported_values ho hs a b⟩
  have hv : Function.Bijective (values ε σ) := ⟨r.values_injective σ, hsur⟩
  have hL : Function.Bijective L := by
    unfold Tempered.ConjugatePieces at hj
    exact hj.comp hv
  refine Representation.Equiv.mk (LinearEquiv.ofBijective L hL) fun g => LinearMap.ext fun f => ?_
  have hc (h : H) (x : G) :
      j (eval H σ f (h.val * x)) = ρ h.val (j (eval H σ f x)) := by
    have he : eval H σ f (h.val * x) = σ h (eval H σ f x) := f.val.property h x
    rw [he, j.isIntertwining]
    rfl
  change j (eval H σ f (1 * g)) + ρ ε (j (eval H σ f (ε * g))) =
    ρ g (j (eval H σ f 1) + ρ ε (j (eval H σ f ε)))
  rw [one_mul, map_add]
  by_cases hg : g ∈ H
  · have h₁ := hc ⟨g, hg⟩ 1
    have h₂ := hc ⟨ε * g * ε, r.right_coset (ε * g)
      (fun h => r.outside ((H.mul_mem_cancel_right hg).mp h))⟩ ε
    simp only [mul_assoc, r.sq, mul_one] at h₁ h₂
    rw [h₁, h₂, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, r.sq, one_mul,
      map_mul, Module.End.mul_apply]
  · have h₁ := hc ⟨g * ε, r.right_coset g hg⟩ ε
    have h₂ := hc ⟨ε * g, r.coset g hg⟩ 1
    simp only [mul_assoc, r.sq, mul_one] at h₁ h₂
    rw [h₁, h₂, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, r.sq, one_mul,
      map_mul, Module.End.mul_apply, add_comm]

/-- Include the first summand through an equivalence with an induced model. -/
def through (ho : IsOpen (H : Set G)) (hs : IsSmooth σ) (e : (smoothInduced H σ).Equiv ρ) :
    σ.IntertwiningMap (ρ.comp H.subtype) where
  toLinearMap := e.toLinearMap.comp (supported ho hs).toLinearMap
  isIntertwining' h := by
    ext x
    change e (supported ho hs (σ h x)) = ρ h.val (e (supported ho hs x))
    rw [(supported ho hs).isIntertwining]
    exact LinearMap.congr_fun (e.isIntertwining' h.val) (supported ho hs x)

include r in
theorem through_pieces (ho : IsOpen (H : Set G)) (hs : IsSmooth σ)
    (e : (smoothInduced H σ).Equiv ρ) :
    Tempered.ConjugatePieces H ε ρ σ (through ho hs e) := by
  have h := r.induced_pieces ho hs
  unfold Tempered.ConjugatePieces at h ⊢
  let j := (supported ho hs).toLinearMap
  have he : (through ho hs e).toLinearMap.coprod (ρ ε ∘ₗ (through ho hs e).toLinearMap) =
      e.toLinearMap.comp (j.coprod (smoothInduced H σ ε ∘ₗ j)) := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change e (j x) + ρ ε (e (j y)) = e (j x + smoothInduced H σ ε (j y))
    rw [map_add]
    exact congrArg (e (j x) + ·) (LinearMap.congr_fun (e.isIntertwining' ε) (j y)).symm
  rw [he]
  exact e.toLinearEquiv.bijective.comp h

variable {P Q : Subgroup G}

/-- If the inducing group meets both components, restriction is induction
from its intersection with the identity component. -/
def coveredEquiv (r : Reflection H ε) (ho : IsOpen (H : Set G))
    (hp : ¬P ≤ H) (π : Representation ℂ P V) :
    Representation.Equiv ((smoothInduced P π).comp H.subtype)
      (smoothInduced (P.subgroupOf H) (π.comp (H.subtype.subgroupComap P))) := by
  refine openSubgroupInductionEquiv P ⟨H, ho⟩ π ?_
  intro g
  by_cases hg : g ∈ H
  · exact ⟨1, ⟨g,hg⟩, (one_mul g).symm⟩
  obtain ⟨p, hP, hn⟩ := Set.not_subset.mp hp
  have hmem : p⁻¹ * g ∈ H := by
    have hh := H.mul_mem (H.inv_mem (r.coset p hn)) (r.coset g hg)
    rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hh
  exact ⟨⟨p,hP⟩, ⟨_,hmem⟩, (mul_inv_cancel_left p g).symm⟩

/-- Induction to an intermediate subgroup, retaining the original
coefficient representation, including any normalization. -/
abbrev inner (hQ : Q ≤ H) (τ : Representation ℂ Q V) :=
  smoothInduced (Q.subgroupOf H) (τ.comp (Subgroup.subgroupOfEquivOfLe hQ).toMonoidHom)

/-- When the inducing subgroup lies inside the open component, the first
summand consists of sections extended by zero. -/
def stageInclusion (ho : IsOpen (H : Set G)) (hQ : Q ≤ H) (τ : Representation ℂ Q V) :
    (inner hQ τ).IntertwiningMap ((smoothInduced Q τ).comp H.subtype) :=
  through ho (smoothInduced_smooth _ _) (smoothStagesEquiv Q H hQ τ)

open Classical in
theorem stageInclusion_eval (ho : IsOpen (H : Set G)) (hQ : Q ≤ H) (τ : Representation ℂ Q V)
    (f : SmoothFunctions (Q.subgroupOf H) (τ.comp (Subgroup.subgroupOfEquivOfLe hQ).toMonoidHom))
    (x : G) :
    eval Q τ (stageInclusion ho hQ τ f) x =
      if h : x ∈ H then eval _ _ f ⟨x, h⟩ else 0 := by
  change eval _ _ (eval H (inner hQ τ)
    (unitFunction H ho (inner hQ τ) (smoothInduced_smooth _ _) f).val x) 1 = _
  rw [eval_unitFunction]
  by_cases hx : x ∈ H
  · rw [dite_eq_left hx, dite_eq_left hx]
    change eval _ _ f (1 * (⟨x,hx⟩ : H)) = _
    rw [one_mul]
  · rw [dite_eq_right hx, dite_eq_right hx]
    rfl

include r in
theorem stage_pieces (ho : IsOpen (H : Set G)) (hQ : Q ≤ H) (τ : Representation ℂ Q V) :
    Tempered.ConjugatePieces H ε (smoothInduced Q τ) (inner hQ τ) (stageInclusion ho hQ τ) :=
  r.through_pieces ho (smoothInduced_smooth _ _) (smoothStagesEquiv Q H hQ τ)

include r ho in
theorem stage_finrank {U : Subgroup G} {χ : U →* ℂˣ} (hU : U ≤ H)
    (hc : Outer.Preserves ε U χ) (hQ : Q ≤ H) (τ : Representation ℂ Q V)
    [Module.Finite ℂ (componentSpace hU χ (inner hQ τ))] :
    Module.finrank ℂ (Whittaker.functionals U χ (smoothInduced Q τ)) =
      2 * Module.finrank ℂ (componentSpace hU χ (inner hQ τ)) :=
  Component.finrank hU hc (r.stage_pieces ho hQ τ) r.sq

/-- When the intermediate coefficient representation is itself a pair,
induction from the smaller subgroup realizes the full induced model. -/
def flatten {δ : P} (hP : Q ≤ P) (rp : Reflection (Q.subgroupOf P) δ)
    (hop : IsOpen ((Q.subgroupOf P) : Set P))
    (τ : Representation ℂ Q V)
    (hsτ : IsSmooth (τ.comp (Subgroup.subgroupOfEquivOfLe hP).toMonoidHom))
    {π : Representation ℂ P W}
    {j : Representation.IntertwiningMap (τ.comp (Subgroup.subgroupOfEquivOfLe hP).toMonoidHom)
      (π.comp (Q.subgroupOf P).subtype)}
    (hj : Tempered.ConjugatePieces (Q.subgroupOf P) δ π
      (τ.comp (Subgroup.subgroupOfEquivOfLe hP).toMonoidHom) j) :
    (smoothInduced Q τ).Equiv (smoothInduced P π) :=
  (smoothStagesEquiv Q P hP τ).symm.trans
    (smoothInducedEquiv P (rp.inductionEquiv hop hsτ hj))

end Langlands.Endoscopy.GenericIntertwining.Component.Reflection
