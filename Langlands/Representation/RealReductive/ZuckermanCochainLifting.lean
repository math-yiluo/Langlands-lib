import Langlands.Representation.RealReductive.ZuckermanCohomology
import Langlands.Representation.CompactFiniteTensorRepresentation

/-! # Equivariant lifts of relative cohomology classes and coboundaries -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair
open Langlands.Representation (HasContinuousFiniteOrbits)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K E M N : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- An equivariant map to the image of a semisimple representation lifts equivariantly. -/
theorem lift_of_semisimple (τ : Representation ℂ K E) (σ : Representation ℂ K M)
    [σ.IsSemisimpleRepresentation] (δ : Representation ℂ K N)
    (p : M →ₗ[ℂ] N) (hp : ∀ g m, p (σ g m) = δ g (p m))
    (f : E →ₗ[ℂ] N) (hf : ∀ g e, f (τ g e) = δ g (f e))
    (hr : ∀ e, f e ∈ LinearMap.range p) :
    ∃ r : E →ₗ[ℂ] M, (∀ g e, r (τ g e) = σ g (r e)) ∧ ∀ e, p (r e) = f e := by
  let S : Subrepresentation σ := ⟨LinearMap.ker p, by
    intro g m hm
    rw [LinearMap.mem_ker, hp, LinearMap.mem_ker.mp hm, map_zero]⟩
  obtain ⟨C, hC⟩ := exists_isCompl S
  have hsup : LinearMap.ker p ⊔ C.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hC.sup_eq_top
  have hinf : C.toSubmodule ⊓ LinearMap.ker p = ⊥ :=
    congrArg Subrepresentation.toSubmodule hC.symm.inf_eq_bot
  have hinj : Set.InjOn p C.toSubmodule :=
    LinearMap.disjoint_ker_iff_injOn.mp (disjoint_iff_inf_le.mpr hinf.le)
  have he (e : E) : ∃ m ∈ C.toSubmodule, p m = f e := by
    obtain ⟨x, hx⟩ := hr e
    have hx' : x ∈ LinearMap.ker p ⊔ C.toSubmodule := hsup ▸ Submodule.mem_top
    obtain ⟨y, hy, m, hm, rfl⟩ := Submodule.mem_sup.mp hx'
    exact ⟨m, hm, by simpa only [map_add, LinearMap.mem_ker.mp hy, zero_add] using hx⟩
  choose r hC' hr' using he
  let r' : E →ₗ[ℂ] M := {
    toFun := r
    map_add' x y := hinj (hC' _) (C.toSubmodule.add_mem (hC' x) (hC' y)) (by simp [hr'])
    map_smul' c x := hinj (hC' _) (C.toSubmodule.smul_mem c (hC' x)) (by simp [hr']) }
  exact ⟨r', fun g e => hinj (hC' _) (C.apply_mem_toSubmodule g (hC' e))
    (by rw [hr', hf, hp, ← hr' e]; rfl), hr'⟩

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {π : L →ₗ⁅ℂ⁆ Module.End ℂ M}
  (s : LieSubalgebra ℂ L) (q : ℕ) {σ : Representation ℂ K M}
  (hσ : ∀ Y g m, π Y (σ g m) = σ g (π Y m))

/-- Postcomposition by the group action on a stable space of alternating maps. -/
def cochainAction (σ : Representation ℂ K M) (S : Submodule ℂ (L [⋀^Fin q]→ₗ[ℂ] M))
    (hS : ∀ g f, f ∈ S → (σ g).compAlternatingMap f ∈ S) : Representation ℂ K S where
  toFun g := ((σ g).compAlternatingMapₗ ℂ).restrict (hS g)
  map_one' := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (AlternatingMap.ext fun x => show σ 1 (z.val x) = z.val x by simp)
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (AlternatingMap.ext fun x =>
      show σ (g * h) (z.val x) = σ g (σ h (z.val x)) by simp)

section Compact

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {I : Type*} [LieRing I] [LieAlgebra ℂ I] {d : I →ₗ⁅ℂ⁆ Module.End ℂ M}
  {P : HarishChandraPair K I} [FiniteDimensional ℂ L]

theorem cochainAction_semisimple (h : P.IsGKModule σ d)
    (S : Submodule ℂ (L [⋀^Fin q]→ₗ[ℂ] M))
    (hS : ∀ g f, f ∈ S → (σ g).compAlternatingMap f ∈ S) :
    (cochainAction q σ S hS).IsSemisimpleRepresentation := by
  let b := Module.finBasis ℂ L
  let J := Fin q → Fin (Module.finrank ℂ L)
  let σ' := piRepresentation (V := fun _ : J => M) (fun _ => σ)
  let d' := piLieAction (V := fun _ : J => M) (fun _ => d)
  have h' : P.IsGKModule σ' d' := IsGKModule.pi P (fun _ => h)
  let e : (cochainAction q σ S hS).IntertwiningMap σ' := {
    toLinearMap := {
      toFun z j := z.val fun i => b (j i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    isIntertwining' _ := rfl }
  have he : Function.Injective e := by
    intro z w hzw
    exact Subtype.ext (Module.Basis.ext_alternating b fun j _ => congrFun hzw j)
  obtain ⟨r, hr⟩ := e.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  refine HasContinuousFiniteOrbits.isSemisimple ⟨fun z => ?_, fun z ℓ => ?_⟩
  · exact (FiniteVectors.isFiniteVector_map_iff e he z).mp (h'.1 (e z))
  · have heq : (fun g => ℓ (cochainAction q σ S hS g z)) =
        fun g => (ℓ.comp r) (σ' g (e z)) := by
      funext g
      exact congrArg ℓ (LinearMap.congr_fun hr (cochainAction q σ S hS g z)).symm
    rw [heq]
    exact h'.2.1 (e z) (ℓ.comp r)

/-- An equivariant family of cohomology classes admits an equivariant family of cocycle
representatives. -/
theorem lift_classes (h : P.IsGKModule σ d) (τ : Representation ℂ K E)
    (f : E →ₗ[ℂ] relativeLieAlgebraCohomology π s q)
    (hf : ∀ g e, f (τ g e) = inducedGroup q s σ hσ g (f e)) :
    ∃ r : E →ₗ[ℂ] relativeCocycles π s q,
      (∀ g e x, (r (τ g e)).val x = σ g ((r e).val x)) ∧
      ∀ e, (relativeCoboundaries π s q).mkQ (r e) = f e := by
  have hS (g : K) (z : L [⋀^Fin q]→ₗ[ℂ] M) (hz : z ∈ relativeCocycles π s q) :
      (σ g).compAlternatingMap z ∈ relativeCocycles π s q :=
    (onCocycles s q (σ g) (fun Y => hσ Y g) ⟨z, hz⟩).property
  let S := cochainAction q σ (relativeCocycles π s q) hS
  let : S.IsSemisimpleRepresentation := cochainAction_semisimple q h _ hS
  obtain ⟨r, hr, hp⟩ := lift_of_semisimple τ S (inducedGroup q s σ hσ)
    (relativeCoboundaries π s q).mkQ (fun _ _ => rfl) f hf
    (fun e => (relativeCoboundaries π s q).mkQ_surjective (f e))
  exact ⟨r, fun g e x => by rw [hr]; rfl, hp⟩

include hσ in
/-- An equivariant family of relative coboundaries of positive degree admits an
equivariant family of relative primitives. -/
theorem lift_boundaries (h : P.IsGKModule σ d) (τ : Representation ℂ K E)
    (f : E →ₗ[ℂ] relativeCocycles π s (q + 1))
    (hf : ∀ g e x, (f (τ g e)).val x = σ g ((f e).val x))
    (hb : ∀ e, f e ∈ relativeCoboundaries π s (q + 1)) :
    ∃ r : E →ₗ[ℂ] relativeCochains π s q,
      (∀ g e x, (r (τ g e)).val x = σ g ((r e).val x)) ∧
      ∀ e x, chevalleyEilenbergDifferential π q (r e).val x = (f e).val x := by
  have hS (g : K) (z : L [⋀^Fin q]→ₗ[ℂ] M) (hz : z ∈ relativeCochains π s q) :
      (σ g).compAlternatingMap z ∈ relativeCochains π s q :=
    postcompose_relative s q (σ g) (fun Y => hσ Y g) hz
  let S := cochainAction q σ (relativeCochains π s q) hS
  let : S.IsSemisimpleRepresentation := cochainAction_semisimple q h _ hS
  let W := piRepresentation (V := fun _ : Fin (q + 1) → L => M) (fun _ => σ)
  let p := (chevalleyEilenbergDifferential π q).comp (relativeCochains π s q).subtype
  let f' : E →ₗ[ℂ] ((Fin (q + 1) → L) → M) := {
    toFun e := (f e).val
    map_add' e e' := by rw [map_add]; rfl
    map_smul' c e := by rw [map_smul]; rfl }
  have hp (g : K) (z : relativeCochains π s q) : p (S g z) = W g (p z) :=
    funext (differential_postcompose q (σ g) (fun Y => hσ Y g) z.val)
  have hrange (e : E) : f' e ∈ LinearMap.range p := by
    obtain ⟨w, hw, hdw⟩ := hb e
    exact ⟨⟨w, hw⟩, hdw⟩
  obtain ⟨r, hr, he⟩ := lift_of_semisimple τ S W p hp f' (fun g e => funext (hf g e)) hrange
  exact ⟨r, fun g e x => by rw [hr]; rfl, fun e => congrFun (he e)⟩

end Compact

end Langlands.RealReductive.Zuckerman
