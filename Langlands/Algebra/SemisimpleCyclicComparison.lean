import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.RestrictScalars

/-! # Comparing cyclic semisimple modules with commutative endomorphism ring -/

noncomputable section

namespace Langlands.CyclicComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LinearMap

variable {R V N : Type*} [Ring R] [IsSemisimpleRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N]

private theorem generalized_inverse (f : V →ₗ[R] N) :
    ∃ h : N →ₗ[R] V, ∀ x, f (h (f x)) = f x := by
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property f.rangeRestrict
    f.surjective_rangeRestrict LinearMap.id
  obtain ⟨h, hh⟩ := IsSemisimpleModule.extension_property (range f).subtype
    (range f).subtype_injective s
  refine ⟨h, fun x => ?_⟩
  have he : h (f x) = s (f.rangeRestrict x) := DFunLike.congr_fun hh (f.rangeRestrict x)
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict x))

/-- A cyclic Artinian module with commutative endomorphism ring embeds in
any module whose annihilator is contained in its own. -/
theorem exists_embedding [IsArtinian R V] (v : V) (hv : ∀ x, ∃ a : R, a • v = x)
    (hc : ∀ f g : V →ₗ[R] V, ∀ x, f (g x) = g (f x))
    (hker : ∀ a : R, (∀ y : N, a • y = 0) → a • v = 0) :
    ∃ f : V →ₗ[R] N, Function.Injective f := by
  let ev : R →ₗ[R] V := LinearMap.id.smulRight v
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property ev hv LinearMap.id
  obtain ⟨_, ⟨f, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal
    (Set.range (fun f : V →ₗ[R] N => ker f)) ⟨_, 0, rfl⟩
  obtain ⟨h, hh⟩ := generalized_inverse f
  refine ⟨f, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro x hx
  have hz (g : V →ₗ[R] N) : g x = 0 := by
    let F := f + g - f.comp (h.comp g)
    have hF (y) : F y = f y + g y - f (h (g y)) := rfl
    have hle : ker F ≤ ker f := by
      intro y hy
      change F y = 0 at hy
      have he := congrArg (fun z => f (h z)) hy
      simp only [hF, map_sub, map_add, hh, add_sub_cancel_right, map_zero] at he
      exact he
    have hFx : F x = 0 := le_of_eq (hle.eq_of_not_lt (hmin _ ⟨F, rfl⟩)).symm
      (show x ∈ ker f from hx)
    rw [hF, hx, zero_add, sub_eq_zero] at hFx
    have he := hc (h.comp f) (h.comp g) x
    simp only [comp_apply, hx, map_zero] at he
    have he' := congrArg f he
    rw [hh, map_zero] at he'
    exact hFx.trans he'
  have ha : s x • v = x := DFunLike.congr_fun hs x
  exact ha.symm.trans (hker (s x) fun y => hz (s.smulRight y))

section
variable {K A X Y : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- A cyclic vector and commutativity of the linear centralizer. -/
structure CyclicModel (ρ : A →ₐ[K] Module.End K X) where
  vector : X
  cyclic : ∀ x, ∃ a : A, ρ a vector = x
  commutative : ∀ f g : Module.End K X,
    (∀ a x, f (ρ a x) = ρ a (f x)) → (∀ a x, g (ρ a x) = ρ a (g x)) →
    ∀ x, f (g x) = g (f x)

private theorem tower (ρ : A →ₐ[K] Module.End K X) :
    letI := Module.compHom X ρ.toRingHom
    IsScalarTower K A X := by
  let := Module.compHom X ρ.toRingHom
  exact ⟨fun k a x => show ρ (k • a) x = k • ρ a x by rw [map_smul]; rfl⟩

/-- Equal finite dimensions and containment of annihilators suffice for
an isomorphism when the source has a cyclic model over a semisimple ring. -/
theorem CyclicModel.exists_equiv [IsSemisimpleRing A] [FiniteDimensional K X]
    [FiniteDimensional K Y] {ρ : A →ₐ[K] Module.End K X} (m : CyclicModel ρ)
    (τ : A →ₐ[K] Module.End K Y) (hdim : Module.finrank K X = Module.finrank K Y)
    (hker : ∀ a, τ a = 0 → ρ a = 0) :
    ∃ e : X ≃ₗ[K] Y, ∀ a x, e (ρ a x) = τ a (e x) := by
  let := Module.compHom X ρ.toRingHom
  let := Module.compHom Y τ.toRingHom
  let : IsScalarTower K A X := tower ρ
  let : IsScalarTower K A Y := tower τ
  have : IsArtinian A X := isArtinian_of_tower K (inferInstance : IsArtinian K X)
  obtain ⟨f, hf⟩ := exists_embedding (R := A) (N := Y) m.vector m.cyclic
    (fun f g => m.commutative (f.restrictScalars K) (g.restrictScalars K)
      (fun a x => f.map_smul a x) (fun a x => g.map_smul a x))
    (fun a h => DFunLike.congr_fun (hker a (LinearMap.ext h)) m.vector)
  exact ⟨linearEquivOfInjective (f.restrictScalars K) hf hdim, fun a x => f.map_smul a x⟩

end
end Langlands.CyclicComparison
