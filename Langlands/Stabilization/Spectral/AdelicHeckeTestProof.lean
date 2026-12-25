import Langlands.Stabilization.Spectral.AdelicHeckeTest

/-! # Comparison of the two ordinary adelic test spaces -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

private theorem finite_columns {X Y : Type} (u : X → Y → ℂ)
    (W : Submodule ℂ (Y → ℂ)) (hw : FiniteDimensional ℂ W) (hu : ∀ x, u x ∈ W) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun y x => u x y)) := by
  let M : (W →ₗ[ℂ] ℂ) →ₗ[ℂ] X → ℂ :=
    { toFun := fun l x => l ⟨u x, hu x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Submodule.finiteDimensional_of_le (S₂ := M.range) (Submodule.span_le.mpr ?_)
  rintro _ ⟨y, rfl⟩
  exact ⟨(LinearMap.proj y).comp W.subtype, rfl⟩

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {H : Langlands.Stabilization.Global.HeckeData F G}

local notation "A" => AdelicGroupPoints F G

private theorem central_trivial {J : Type} [Group J] {X : Subgroup J}
    (hX : X = ⊥) (z : X) : z = 1 :=
  Subtype.ext (show z.val ∈ (⊥ : Subgroup J) from hX ▸ z.property)

private theorem compact_of_compactMod {f : A → ℂ} (hX : H.X = ⊥)
    (hf : H.CompactMod f) : HasCompactSupport f := by
  obtain ⟨C, hc, h⟩ := hf
  refine HasCompactSupport.of_support_subset_isCompact hc ?_
  intro x hx
  obtain ⟨y, hy, z, rfl⟩ := h x hx
  rw [central_trivial hX z, Subgroup.coe_one, mul_one]
  exact hy

theorem IsUnitOff.biInvariant
    {L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))}
    {V : Finset (FinitePlace F)} {f : A → ℂ} (hf : IsUnitOff L V f)
    (t : A) (ht : t ∈ outside (G := G) L V) (x : A) :
    f (t * x) = f x ∧ f (x * t) = f x := by
  obtain ⟨u, rfl⟩ := hf
  let U := {y : A | ∀ p ∉ V, atPlace F G (.inr p) y ∈ L p}
  let g (y : A) := u (infinite F G y) (fun p => atPlace F G (.inr p.val) y)
  have hl : t * x ∈ U ↔ x ∈ U := by
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    rw [map_mul]
    exact (L p).toSubgroup.mul_mem_cancel_left (ht.2.2 p hp)
  have hr : x * t ∈ U ↔ x ∈ U := by
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    rw [map_mul]
    exact (L p).toSubgroup.mul_mem_cancel_right (ht.2.2 p hp)
  have hgl : g (t * x) = g x := by
    unfold g
    rw [map_mul, ht.1, one_mul]
    congr 1
    funext p
    rw [map_mul, ht.2.1 p p.property, one_mul]
  have hgr : g (x * t) = g x := by
    unfold g
    rw [map_mul, ht.1, mul_one]
    congr 1
    funext p
    rw [map_mul, ht.2.1 p p.property, mul_one]
  change U.indicator g (t * x) = U.indicator g x ∧ U.indicator g (x * t) = U.indicator g x
  by_cases hx : x ∈ U
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (hl.mpr hx),
      Set.indicator_of_mem (hr.mpr hx), hgl, hgr, and_self]
  · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (hl.not.mpr hx),
      Set.indicator_of_notMem (hr.not.mpr hx), and_self]

variable [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}

private theorem test_of_hecke (hθ : ∀ x, H.θ x = x) (hK : H.K = D.K)
    {f : A → ℂ} (hf : f ∈ H.space) (hc : HasCompactSupport f) :
    ∃ h : D.Test, h.val = f := by
  obtain ⟨hs, _, _, b, hl, hr, hL, _⟩ := hf
  refine ⟨⟨f, ⟨hs, hc, b.level.toSubgroup, b.level.isOpen, hL⟩, ?_, ?_⟩, rfl⟩
  · rw [← hK]
    apply finite_columns (fun x k => f (x * ofInfinite F G (k : H.K).val)) b.coeff b.finite
    intro x
    simpa only [hθ] using hr x
  · rw [← hK]
    apply finite_columns (fun x k => f (x * ofInfinite F G (k : H.K).val)⁻¹) b.coeff b.finite
    intro x
    simp only [mul_inv_rev]
    exact hl x⁻¹

private theorem hecke_of_test (hθ : ∀ x, H.θ x = x) (hK : H.K = D.K)
    (hX : H.X = ⊥) (f : D.Test) : f.val ∈ H.space := by
  obtain ⟨⟨hs, hc, L, ho, hl⟩, hr, hi⟩ := f.property
  refine ⟨hs, ⟨tsupport f.val, hc.isCompact, ?_⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨x, subset_tsupport _ hx, 1, mul_one _⟩
  · intro x z
    rw [central_trivial hX z]
    simp
  rw (occs := .pos [1]) [← hK] at hr hi
  let l (k : H.K) (x : A) := f.val (x * ofInfinite F G k.val)⁻¹
  let r (k : H.K) (x : A) := f.val (x * ofInfinite F G k.val)
  let B (v : H.K → A → ℂ) := Submodule.span ℂ (Set.range fun x k => v k x)
  let : FiniteDimensional ℂ (B l) := finite_columns l _ hi fun k => Submodule.subset_span ⟨k, rfl⟩
  let : FiniteDimensional ℂ (B r) := finite_columns r _ hr fun k => Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨U, hu, hu'⟩ := hs.2.2
  let J : OpenSubgroup (FiniteAdelicGroupPoints F G) := ⟨L ⊓ U, ho.inter hu⟩
  refine ⟨⟨B l ⊔ B r, inferInstance, J ⊓ H.Kf, inf_le_right⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    apply (le_sup_left : B l ≤ B l ⊔ B r)
    exact Submodule.subset_span ⟨x⁻¹, by simp only [l, mul_inv_rev, inv_inv]⟩
  · intro x
    apply (le_sup_right : B r ≤ B l ⊔ B r)
    simp only [hθ]
    exact Submodule.subset_span ⟨x, rfl⟩
  · exact fun k hk => hl k hk.1.1
  · intro k hk x
    rw [hθ]
    exact hu' k hk.1.2 x

theorem adelicHeckeTest : AdelicHeckeTestStatement := by
  intro F _ _ G _ _ D H hθ hK f
  refine ⟨test_of_hecke hθ hK, fun hX => ?_⟩
  have he : f ∈ H.space ↔ ∃ h : D.Test, h.val = f := by
    refine ⟨fun hf => test_of_hecke hθ hK hf (compact_of_compactMod hX hf.2.1), ?_⟩
    rintro ⟨h, rfl⟩
    exact hecke_of_test hθ hK hX h
  refine ⟨he, fun L V hu => ⟨fun hf => he.mp hf.1, fun hf => ⟨he.mpr hf, ?_⟩⟩⟩
  intro t ht x
  rw [hθ]
  exact hu.biInvariant t ht x

end Langlands.Stabilization.Spectral
