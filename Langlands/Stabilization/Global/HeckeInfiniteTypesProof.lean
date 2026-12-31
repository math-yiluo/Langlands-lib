import Langlands.Stabilization.Global.HeckeInfiniteTypes
import Langlands.Endoscopy.Archimedean.CompactOrbitsProof
import Langlands.Global.AdelicGroupPolish

/-! # Finite compact types under restriction to infinity and extension by a level -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.FiniteVectors
open Langlands.Endoscopy.Archimedean.CompactTransfer

namespace Langlands.Stabilization.Global
namespace HeckeData

private theorem finite_transpose {X Y : Type} (u : X → Y → ℂ)
    (E : Submodule ℂ (Y → ℂ)) (fin : FiniteDimensional ℂ E) (mem : ∀ x, u x ∈ E) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun y x => u x y)) := by
  let p : (E →ₗ[ℂ] ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun l x => l ⟨u x, mem x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range p)
  apply Submodule.span_le.mpr
  rintro _ ⟨y, rfl⟩
  exact ⟨(LinearMap.proj y).comp E.subtype, rfl⟩

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (D : HeckeData F G)
local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "Ad" => AdelicGroupPoints F G

private theorem restrict_twist (sep : D.SeparatedInfinity) :
    ∃ θ : Ai ≃ₜ* Ai, ∀ x, θ (infinite F G x) = infinite F G (D.θ x) := by
  have eq (x : Ad) : D.θ (ofInfinite F G (infinite F G x)) =
      ofInfinite F G (infinite F G (D.θ x)) := by
    simpa only [mix, map_one, ← ofInfinite_eq_pair] using sep.twist x 1
  refine ⟨{ toFun := fun a => infinite F G (D.θ (ofInfinite F G a))
            invFun := fun a => infinite F G (D.θ.symm (ofInfinite F G a))
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_
            continuous_toFun := (infinite F G).continuous.comp
              (D.θ.continuous.comp (ofInfinite F G).continuous)
            continuous_invFun := (infinite F G).continuous.comp
              (D.θ.symm.continuous.comp (ofInfinite F G).continuous) }, ?_⟩
  · intro a
    dsimp only
    rw [← eq, D.θ.symm_apply_apply, infinite_ofInfinite, infinite_ofInfinite]
  · intro a
    dsimp only
    rw [eq, D.θ.apply_symm_apply, infinite_ofInfinite, infinite_ofInfinite]
  · intro a b
    simp only [map_mul]
  · intro x
    change infinite F G (D.θ (ofInfinite F G (infinite F G x))) = _
    rw [eq, infinite_ofInfinite]

private theorem slices_finite (hm : Langlands.CompactIwasawa.IsMaximalCompact D.K)
    (τ : Ai ≃ₜ* Ai) (center : D.X = ⊥) (sep : D.SeparatedInfinity)
    (align : ∀ x, τ (infinite F G x) = infinite F G (D.θ x))
    (σ : Symmetries F G) (u : Ai → ℂ) (hu : u ∈ D.infiniteTests σ) :
    u ∈ smoothCompact F G ∧ IsFiniteVector (D.componentTests hm τ).left u ∧ IsFiniteVector (D.componentTests hm τ).right u := by
  induction hu using Submodule.span_induction with
  | zero => exact ⟨Submodule.zero_mem _, isFiniteVector_zero _, isFiniteVector_zero _⟩
  | add _ _ _ _ ha hb =>
    exact ⟨Submodule.add_mem _ ha.1 hb.1, ha.2.1.add hb.2.1, ha.2.2.add hb.2.2⟩
  | smul a _ _ ha =>
    exact ⟨Submodule.smul_mem _ a ha.1, ha.2.1.smul a, ha.2.2.smul a⟩
  | mem _ hx =>
    obtain ⟨f, t, rfl⟩ := hx
    obtain ⟨hs, ⟨C, hC, hsupp⟩, _, b, hl, hr, _⟩ := f.property.1
    have eq (a : Ai) : D.θ (ofInfinite F G a) = ofInfinite F G (τ a) := by
      simpa only [mix, map_one, ← ofInfinite_eq_pair, ← align, infinite_ofInfinite]
        using sep.twist (ofInfinite F G a) 1
    have inc : Continuous (fun a : Ai => (a, t)) := continuous_id.prodMk continuous_const
    have hct := (continuous_pair F G).comp inc
    have hcont := hs.1.comp hct
    refine ⟨⟨hcont,
      hs.2.1 t, ?_⟩, ?_, ?_⟩
    · have hc := hC.image (infinite F G).continuous
      refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hc.isClosed)
      intro a ha
      obtain ⟨y, hy, z, he⟩ := hsupp (pair F G a t) ha
      have hz : z.val = 1 := show z.val ∈ (⊥ : Subgroup Ad) from center ▸ z.property
      rw [hz, mul_one] at he
      exact ⟨y, hy, he ▸ infinite_pair F G a t⟩
    · apply finite_transpose (fun a (k : D.K) => f.val (pair F G (k.val⁻¹ * a) t)) b.coeff b.finite
      intro a
      convert hl (pair F G a t) using 1
      funext k
      rw [← map_inv, ofInfinite_eq_pair, pair_mul, one_mul]
    · apply finite_transpose (fun a (k : D.K) => f.val (pair F G (a * τ k.val) t)) b.coeff b.finite
      intro a
      convert hr (pair F G a t) using 1
      funext k
      rw [eq, ofInfinite_eq_pair, pair_mul, mul_one]

private theorem extend_infinite (hm : Langlands.CompactIwasawa.IsMaximalCompact D.K)
    (τ : Ai ≃ₜ* Ai) (center : D.X = ⊥) (sep : D.SeparatedInfinity)
    (align : ∀ x, τ (infinite F G x) = infinite F G (D.θ x))
    (h : Ai → ℂ) (hsmooth : h ∈ smoothCompact F G)
    (hl : IsFiniteVector (D.componentTests hm τ).left h) (hr : IsFiniteVector (D.componentTests hm τ).right h) :
    h ∈ D.infiniteTests (fun _ => .refl _) := by
  obtain ⟨hc, hp, hcompact⟩ := hsmooth
  have hfi (k : Ai) : finite F G (D.θ (ofInfinite F G k)) = 1 := by
    have e := congrArg (finite F G) (sep.twist (ofInfinite F G k) 1)
    simpa only [mix, map_one, infinite_ofInfinite, ← ofInfinite_eq_pair, finite_ofInfinite] using e
  have hif (l : Af) : infinite F G (D.θ (ofFinite F G l)) = 1 := by
    rw [← align, infinite_ofFinite, map_one]
  let U := D.Kf
  let ind := (U : Set (FiniteAdelicGroupPoints F G)).indicator (fun _ => (1 : ℂ))
  have hi : Continuous ind := U.isClopen.continuous_indicator continuous_const
  have same {x y : FiniteAdelicGroupPoints F G} (hxy : x ∈ U ↔ y ∈ U) : ind x = ind y := by
    by_cases hx : x ∈ U
    · simp [ind, hx, hxy.mp hx]
    · simp [ind, hx, mt hxy.mpr hx]
  let f (x : AdelicGroupPoints F G) := h (infinite F G x) * ind (finite F G x)
  have hsm : IsAdelicSmoothFunction F G f := by
    refine ⟨(hc.comp (infinite F G).continuous).mul (hi.comp (finite F G).continuous), ?_,
      U.toSubgroup, U.isOpen, ?_⟩
    · intro b
      have he : functionInfiniteSlice F G f b = ind b • h := by
        funext a
        simp only [functionInfiniteSlice, f, infinite_pair, finite_pair, Pi.smul_apply, smul_eq_mul,
          mul_comm]
      rw [he]
      exact Submodule.smul_mem _ _ hp
    · intro l hl x
      have eq := same (show finite F G x * l ∈ U ↔ finite F G x ∈ U from
        U.mul_mem_cancel_right hl)
      simp only [f, map_mul, infinite_ofFinite, mul_one, finite_ofFinite, eq]
  have hsup : HasCompactSupport f := by
    have cu : IsCompact (U : Set Af) := D.compact_finite
    have hb := (split F G).toHomeomorph.isCompact_preimage.mpr (hcompact.prod cu)
    refine hb.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hb.isClosed)
    intro x hx
    obtain ⟨hi', hf'⟩ := mul_ne_zero_iff.mp (show f x ≠ 0 from hx)
    exact ⟨subset_tsupport _ hi', by
      change finite F G x ∈ U
      simpa [ind, Set.indicator] using hf'⟩
  have hf : f ∈ D.space := by
    refine ⟨hsm, ⟨tsupport f, hsup, fun x hx => ⟨x, subset_tsupport _ hx, 1, mul_one x⟩⟩,
      ?_, ?_⟩
    · intro x z
      have hz : z = 1 := Subtype.ext (show z.val ∈ (⊥ : Subgroup (AdelicGroupPoints F G)) from
        center ▸ z.property)
      simp [hz]
    · let t := (finite F G).toMonoidHom.comp
        (D.θ.toMulEquiv.toMonoidHom.comp (ofFinite F G).toMonoidHom)
      have ht : Continuous t := (finite F G).continuous.comp
        (D.θ.continuous.comp (ofFinite F G).continuous)
      let L (a : Ai) (k : D.K) := h (k.val⁻¹ * a)
      let R (a : Ai) (k : D.K) := h (a * τ k.val)
      let E := Submodule.span ℂ (Set.range L)
      let B := Submodule.span ℂ (Set.range R)
      have : FiniteDimensional ℂ E := finite_transpose (fun k => (D.componentTests hm τ).left k h)
        (orbitSpan (D.componentTests hm τ).left h) hl (fun k => action_mem_orbitSpan _ k _)
      have : FiniteDimensional ℂ B := finite_transpose (fun k => (D.componentTests hm τ).right k h)
        (orbitSpan (D.componentTests hm τ).right h) hr (fun k => action_mem_orbitSpan _ k _)
      refine ⟨⟨E ⊔ B, by infer_instance, U ⊓ U.comap t ht, inf_le_left⟩, ?_, ?_, ?_, ?_⟩
      · intro x
        apply Submodule.mem_sup_left
        have e : L (infinite F G x) ∈ E := Submodule.subset_span ⟨_, rfl⟩
        convert E.smul_mem (ind (finite F G x)) e using 1
        funext k
        simp only [f, map_mul, map_inv, infinite_ofInfinite, finite_ofInfinite, inv_one,
          one_mul, Pi.smul_apply, smul_eq_mul, L, mul_comm]
      · intro x
        apply Submodule.mem_sup_right
        have e : R (infinite F G x) ∈ B := Submodule.subset_span ⟨_, rfl⟩
        convert B.smul_mem (ind (finite F G x)) e using 1
        funext k
        simp only [f, map_mul, ← align, infinite_ofInfinite, hfi, mul_one, Pi.smul_apply,
          smul_eq_mul, R, mul_comm]
      · intro k hk x
        have eq := same (show k * finite F G x ∈ U ↔ finite F G x ∈ U from U.mul_mem_cancel_left hk.1)
        simp only [f, map_mul, infinite_ofFinite, finite_ofFinite, one_mul, eq]
      · intro k hk x
        have eq := same (show finite F G x * finite F G (D.θ (ofFinite F G k)) ∈ U ↔
            finite F G x ∈ U from U.mul_mem_cancel_right hk.2)
        simp only [f, map_mul, hif, mul_one, eq]
  have hs : f ∈ D.symmetric (fun _ => .refl _) := by
    refine ⟨hf, fun v x y e t => congrArg f (ext_atPlace F G ?_)⟩
    intro w
    by_cases hw : w = v
    · subst w
      exact e
    · exact t w hw
  refine Submodule.subset_span ⟨⟨f, hs⟩, 1, ?_⟩
  funext a
  change h a = f (pair F G a 1)
  simp [f, ind]

end HeckeData
open HeckeData

theorem heckeInfiniteTypes : HeckeInfiniteTypesStatement := by
  intro F _ _ G _ D hm center sep
  obtain ⟨τ, align⟩ := restrict_twist D sep
  let A := D.componentTests hm τ
  have incl (σ : Symmetries F G) : D.infiniteTests σ ≤ A.test :=
    fun u hu => (slices_finite D hm τ center sep align σ u hu).1
  refine ⟨τ, align, ?_, Submodule.inclusion (incl _), fun _ => rfl, ?_⟩
  · intro σ
    refine ⟨Submodule.inclusion (incl σ), fun _ => rfl, fun f => ?_⟩
    exact (finite_test_iff A _).mpr (slices_finite D hm τ center sep align σ f f.property).2
  · intro g
    constructor
    · rintro ⟨f, rfl⟩
      exact (finite_test_iff A _).mpr (slices_finite D hm τ center sep align _ f f.property).2
    · intro hg
      obtain ⟨hl, hr⟩ := (finite_test_iff A g).mp hg
      exact ⟨⟨g.val, extend_infinite D hm τ center sep align g.val g.property hl hr⟩, rfl⟩

end Langlands.Stabilization.Global
