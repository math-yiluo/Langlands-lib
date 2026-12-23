import Langlands.Covering.KazhdanPatterson.KPTraceSpinSymmetry

/-! # The spherical part of a positive spin radial function -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson.RealSpinCover
open Langlands.Archimedean
open scoped CompactlySupported Matrix.Norms.Operator Pointwise

variable {m : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (C : RealSpinCover m G)
local notation "GL" => (Langlands.GeneralLinear m ℝ)
local notation "K" => (unitaryCompact ℝ m)
local notation "p" => (C.polarLift C.covering)

/-- Strip off the lifted orthogonal factor of any preimage of the matrix. -/
def radialSection (x : GL) : G :=
  (p (C.surjective x).choose)⁻¹ * (C.surjective x).choose

theorem radialSection_proj (g : G) : C.radialSection (C.proj g) = (p g)⁻¹ * g := by
  let a := (C.surjective (C.proj g)).choose
  have ha : C.proj a = C.proj g := (C.surjective (C.proj g)).choose_spec
  have hk : a * g⁻¹ ∈ C.orthogonal := by
    change C.proj (a * g⁻¹) ∈ K
    rw [map_mul, map_inv, ha, mul_inv_cancel]
    exact (K).one_mem
  have h := C.polarLift_orthogonal_mul C.covering _ g 1
    (C.mem_orthogonal.mp hk) (C.mem_orthogonal.mp C.orthogonal.one_mem)
  rw [mul_one, inv_mul_cancel_right, mul_one] at h
  change (p a)⁻¹ * a = _
  rw [h]
  group

theorem continuous_radialSection : Continuous C.radialSection := by
  apply (C.covering.isOpenMap.isQuotientMap C.continuous_proj C.surjective).continuous_iff.mpr
  simp only [Function.comp_def, radialSection_proj]
  exact (C.continuous_polarLift C.covering).inv.mul continuous_id

theorem radialSection_mul {k l : G} (hk : k ∈ C.orthogonal) (hl : l ∈ C.orthogonal)
    (g : G) : C.radialSection (C.proj (k * g * l)) = l⁻¹ * C.radialSection (C.proj g) * l := by
  rw [radialSection_proj, radialSection_proj, C.polarLift_orthogonal_mul C.covering k g l
    (C.mem_orthogonal.mp hk) (C.mem_orthogonal.mp hl)]
  group

theorem compactSupport_radialSection {F : G → ℂ} (hf : HasCompactSupport F) :
    HasCompactSupport (F ∘ C.radialSection) := by
  have hK : IsCompact (K : Set GL) :=
    isCompact_iff_compactSpace.mpr (RealPrincipalSeriesDuality.compactSpace_unitaryCompact m)
  apply HasCompactSupport.of_support_subset_isCompact (hK.mul (hf.isCompact.image C.continuous_proj))
  intro x hx
  obtain ⟨g,rfl⟩ := C.surjective x
  refine ⟨C.proj (p g), C.polarLift_mem C.covering g, C.proj (C.radialSection (C.proj g)),
    ⟨_, subset_tsupport F hx, rfl⟩, ?_⟩
  dsimp only
  rw [radialSection_proj, ← map_mul, mul_inv_cancel_left]

variable [NeZero m]

theorem coefficient_orthogonal {k : G} (hk : k ∈ C.orthogonal) (g : G) :
    C.coefficient (k*g) = C.coefficient (g*k) := by
  by_cases hp : k ∈ C.positive
  · simpa only [C.orthogonal_positive hk hp] using C.coefficient_rotate (C.spin k) g
  · obtain ⟨d,hd⟩ := C.surjective (realReflectionGL (0 : Fin m))
    obtain ⟨s,rfl⟩ := C.orthogonal_negative hk hp hd
    rw [mul_assoc, C.coefficient_rotate, mul_assoc, C.coefficient_reflect _ _ hd, mul_assoc]

variable {C} {F : G → ℂ}

theorem IsPositiveSpinRadial.radialSection_invariant (h : C.IsPositiveSpinRadial F)
    (k l : K) (x : GL) : F (C.radialSection (k.val * x * l.val)) = F (C.radialSection x) := by
  obtain ⟨a,ha⟩ := C.surjective k
  obtain ⟨b,hb⟩ := C.surjective l
  obtain ⟨g,rfl⟩ := C.surjective x
  have ha' : a ∈ C.orthogonal := by change C.proj a ∈ K; rw [ha]; exact k.property
  have hb' : b ∈ C.orthogonal := by change C.proj b ∈ K; rw [hb]; exact l.property
  rw [← ha, ← hb, ← map_mul, ← map_mul, C.radialSection_mul ha' hb',
    ← C.radial_orthogonal h.radial hb', mul_inv_cancel_left]

theorem IsPositiveSpinRadial.factor (h : C.IsPositiveSpinRadial F) (g : G) :
    F g = C.coefficient g • F (C.radialSection (C.proj g)) := by
  by_cases hp : g ∈ C.positive
  · obtain ⟨k,hk,_,⟨t,rfl⟩,l,hl,rfl,hkl⟩ := C.cartan g
    have ho := C.orthogonal.mul_mem hl hk
    have he := C.orthogonal_positive ho ((C.positive_mul_comm k l).mp (hkl hp))
    dsimp only
    rw [C.radialSection_mul hk hl, ← C.radial_orthogonal h.radial hl,
      ← C.radial_orthogonal h.radial hl, mul_inv_cancel_left,
      C.radialSection_proj, C.polarLift_diagonal, inv_one, one_mul,
      ← C.coefficient_orthogonal hl,
      ← mul_assoc, ← he, h.radial.diagonal C.reflections]
    rw [C.coefficient_of_mem (C.positive.mul_mem (C.j_mem_positive _) (C.lift_mem_positive _))]
    have hs := C.spin_mul (C.lift_mem_positive (t,1)) (C.spin (l*k)) 1
    rw [map_one, mul_one, spin_diagonal, mul_one, mul_one] at hs
    rw [hs]
  · rw [h.vanish _ hp, C.coefficient_of_notMem hp, zero_smul]

theorem IsPositiveSpinRadial.exists_test [T2Space G] (h : C.IsPositiveSpinRadial F)
    (hc : Continuous F) (hs : HasCompactSupport F) :
    ∃ f : C_c(GL,ℂ), (∀ k l : K, ∀ x, f (k.val * x * l.val) = f x) ∧
      ∀ g, F g = C.test f g := by
  let f : C_c(GL,ℂ) := ⟨⟨_, hc.comp C.continuous_radialSection⟩, C.compactSupport_radialSection hs⟩
  exact ⟨f, h.radialSection_invariant, h.factor⟩

end Langlands.KazhdanPatterson.RealSpinCover
