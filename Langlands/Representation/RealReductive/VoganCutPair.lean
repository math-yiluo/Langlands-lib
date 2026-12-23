import Langlands.Representation.RealReductive.VoganCrossingCharacter
import Langlands.Representation.RealReductive.VoganHyperplaneAction
import Langlands.Representation.RealReductive.PairCompatibleProof

/-! # Pairs for the nonnegative weights of a Cartan grading -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganCartan
open Langlands.Archimedean HarishChandraPair Module RealReductiveGroup
open scoped TensorProduct
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (C : VoganCartan R)
local notation "L" => R.complexLieAlgebra

/-- The compact Cartan subgroup maps to the ambient maximal compact. -/
def toMaximalCompact : C.compactSubgroup →* R.maximalCompact where
  toFun t := ⟨t,t.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem adjoint_cartan (t : C.compactSubgroup) (X : C.complexLie) :
    R.complexAdjoint (t : G) X = X := by
  induction X using C.complexLie_induction with
  | mem Y =>
    change (1 : ℂ) ⊗ₜ[ℝ] R.adjoint (t : G) Y = (1 : ℂ) ⊗ₜ[ℝ] Y.val
    rw [t.2.1 Y Y.2]
  | zero => exact map_zero _
  | add X Y hx hy => exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  | smul c X hx => exact (map_smul _ c _).trans (congrArg (c • ·) hx)

namespace Cut
variable {C} {B N B' N' : Set (Module.Dual ℂ C.complexLie)} (h : C.Cut B N) (g : C.Cut B' N')

include h in
theorem cartan_le : C.complexLie ≤ C.rootSum B := by
  obtain ⟨f,hf,_⟩ := h
  rw [← C.rootSpace_zero]
  exact C.rootSpace_le_sum ((hf 0).mpr ⟨Or.inl rfl,by rw [map_zero]⟩)

/-- Cartan inclusion in the nonnegative subalgebra. -/
def cartan : C.complexLie →ₗ[ℂ] h.lie := Submodule.inclusion h.cartan_le

/-- The complexified compact Cartan inside the nonnegative algebra. -/
def compact : LieSubalgebra ℂ h.lie where
  toSubmodule := (C.complexLie ⊓ R.kAlgebra.toSubmodule).comap h.lie.incl.toLinearMap
  lie_mem' {x y} hx hy := by
    have hz : ⁅x.val,y.val⁆ = 0 := by
      have hy' : y.val ∈ C.rootSpace 0 := by rw [C.rootSpace_zero]; exact hy.1
      exact (hy' ⟨x.val,hx.1⟩).trans (zero_smul ℂ _)
    change ⁅x.val,y.val⁆ ∈ C.complexLie ⊓ R.kAlgebra.toSubmodule
    rw [hz]
    exact Submodule.zero_mem _

/-- The pair with compact Cartan, with tangent curves measured in the ambient group. -/
def pair : HarishChandraPair C.compactSubgroup h.lie where
  kAlgebra := h.compact
  realForm := h.lie.incl ⁻¹' R.harishChandraPair.realForm
  ad := Representation.subrepresentation (R.pairAdjoint.comp C.toMaximalCompact) h.lie.toSubmodule
    fun k X hx => by
      change R.pairAdjoint (C.toMaximalCompact k) X ∈ C.rootSum B
      rw [pairAdjoint_eq_complexAdjoint]
      exact C.adjoint_rootSum k hx
  ad_lie k x y := Subtype.ext (R.pairAdjoint_lie (C.toMaximalCompact k) x.val y.val)
  ad_mem_kAlgebra k x hx := by
    have he : R.pairAdjoint (C.toMaximalCompact k) x.val = x.val := by
      rw [pairAdjoint_eq_complexAdjoint]
      exact C.adjoint_cartan k ⟨_,hx.1⟩
    change R.pairAdjoint (C.toMaximalCompact k) x.val ∈ C.complexLie ⊓ R.kAlgebra.toSubmodule
    rw [he]
    exact hx
  IsTangent γ x := x.val ∈ C.complexLie ∧ R.IsPairTangent (C.toMaximalCompact ∘ γ) x.val

/-- Geometric inclusion of the pair into the ambient pair. -/
def ambient : h.pair.RelativePairHom R.harishChandraPair where
  groupHom := C.toMaximalCompact
  lieHom := h.lie.incl
  map_kAlgebra _ hx := hx.2
  map_ad _ _ := rfl

theorem ambient_geometric : h.ambient.IsGeometric :=
  ⟨continuous_subtype_val.subtype_mk _,fun _ _ hx => hx.2⟩

theorem tangent_cartan (X : C.compactLie) :
    ∃ γ, h.pair.IsTangent γ (h.cartan (C.ofReal ⟨X,X.2.1⟩)) := by
  refine ⟨fun t => ⟨R.exp (t • X.val), C.exp_mem_subgroup (C.lie.smul_mem t X.2.1),
    R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t X.2.2)⟩, (C.ofReal ⟨X,X.2.1⟩).2,?_⟩
  exact R.isPairTangent_maximalCompactOneParameter X.2.2

theorem mem_compact (x : h.lie) : x ∈ h.pair.kAlgebra ↔
    x.val ∈ C.complexLie ∧ x.val ∈ R.kAlgebra := Iff.rfl

theorem val_ad (k : C.compactSubgroup) (x : h.lie) :
    (h.pair.ad k x).val = R.pairAdjoint (C.toMaximalCompact k) x.val := rfl

def inclusionLie (e : B ⊆ B') : h.lie →ₗ⁅ℂ⁆ g.lie :=
  LieSubalgebra.inclusion (show h.lie ≤ g.lie from C.rootSum_mono e)

theorem val_inclusionLie (e : B ⊆ B') (x : h.lie) : (h.inclusionLie g e x).val = x.val :=
  LieSubalgebra.coe_inclusion (show h.lie ≤ g.lie from C.rootSum_mono e) x

/-- Inclusion for nested cuts. -/
def inclusion (e : B ⊆ B') : h.pair.RelativePairHom g.pair where
  groupHom := MonoidHom.id _
  lieHom := h.inclusionLie g e
  map_kAlgebra x hx := by
    rw [g.mem_compact,h.val_inclusionLie]
    exact (h.mem_compact x).mp hx
  map_ad k x := by
    apply Subtype.ext
    rw [h.val_inclusionLie,h.val_ad,g.val_ad,h.val_inclusionLie,MonoidHom.id_apply]

theorem val_inclusion (e : B ⊆ B') (x : h.lie) : ((h.inclusion g e).lieHom x).val = x.val :=
  h.val_inclusionLie g e x

private theorem ambient_ext {i : h.pair.RelativePairHom R.harishChandraPair}
    (hk : i.groupHom = C.toMaximalCompact) (hl : i.lieHom = h.lie.incl) : i = h.ambient := by
  cases i
  cases hk
  cases hl
  rfl

theorem ambient_val (x : h.lie) : h.ambient.lieHom x = x.val := rfl

theorem ambient_comp (e : B ⊆ B') : g.ambient.comp (h.inclusion g e) = h.ambient := by
  apply h.ambient_ext
  · exact MonoidHom.ext (fun _ => rfl)
  · apply LieHom.ext
    intro x
    exact (LieHom.comp_apply g.ambient.lieHom (h.inclusion g e).lieHom x).trans
      ((g.ambient_val _).trans (h.val_inclusion g e x))

theorem tangent_iff (γ : ℝ → C.compactSubgroup) (z : h.lie) : h.pair.IsTangent γ z ↔
    z.val ∈ C.complexLie ∧ R.IsPairTangent (C.toMaximalCompact ∘ γ) z.val := Iff.rfl

theorem inclusion_geometric (e : B ⊆ B') : (h.inclusion g e).IsGeometric := by
  refine ⟨continuous_id,fun γ x hx => ?_⟩
  rw [g.tangent_iff,h.val_inclusion]
  exact (h.tangent_iff γ x).mp hx

theorem val_add_line (e : B ⊆ B') (x : h.lie) (c : ℂ) (y : g.lie) :
    ((h.inclusion g e).lieHom x + c • y).val = x.val + c • y.val :=
  congrArg (· + c • y.val) (h.val_inclusion g e x)

set_option maxHeartbeats 600000 in
theorem hyperplane {α : Module.Dual ℂ C.complexLie} (hr : C.IsRoot α)
    (ha : α ∉ B) (he : B' = insert α B) (e : B ⊆ B') (D : WeightDenominator g.pair)
    (hd : D.Y.val ∈ C.rootSpace α) (hne : D.Y.val ≠ 0) : Hyperplane (h.inclusion g e) D := by
  refine ⟨h.inclusion_geometric g e,fun _ => rfl,?_,?_,?_⟩
  · intro γ z hz
    rw [g.tangent_iff] at hz
    let x : h.lie := ⟨z.val,h.cartan_le hz.1⟩
    exact ⟨x,(h.tangent_iff γ x).mpr hz,Subtype.ext (h.val_inclusion g e x)⟩
  · rintro ⟨x,c⟩ ⟨y,d⟩ hp
    have hp' : x.val + c • D.Y.val = y.val + d • D.Y.val :=
      (h.val_add_line g e x c D.Y).symm.trans ((congrArg Subtype.val hp).trans (h.val_add_line g e y d D.Y))
    have hs : (c-d) • D.Y.val = y.val - x.val := by
      rw [sub_smul,sub_eq_sub_iff_add_eq_add,add_comm _ x.val]
      exact hp'
    have hz : (c-d) • D.Y.val = 0 := (Submodule.disjoint_def.mp (C.disjoint_sum_of_not_mem ha)) _
      ((C.rootSpace α).smul_mem _ hd) (by rw [hs]; exact (C.rootSum B).sub_mem y.2 x.2)
    have hc := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hne)
    rw [hc] at hp'
    exact Prod.ext (Subtype.ext (add_right_cancel hp')) hc
  · intro z
    have hz : z.val ∈ C.rootSum B' := z.2
    rw [congrArg C.rootSum he,C.rootSum_insert,eq_span_singleton_of_mem_of_finrank_eq_one hr.finrank_eq_one hd hne,
      sup_comm] at hz
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨(⟨x,hx⟩,c),Subtype.ext ((h.val_add_line g e ⟨x,hx⟩ c D.Y).trans hxy)⟩

end Cut
end Langlands.RealReductive.VoganCartan
