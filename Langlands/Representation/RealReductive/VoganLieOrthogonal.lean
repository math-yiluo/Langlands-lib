import Langlands.Representation.RealReductive.VoganLieHighest

/-! # Weight bases for an abelian action closed under adjoints -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {H : Type u} [LieRing H] [LieAlgebra ℂ H] {V : Type v} [AddCommGroup V] [Module ℂ V]
  (τ : H →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- A sesquilinear pairing detecting nonzero vectors on the diagonal
    and making the image of the action closed under adjoints. -/
structure AdjointPairing where
  form : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ
  detects : ∀ x, x ≠ 0 → form x x ≠ 0
  adjoint : ∀ t, ∃ s, ∀ x y, form (τ t x) y = form x (τ s y)

namespace AdjointPairing
variable {τ} (F : AdjointPairing τ)

/-- Restrict the pairing and the action to an invariant subspace. -/
def restrict (D : Submodule ℂ V) (hs : ∀ t, ∀ v ∈ D, τ t v ∈ D) :
    AdjointPairing (onStable τ D hs) where
  form := {
    toFun x := (F.form x.val).comp D.subtype
    map_add' _ _ := LinearMap.ext fun _ => by simp
    map_smul' _ _ := LinearMap.ext fun _ => by simp }
  detects x hx := F.detects _ (fun h => hx (Subtype.ext h))
  adjoint t := by
    obtain ⟨s,h⟩ := F.adjoint t
    exact ⟨s,fun x y => h x.val y.val⟩

variable [FiniteDimensional ℂ V] [IsLieAbelian H]

private def vectors (τ : H →ₗ⁅ℂ⁆ Module.End ℂ V) : Set V :=
  {v | ∃ μ : Module.Dual ℂ H, ∀ t, τ t v = μ t • v}

private theorem eq_zero_of_orthogonal {x : V}
    (hx : ∀ y ∈ vectors τ, F.form x y = 0) : x = 0 := by
  let _ : LieRingModule H V := LieRingModule.compLieHom _ τ
  let _ : LieModule ℂ H V := LieModule.compLieHom _ τ
  let D : LieSubmodule ℂ H V := {
    carrier := {v | ∀ y ∈ vectors τ, F.form v y = 0}
    zero_mem' := by intro y _; simp
    add_mem' := by
      intro v w hv hw y hy
      rw [map_add,LinearMap.add_apply,hv y hy,hw y hy,zero_add]
    smul_mem' := by
      intro c v hv y hy
      rw [map_smul,LinearMap.smul_apply,hv y hy,smul_zero]
    lie_mem := by
      rintro t v hv y ⟨μ,hμ⟩
      obtain ⟨s,h⟩ := F.adjoint t
      change F.form (τ t v) y = 0
      rw [h,hμ,map_smulₛₗ,hv y ⟨μ,hμ⟩,smul_zero] }
  by_contra hn
  let _ : Nontrivial D := ⟨⟨⟨x,hx⟩,0,fun h => hn (congrArg Subtype.val h)⟩⟩
  obtain ⟨μ,hμ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable (k := ℂ) (L := H) (V := D)
  let _ := hμ
  obtain ⟨v,hv⟩ := exists_ne (0 : LieModule.weightSpace D (μ : H → ℂ))
  have hmem : v.val.val ∈ vectors τ := ⟨μ,fun t => congrArg Subtype.val
    ((LieModule.mem_weightSpace _ _).mp v.property t)⟩
  exact F.detects _ (fun h => hv (Subtype.ext (Subtype.ext h))) (v.val.property _ hmem)

include F in
theorem exists_basis :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (μ : Fin (finrank ℂ V) → Module.Dual ℂ H),
      ∀ t i, τ t (b i) = μ i t • b i := by
  classical
  let W := Submodule.span ℂ (vectors τ)
  let c := finBasis ℂ W
  let T : V →ₗ[ℂ] (Fin (finrank ℂ W) → ℂ) := {
    toFun x i := F.form x (c i).val
    map_add' _ _ := funext fun _ => by simp
    map_smul' _ _ := funext fun _ => by simp }
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have h : (F.form x).comp W.subtype = 0 := c.ext fun i => congrFun (LinearMap.mem_ker.mp hx) i
    exact F.eq_zero_of_orthogonal (fun y hy => DFunLike.congr_fun h ⟨y,Submodule.subset_span hy⟩)
  have ht : W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine (Submodule.finrank_le W).antisymm ?_
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  obtain ⟨s,hs,he,hl⟩ := exists_linearIndependent ℂ (vectors τ)
  let b : Basis s ℂ V := Basis.mk hl (by rw [Subtype.range_coe,he]; exact ht.ge)
  let e := b.indexEquiv (finBasis ℂ V)
  have hb (i) : b.reindex e i ∈ vectors τ := by
    rw [Basis.reindex_apply,Basis.mk_apply]
    exact hs (e.symm i).property
  choose μ hμ using (show ∀ i, ∃ μ : Module.Dual ℂ H, ∀ t,
    τ t (b.reindex e i) = μ t • b.reindex e i from hb)
  exact ⟨_,μ,fun t i => hμ i t⟩

end AdjointPairing
end Langlands.RealReductive.VoganLieResolution
