import Langlands.Stabilization.Elliptic.DualModel.Reductive
import Langlands.Stabilization.Elliptic.DualModel.Normalizer
import Langlands.Endoscopy.Generic.Semisimple
import Langlands.Endoscopy.Data.StandardOutKernel.EllipticCompact

/-! # The matrix L-group attached to a based datum with a finite outer action -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.DualModelConstruction

section Hom

variable {W : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] {M : Type*} [Group M]
  [TopologicalSpace M]

/-- A homomorphism which is trivial on an open subgroup is continuous. -/
theorem continuous_of_le_ker (f : W →* M) (H : Subgroup W) (hH : IsOpen (H : Set W))
    (hf : H ≤ f.ker) : Continuous f := by
  rw [continuous_def]
  intro U _
  rw [isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨(fun h => σ * h) '' (H : Set W), ?_, ?_, ⟨1, H.one_mem, mul_one σ⟩⟩
  · rintro _ ⟨h, hh, rfl⟩
    change f (σ * h) ∈ U
    rw [map_mul, hf hh, mul_one]
    exact hσ
  · exact (Homeomorph.mulLeft σ).isOpenMap _ hH

end Hom

variable (D : BasedDatum.{0,0,0}) {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
  (φ : Q →* basedAutomorphisms D.datum D.base)
  {W : Type} [Group W] (s : W →* Q)

/-- The group of pairs `(g, w)` with `g` in the coset of the matrix dual group over `w`. -/
def lgroupCarrier : Subgroup (GL (Fin (bigN D (Q := Q))) ℂ × W) where
  carrier := {p | p.1 * (blockShift D (s p.2))⁻¹ ∈ (rep D φ).range}
  one_mem' := by
    change (1 : GL (Fin (bigN D (Q := Q))) ℂ) * (blockShift D (s 1))⁻¹ ∈ (rep D φ).range
    rw [map_one, map_one, inv_one, mul_one]
    exact (rep D φ).range.one_mem
  mul_mem' := by
    rintro ⟨g, w⟩ ⟨g', w'⟩ hp hp'
    change g * g' * (blockShift D (s (w * w')))⁻¹ ∈ (rep D φ).range
    obtain ⟨h, hh⟩ := hp
    obtain ⟨h', hh'⟩ := hp'
    have e : g * g' * (blockShift D (s (w * w')))⁻¹ =
        (g * (blockShift D (s w))⁻¹) *
          (blockShift D (s w) * (g' * (blockShift D (s w'))⁻¹) * (blockShift D (s w))⁻¹) := by
      rw [map_mul, map_mul]
      group
    rw [e]
    refine (rep D φ).range.mul_mem ⟨h, hh⟩ ?_
    simp only at hh'
    rw [← hh', blockShift_conj]
    exact ⟨_, rfl⟩
  inv_mem' := by
    rintro ⟨g, w⟩ ⟨h, hh⟩
    change g⁻¹ * (blockShift D (s w⁻¹))⁻¹ ∈ (rep D φ).range
    have e : g⁻¹ * (blockShift D (s w⁻¹))⁻¹ =
        (blockShift D (s w))⁻¹ * (g * (blockShift D (s w))⁻¹)⁻¹ * (blockShift D (s w))⁻¹⁻¹ := by
      rw [map_inv, map_inv]
      group
    rw [e]
    simp only at hh
    rw [← hh, ← map_inv (rep D φ), ← map_inv (blockShift D), blockShift_conj]
    exact ⟨_, rfl⟩

theorem mem_lgroupCarrier (g : GL (Fin (bigN D (Q := Q))) ℂ) (w : W) :
    (g, w) ∈ lgroupCarrier D φ s ↔ g * (blockShift D (s w))⁻¹ ∈ (rep D φ).range := Iff.rfl

theorem inl_preimage_lgroupCarrier :
    ((fun g => (g, (1 : W))) ⁻¹' (lgroupCarrier D φ s : Set (GL (Fin (bigN D (Q := Q))) ℂ × W))) =
      ((rep D φ).range : Set (GL (Fin (bigN D (Q := Q))) ℂ)) := by
  ext g
  change g * (blockShift D (s 1))⁻¹ ∈ (rep D φ).range ↔ _
  rw [map_one, map_one, inv_one, mul_one]
  rfl

/-- The matrix L-group. -/
def lgroup : MatrixLGroup W where
  n := bigN D (Q := Q)
  group := lgroupCarrier D φ s
  connected := by
    rw [inl_preimage_lgroupCarrier]
    exact isConnected_rep_range D φ

theorem lgroup_dual : (lgroup D φ s).dual = (rep D φ).range := by
  ext g
  exact Set.ext_iff.mp (inl_preimage_lgroupCarrier D φ s) g

theorem unipotent_normal_of_eq (H : Subgroup (GL (Fin (bigN D (Q := Q))) ℂ))
    (hH : H = (rep D φ).range) (N : Subgroup H) (hN : N.Normal)
    (hu : ∀ g ∈ N, IsNilpotent ((g : GL (Fin (bigN D (Q := Q))) ℂ).val - 1)) : N = ⊥ := by
  subst hH
  exact rep_range_unipotent_normal D φ N hN hu

theorem lgroup_reductive : ∀ N : Subgroup (lgroup D φ s).dual, N.Normal →
    (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥ :=
  fun N hN hu => unipotent_normal_of_eq D φ _ (lgroup_dual D φ s) N hN hu

theorem lgroup_algebraic : (lgroup D φ s).Algebraic := by
  intro x hx
  have hd := lgroup_dual D φ s
  rw [hd] at hx ⊢
  exact rep_range_algebraic D φ x hx

variable [TopologicalSpace W] [IsTopologicalGroup W]

theorem lgroup_section (hs : ∃ H : Subgroup W, IsOpen (H : Set W) ∧ H ≤ s.ker) :
    ∃ t : W →* ComplexGL (lgroup D φ s).n, Continuous t ∧ ∀ w, (t w, w) ∈ (lgroup D φ s).group := by
  obtain ⟨H, hH, hle⟩ := hs
  refine ⟨(blockShift D).comp s, continuous_of_le_ker _ H hH ?_, fun w => ?_⟩
  · intro h hh
    change blockShift D (s h) = 1
    rw [MonoidHom.mem_ker.mp (hle hh), map_one]
  · change (blockShift D (s w)) * (blockShift D (s w))⁻¹ ∈ (rep D φ).range
    rw [mul_inv_cancel]
    exact (rep D φ).range.one_mem

theorem lgroup_closed (hs : ∃ H : Subgroup W, IsOpen (H : Set W) ∧ H ≤ s.ker) :
    IsClosed ((lgroup D φ s).group : Set (ComplexGL (lgroup D φ s).n × W)) := by
  obtain ⟨H, hH, hle⟩ := hs
  have hc : IsClosed ((rep D φ).range : Set (GL (Fin (bigN D (Q := Q))) ℂ)) := by
    have := Endoscopy.Data.StandardOutKernel.isClosed_dual (lgroup_algebraic D φ s)
    rwa [lgroup_dual] at this
  have hcont : Continuous fun p : GL (Fin (bigN D (Q := Q))) ℂ × W =>
      p.1 * (blockShift D (s p.2))⁻¹ := by
    have hS : Continuous ((blockShift D).comp s) := continuous_of_le_ker _ H hH (by
      intro h hh
      change blockShift D (s h) = 1
      rw [MonoidHom.mem_ker.mp (hle hh), map_one])
    exact continuous_fst.mul ((hS.comp continuous_snd).inv)
  exact hc.preimage hcont

end Langlands.Stabilization.Elliptic.DualModelConstruction
