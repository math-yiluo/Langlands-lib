import Langlands.Stabilization.Geometric.Descent.CentralSemisimple
import Mathlib.LinearAlgebra.Dual.Defs

/-! # Unipotent parts of the distribution bases -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)}

namespace DistributionBasis

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ S}
    (D : DistributionBasis ζ S T)

/-- Full unipotent subspace of the test dual, including nonorbital vectors. -/
def Dunip : Submodule ℂ (T.space →ₗ[ℂ] ℂ) :=
  Submodule.span ℂ (D.invariant '' D.Γunip)

/-- Stable unipotent distributions. -/
def SDunip : Submodule ℂ (T.space →ₗ[ℂ] ℂ) :=
  D.Dunip ⊓ D.stablyNull.dualAnnihilator

/-- Unipotent coordinates in a single semisimple part. -/
def unipPart (p : ζ.Part S) : Submodule ℂ (D.U p) :=
  Submodule.span ℂ (D.A p '' {a | (⟨p, a⟩ : D.Γ) ∈ D.Γunip})

/-- Extended indices whose vector has unipotent coordinates in its part. -/
def ΔEunipSupport : Set D.ΔE :=
  {b | D.B b.1 b.2 ∈ D.unipPart b.1}

/-- Unipotent indices of the stable basis. -/
def Δunip : Set D.ΔE := D.ΔEunipSupport ∩ D.Δ

theorem mem_ΔEunipSupport_iff (b : D.ΔE) :
    b ∈ D.ΔEunipSupport ↔ ∀ a ∈ (D.transfer b).support, a ∈ D.Γunip := by
  change D.B b.1 b.2 ∈ D.unipPart b.1 ↔ _
  rw [unipPart, Module.Basis.mem_span_image, transfer, Finsupp.support_embDomain]
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    exact h hi
  · intro h i hi
    exact h _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)

theorem invariant_mem_Dunip {a : D.Γ} (ha : a ∈ D.Γunip) : D.invariant a ∈ D.Dunip :=
  Submodule.subset_span ⟨a, ha, rfl⟩

theorem unipPart_le (p : ζ.Part S) : D.unipPart p ≤ D.Dunip.comap (D.U p).subtype := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact D.invariant_mem_Dunip (a := ⟨p, i⟩) hi

theorem endoscopic_mem_Dunip {b : D.ΔE} (hb : b ∈ D.ΔEunipSupport) : D.endoscopic b ∈ D.Dunip :=
  D.unipPart_le b.1 hb

theorem endoscopic_mem_SDunip {b : D.ΔE} (hb : b ∈ D.Δunip) :
    D.endoscopic b ∈ D.SDunip := by
  refine ⟨D.endoscopic_mem_Dunip hb.1, ?_⟩
  exact (Submodule.mem_dualAnnihilator _).mpr fun _ hf => hb.2 hf

end DistributionBasis

namespace Descent

/-- Identity in the given component, with no restriction on the label. -/
def LocalComponentClasses.IsIdentity (c : LocalComponentClasses Q S) : Prop :=
  c.2 = 1

theorem LocalComponentClasses.IsIdentity.central {c : LocalComponentClasses Q S}
    (h : c.IsIdentity) : c.Central := by
  intro x hx
  have h1 : x = 1 :=
    isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hx.trans h))
  subst x
  intro v
  exact (GroupScheme.center _).carrier _ |>.one_mem

variable (q : GlobalCentralExtension G Q) {ζ : q.globalKernel.Character}
    {T : GeometricTests ζ S}

theorem projectClass_identity_iff (p : G.Points S) :
    (projectClass q p).IsIdentity ↔ q.pointsAt S p.1 p.2 = 1 :=
  ConjClasses.mk_eq_mk_iff_isConj.trans isConj_one_left

/-- Multiplication by the kernel already fills the whole fibre over one.
This holds even when the conjugating subgroup is restricted by heights. -/
theorem orbit_eq_one_of_pointsAt_eq_one
    (H : ∀ j : G.Indices S, Subgroup (G.ComponentPoints S j))
    (j : G.Indices S) (x : G.ComponentPoints S j) (hx : q.pointsAt S j x = 1) :
    q.globalKernel.orbit H j x = q.globalKernel.orbit H j 1 := by
  ext p
  constructor
  · rintro ⟨z, h, rfl⟩
    have ht : q.globalKernel.embedAt S j z * MulAut.conj h.val x ∈
        (q.globalKernel.embedAt S j).range := by
      rw [← q.pointsAt_ker, MonoidHom.mem_ker, map_mul, q.pointsAt_embedAt, one_mul,
        MulAut.conj_apply, map_mul, map_mul, map_inv, hx, mul_one, mul_inv_cancel]
    obtain ⟨z', hz'⟩ := ht
    exact ⟨z', 1, by rw [hz', map_one, mul_one]⟩
  · rintro ⟨z, h, rfl⟩
    have ht : x⁻¹ ∈ (q.globalKernel.embedAt S j).range := by
      rw [← q.pointsAt_ker, MonoidHom.mem_ker, map_inv, hx, inv_one]
    obtain ⟨z', hz'⟩ := ht
    exact ⟨z * z', 1, by simp [hz']⟩

theorem quotientClass_identity_iff (c : ζ.SS S) :
    (quotientClass q c).IsIdentity ↔
      q.globalKernel.IsIdentityClass (q.globalKernel.domain S) c.val := by
  constructor
  · intro hc
    obtain ⟨j, x, hx, _⟩ := c.property
    have hp : (⟨j, x.val⟩ : G.Points S) ∈ c.val := by
      rw [hx]
      exact ⟨1, 1, by simp⟩
    rw [← projectClass_eq q c _ hp, projectClass_identity_iff] at hc
    exact ⟨j, hx.trans (orbit_eq_one_of_pointsAt_eq_one q _ j x.val hc)⟩
  · rintro ⟨j, hj⟩
    have hp : (⟨j, 1⟩ : G.Points S) ∈ c.val := by
      rw [hj]
      exact ⟨1, 1, by simp⟩
    rw [← projectClass_eq q c _ hp, projectClass_identity_iff]
    exact map_one _

variable (D : DistributionBasis ζ S T)

theorem centralΓ_of_unip {a : D.Γ} (ha : a ∈ D.Γunip) : CentralΓ q D a :=
  ((quotientClass_identity_iff q (D.semisimple a)).mpr ha).central

theorem centralΔE_of_unip {b : D.ΔE} (hb : b ∈ D.ΔEunipSupport) : CentralΔE q D b :=
  fun a ha => centralΓ_of_unip q D ((D.mem_ΔEunipSupport_iff b).mp hb a ha)

end Descent
end Langlands.Stabilization.Geometric
