import Langlands.Stabilization.Geometric.Descent.JordanAssembly
import Langlands.Stabilization.Geometric.Descent.NeutralGermLabels
import Langlands.Stabilization.Geometric.Descent.RescaleBasis

/-! # An ordinary block with trivial local component group -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}

theorem DistributionBasis.rescale_blockSpace (w : A.Γ → ℂˣ) (p : χ.Part S) (c : χ.SS S) :
    (A.rescale w).blockSpace p c = A.blockSpace p c := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change (A.rescale w).invariant ⟨p,i⟩ ∈ _
    rw [A.rescale_invariant]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have h : (A.rescale w).invariant ⟨p,i⟩ ∈ (A.rescale w).blockSpace p c :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    rw [A.rescale_invariant] at h
    have hm := Submodule.smul_mem _ ((↑(w ⟨p,i⟩)⁻¹ : ℂ)) h
    rw [← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hm
    exact hm

namespace Descent.JordanSlice.GermTransport

open DistributionBasis.Block

variable {x : Q.ComponentPoints S (q.indicesAt S j)} {Z : GlobalCentralTorus H}
    {ζ : Z.Character} {U : GeometricTests ζ S} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    (R : J.GermTransport A D .ordinary) (hs : Subsingleton (LocalRationalComponents x))
    {w : A.Γ → ℂˣ} (hw : A.FixesRegular w) {p : χ.Part S} {c : χ.SS S}

include hs in
theorem independent_of_subsingleton : LinearIndependent ℂ R.ordinary := by
  apply linearIndependent_iff'.mpr
  intro s g h i hi
  refine linearIndependent_iff'.mp (D.independent_invariantUnipAt k) s g ?_ i hi
  apply LinearMap.ext
  intro t
  obtain ⟨f, hf⟩ := R.lift t
  have hft := LinearMap.congr_fun h f
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at hft ⊢
  exact (Finset.sum_congr rfl fun b _ =>
    congrArg (g b • ·) (R.agrees_of_subsingleton hs b f t hf).symm).trans hft

include hs in
theorem unique_scaled_coordinate {f : T.space →ₗ[ℂ] ℂ} {z t : ℂˣ}
    {a b : ↥(D.ΓunipAt k)} (ha : R.ordinary a = (z : ℂ) • f)
    (hb : R.ordinary b = (t : ℂ) • f) : a = b ∧ z = t := by
  have he : (t : ℂ) • R.ordinary a = (z : ℂ) • R.ordinary b := by
    rw [ha, hb, smul_comm]
  have hi := R.independent_of_subsingleton hs
  have hab := hi.eq_of_smul_apply_eq_smul_apply _ _ _ _ t.ne_zero he
  subst b
  exact ⟨rfl, Units.ext (hi.smul_left_injective a he.symm)⟩

/-- The two conditions on the original distributions after the regular
normalizations have been fixed. -/
structure NeutralInput (R : J.GermTransport A D .ordinary) (w : A.Γ → ℂˣ)
    (p : χ.Part S) (c : χ.SS S) : Prop where
  span : Submodule.span ℂ (Set.range R.ordinary) = A.blockSpace p c
  orbital : ∀ a, (A.orbital a).1 = p → A.semisimple (A.orbital a) = c →
    (w (A.orbital a) : ℂ) • A.invariant (A.orbital a) ∈ Set.range R.ordinary

variable {R}

def NeutralInput.block (I : R.NeutralInput w p c) (hs : Subsingleton (LocalRationalComponents x)) :
    (A.rescale w).Block p c where
  index := ↥(D.ΓunipAt k)
  form := R.ordinary
  independent := R.independent_of_subsingleton hs
  span := I.span.trans (DistributionBasis.rescale_blockSpace _ _ _).symm
  orbital a hp hc := by
    change (A.rescale w).invariant (A.orbital a) ∈ _
    rw [A.rescale_invariant]
    exact I.orbital a hp hc

variable (R)

include hw in
theorem neutral_range (hc : c.val = q.globalKernel.orbit (q.globalKernel.domain S) j J.s.val)
    (L : ∀ p c, (A.rescale w).Block p c) :
    ((R.rescale hw).onBlocks L).BasisOn (J.ordinaryFamily (assemble L) p) ↔
      Set.range (L p c).form = Set.range R.ordinary := by
  have hl : J.OrdinaryLabels (assemble L) p = (assemble L).blockLabels p c := by
    ext i
    change ((assemble L).semisimple ⟨p,i⟩).val = _ ↔ (assemble L).semisimple ⟨p,i⟩ = c
    rw [← hc, Subtype.val_inj]
  have hr : Set.range (J.ordinaryFamily (assemble L) p) = Set.range (L p c).form := by
    rw [← assemble_range, ← hl, Set.image_eq_range]
    rfl
  have ht : ((R.rescale hw).onBlocks L).transported = Set.range R.ordinary := by
    rw [onBlocks_transported, transported_ordinary]
    exact congrArg Set.range (funext fun i => R.rescale_transport hw _)
  rw [← hr, ← ht]
  exact ⟨fun h => (h.range_eq (J.independent_ordinaryFamily _ _)).symm,
    fun h => basisOn_of_range _ h⟩

variable {R}

theorem NeutralInput.installed (I : R.NeutralInput w p c)
    (hs : Subsingleton (LocalRationalComponents x)) (hw : A.FixesRegular w)
    (hc : c.val = q.globalKernel.orbit (q.globalKernel.domain S) j J.s.val) :
    ((R.rescale hw).onBlocks (I.block hs).install).BasisOn
      (J.ordinaryFamily (assemble (I.block hs).install) p) := by
  apply (R.neutral_range hw hc _).mpr
  rw [install_self]
  rfl

include hs in
theorem neutralInput_iff (hw : A.FixesRegular w)
    (hc : c.val = q.globalKernel.orbit (q.globalKernel.domain S) j J.s.val) :
    R.NeutralInput w p c ↔ ∃ L : ∀ p c, (A.rescale w).Block p c,
      ((R.rescale hw).onBlocks L).BasisOn (J.ordinaryFamily (assemble L) p) := by
  constructor
  · exact fun I => ⟨_, I.installed hs hw hc⟩
  · rintro ⟨L, hL⟩
    have hr := (R.neutral_range hw hc L).mp hL
    constructor
    · rw [← hr, (L p c).span, DistributionBasis.rescale_blockSpace]
    · intro a hp he
      rw [← hr, ← A.rescale_invariant]
      exact (L p c).orbital a hp he

end Descent.JordanSlice.GermTransport
end Langlands.Stabilization.Geometric
