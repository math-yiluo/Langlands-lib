import Langlands.Representation.RealReductive.VoganCompactAlignment
import Langlands.Representation.RealReductive.VoganNormalizerFactor

/-! # Recovering a top eigenspace from aligned translates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Module
universe u v w
namespace VoganLieResolution
variable {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- Sum of the eigenspaces strictly below a given real part. -/
def lowerSpectrum (T : Module.End ℂ V) (t : ℝ) : Submodule ℂ V :=
  ⨆ a : {a : ℂ // a.re < t}, T.eigenspace a.val

theorem eigenspace_disjoint_lowerSpectrum (T : Module.End ℂ V) (z : ℂ) :
    Disjoint (T.eigenspace z) (lowerSpectrum T z.re) := by
  apply (T.eigenspaces_iSupIndep z).mono_right
  refine iSup_le fun a => le_iSup₂_of_le a.val ?_ le_rfl
  exact fun he => a.property.ne (congrArg Complex.re he)

theorem eigenspace_eq_of_sup_lowerSpectrum {T : Module.End ℂ V} {z : ℂ} {U : Submodule ℂ V}
    (hu : U ≤ T.eigenspace z) (hs : U ⊔ lowerSpectrum T z.re = ⊤) : T.eigenspace z = U := by
  refine le_antisymm (fun x hx => ?_) hu
  obtain ⟨y,hy,v,hv,rfl⟩ := Submodule.mem_sup.mp (show x ∈ U ⊔ lowerSpectrum T z.re by rw [hs]; trivial)
  have h0 := Submodule.disjoint_def.mp (eigenspace_disjoint_lowerSpectrum T z) v
    ((T.eigenspace z).add_mem_iff_right (hu hy) |>.mp hx) hv
  rwa [h0,add_zero]

end VoganLieResolution
namespace VoganCompactType
open VoganLieResolution
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (τ : VoganCompactType.{u,v,w} R)
local notation "ρ" => τ.module.groupAction
local notation "π" => τ.module.lieAction
local notation "Ad" => R.compactPair.ad
local notation "ι" => R.compactTmul Complex.I

theorem lowerSpectrum_inv (D : R.kAlgebra) (k : R.maximalCompact) (t : ℝ)
    (x : τ.module.Space) (hx : x ∈ lowerSpectrum (π (Ad k D)) t) :
    ρ k⁻¹ x ∈ lowerSpectrum (π D) t := by
  unfold lowerSpectrum at hx
  induction hx using Submodule.iSup_induction' with
  | mem a x hx =>
    apply Submodule.mem_iSup_of_mem a
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have he := τ.module.isGKModule.2.2.2 k⁻¹ (Ad k D) x
    rw [hx,map_smul,← Module.End.mul_apply (Ad k⁻¹),← map_mul,inv_mul_cancel,map_one,
      Module.End.one_apply] at he
    exact he.symm
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

/-- A nonzero Lie-stable space generates the compact type already by translates
whose inverse translating elements align the given direction with itself. -/
theorem eq_top_of_aligned (D : R.realKAlgebra) {W U : Submodule ℂ τ.module.Space}
    (hn : W ≠ ⊥) (hd : ∀ Y, ∀ x ∈ W, π Y x ∈ W)
    (hu : ∀ k, Aligned (ι D) (Ad k (ι D)) → ∀ x ∈ W, ρ k⁻¹ x ∈ U) : U = ⊤ := by
  let E := ⨅ k : R.maximalCompact, U.comap (ρ k)
  have hle : W ≤ E := by
    refine le_iInf fun k => ?_
    let S : Set R.maximalCompact := {j | j * k ∈ τ.preservers W}
    have hs : IsCompact S := ((τ.isClosed_preservers W).preimage
      (show Continuous (fun j : R.maximalCompact => j * k) from continuous_id.mul continuous_const)).isCompact
    have hne : S.Nonempty := by
      refine ⟨k⁻¹,?_⟩
      change k⁻¹ * k ∈ τ.preservers W
      rw [inv_mul_cancel]
      intro x hx
      rwa [map_one,Module.End.one_apply]
    have hm (j : R.maximalCompact) (hj : j ∈ S) (Y : R.realKAlgebra) (t : ℝ) :
        R.maximalCompactOneParameter Y.property t * j ∈ S := by
      intro x hx
      rw [mul_assoc,map_mul,Module.End.mul_apply]
      exact τ.oneParameter_mem_preservers W Y (hd (R.compactTmul 1 Y)) t _ (hj x hx)
    obtain ⟨j,hj,hA⟩ := RealReductiveGroup.exists_aligned_compact D D S hs hne hm
    intro x hx
    have he := hu j hA _ (hj x hx)
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel_left] at he
    exact he
  have hg : E = ⊤ := by
    refine (τ.group_irreducible E ?_).resolve_left (fun h => hn (bot_unique (h ▸ hle)))
    intro k x hx
    simp only [E,Submodule.mem_iInf] at hx ⊢
    intro j
    change ρ j (ρ k x) ∈ U
    rw [← Module.End.mul_apply,← map_mul]
    exact hx (j*k)
  apply top_unique
  intro x hx
  have he : x ∈ E := hg.symm ▸ hx
  have h1 : ρ 1 x ∈ U := (show E ≤ U.comap (ρ 1) from iInf_le _ 1) he
  rwa [map_one,Module.End.one_apply] at h1

/-- A strict drop of the spectrum on every other aligned direction forces the
specified subspace to exhaust the top eigenspace. -/
theorem eigenspace_eq_of_aligned (D : R.realKAlgebra) (z : ℂ) {W U : Submodule ℂ τ.module.Space}
    (hn : W ≠ ⊥) (hd : ∀ Y, ∀ x ∈ W, π Y x ∈ W)
    (hu : U ≤ (π (ι D)).eigenspace z) (ht : W ≤ U ⊔ lowerSpectrum (π (ι D)) z.re)
    (hf : ∀ k, Ad k (ι D) = ι D → ∀ x ∈ U, ρ k⁻¹ x ∈ U)
    (hs : ∀ k, Aligned (ι D) (Ad k (ι D)) → Ad k (ι D) ≠ ι D →
      W ≤ lowerSpectrum (π (Ad k (ι D))) z.re) :
    (π (ι D)).eigenspace z = U := by
  apply eigenspace_eq_of_sup_lowerSpectrum hu
  apply τ.eq_top_of_aligned D hn hd
  intro k ha x hx
  by_cases he : Ad k (ι D) = ι D
  · obtain ⟨y,hy,v,hv,rfl⟩ := Submodule.mem_sup.mp (ht hx)
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,hf k he y hy,_,τ.lowerSpectrum_inv _ k _ _ (by rw [he]; exact hv),rfl⟩
  · exact Submodule.mem_sup_right (τ.lowerSpectrum_inv _ k _ _ (hs k ha he hx))

end VoganCompactType
end Langlands.RealReductive
