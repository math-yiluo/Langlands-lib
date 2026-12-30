import Langlands.Algebra.ReductiveAdjointCentralizer
import Langlands.Endoscopy.Weighted.LeviDiscriminantProof
import Langlands.Endoscopy.Weighted.OrbitalSlicesProof
import Langlands.Endoscopy.LieKernel.CartanSaturationNonNilpotent

/-! # The centralizer and the transverse determinant -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.CartanSaturation.Descent

open LieAlgebra Weighted Langlands.Algebra Filter LocalField
open scoped _root_.Topology

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] {s : L}

local notation "H" => adjointCentralizer (K := F) s
local notation "P" => LinearMap.range (ad F L s)
local notation "D" => adjointCentralizerTransverseAction (K := F) s

theorem range_le (z : H) (hz : IsUnit (D z)) : P ≤ (ad F L (z : L)).range := by
  intro x hx
  obtain ⟨v, hv⟩ := ((Module.End.isUnit_iff _).mp hz).surjective ⟨x, hx⟩
  exact ⟨v.val, congrArg Subtype.val hv⟩

variable [FiniteDimensional F L]

private theorem kernel_le_and_discriminant (hs : (ad F L s).IsSemisimple)
    (w : H) (hw : IsUnit (D w)) :
    (∀ x : L, ⁅(w : L), x⁆ = 0 → x ∈ H) ∧
    lieDiscriminant F w.val = lieDiscriminant F w * LinearMap.det (D w) := by
  let e : (H × P) ≃ₗ[F] L := Submodule.prodEquivOfIsCompl _ _ (isCompl_adjointCentralizer_range hs)
  let A := (ad F H w).prodMap (D w)
  have he : ∀ u, e (A u) = ⁅(w : L), e u⁆ := by
    intro u
    change ⁅(w : L), u.1.val⁆ + ⁅(w : L), u.2.val⁆ = ⁅(w : L), u.1.val + u.2.val⁆
    exact (lie_add _ _ _).symm
  have hi := ((Module.End.isUnit_iff _).mp hw).injective
  constructor
  · intro x hx
    obtain ⟨⟨v, p⟩, rfl⟩ := e.surjective x
    have hA : A (v, p) = 0 := e.injective (by rw [he, hx, map_zero])
    have hp : D w p = 0 := congrArg Prod.snd hA
    have hp' : p = 0 := hi (hp.trans (map_zero _).symm)
    subst p
    change (v : L) + (0 : L) ∈ H
    rw [add_zero]
    exact v.2
  · have ha : ad F L w.val = e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap := by
      refine LinearMap.ext fun x => ?_
      change ⁅(w : L), x⁆ = e (A (e.symm x))
      rw [he, e.apply_symm_apply]
    change detModuloKernel (ad F L w.val) = detModuloKernel (ad F H w) * _
    rw [ha, LeviDiscriminant.detModuloKernel_conj]
    exact LeviDiscriminant.detModuloKernel_prodMap _ _ hi

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Near the base point the transverse determinant has constant nonzero modulus.
Every centralizer there is contained in the slice. -/
theorem transverse_factor (hs : (ad F L s).IsSemisimple)
    [TopologicalSpace H] [IsModuleTopology F H] (z : H) (hz : IsUnit (D z)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ w : H in 𝓝 z, (∀ x : L, ⁅(w : L), x⁆ = 0 → x ∈ H) ∧
      lieDiscriminantFactor F w.val = lieDiscriminantFactor F w * d := by
  let b := Module.finBasis F P
  have : IsModuleTopology F (Matrix (Fin (Module.finrank F P)) (Fin (Module.finrank F P)) F) :=
    inferInstanceAs (IsModuleTopology F (Fin _ → Fin _ → F))
  have hf : Continuous fun w : H => LinearMap.det (D w) := by
    simp_rw [← LinearMap.det_toMatrix b]
    exact (IsModuleTopology.continuous_of_linearMap ((LinearMap.toMatrix b b).toLinearMap ∘ₗ D)).matrix_det
  let a := residueNormalizedAbsoluteValue F
  have hne := ((LinearMap.isUnit_iff_isUnit_det _).mp hz).ne_zero
  have hpos := a.pos hne
  refine ⟨Real.sqrt (a (LinearMap.det (D z))), Real.sqrt_pos.2 hpos, ?_⟩
  filter_upwards [(hf.tendsto z).eventually
    (Unramified.eventually_residueNormalizedAbsoluteValue_eq hne)] with w hw
  have hunit : IsUnit (D w) := by
    rw [LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h
    rw [h, map_zero] at hw
    exact hpos.ne hw
  obtain ⟨hk, hd⟩ := kernel_le_and_discriminant hs w hunit
  refine ⟨hk, ?_⟩
  rw [lieDiscriminantFactor, lieDiscriminantFactor, hd, map_mul, hw,
    Real.sqrt_mul (AbsoluteValue.nonneg _ _)]

omit [FiniteDimensional F L] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] in
/-- A transporter fixing the centre of this slice automatically stabilizes
the slice since the defining element belongs to its centre. -/
theorem restrict_equiv (g : L ≃ₗ⁅F⁆ L) (hg : ∀ c ∈ center F H, g (c : L) = c) :
    ∃ b : H ≃ₗ⁅F⁆ H, (∀ c ∈ center F H, b c = c) ∧ ∀ v : H, (b v : L) = g (v : L) := by
  let t : H := ⟨s, lie_self s⟩
  have ht : t ∈ center F H := by
    refine (LieModule.mem_maxTrivSubmodule F H H t).mpr fun x => Subtype.ext ?_
    change ⁅(x : L), s⁆ = 0
    rw [← lie_skew, (show ⁅s, (x : L)⁆ = 0 from x.2), neg_zero]
  have hgs : g s = s := hg _ ht
  have hmem (x : L) : g x ∈ H ↔ x ∈ H := by
    change ⁅s, g x⁆ = 0 ↔ ⁅s, x⁆ = 0
    have heq : ⁅s, g x⁆ = g ⁅s, x⁆ := by rw [LieEquiv.map_lie, hgs]
    rw [heq]
    exact ⟨fun h => g.injective (h.trans (map_zero g).symm), fun h => by rw [h, map_zero]⟩
  have hmap : (H).map g.toLieHom = H := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hmem v).mpr hv
    · intro hx
      obtain ⟨v, rfl⟩ := g.surjective x
      exact ⟨v, (hmem v).mp hx, rfl⟩
  exact ⟨LieEquiv.ofSubalgebras H H g hmap, fun c hc => Subtype.ext (hg c hc), fun _ => rfl⟩

end Langlands.Endoscopy.LieKernel.CartanSaturation.Descent
