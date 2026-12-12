import Langlands.Algebra.EnvelopingCenterQuotients
import Langlands.Algebra.LieCentralRadicalBaseChange
import Langlands.Representation.RealReductive.CoefficientAsymptoticsInputs
import Langlands.Representation.RealReductive.ZeroIdentityComponentSplitRank
import Langlands.Representation.RealReductive.ZeroGroupTestFunction

/-! # Finiteness properties under projection off the split centre -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean Langlands.Algebra Langlands.Algebra.LieCentralRadical
open scoped TensorProduct Manifold ContDiff

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (hR : R.IsInnerType)

/-- The differential of the projection to the zero group followed by inclusion. -/
def zeroLieEndomorphism : R.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra :=
  (R.zeroLieInclusion hR).comp (R.zeroLieProjectionHom hR)

private theorem projectLie_sub_lie (X Y : R.lieAlgebra) : ⁅X - zeroLieEndomorphism hR X, Y⁆ = 0 := by
  have he : X - zeroLieEndomorphism hR X = (R.lieSplitProjection X : R.lieAlgebra) :=
    sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact (R.zeroLieInclusion_lieZeroProjection_add hR X).symm)
  rw [he]
  exact R.lie_eq_zero_of_mem_lieSplitComponent_left (R.lieSplitProjection X).property Y

private theorem projectComplex_sub_lie (X Y : R.complexLieAlgebra) :
    ⁅X - baseChangeHom (K := ℂ) (zeroLieEndomorphism hR) X, Y⁆ = 0 := by
  induction X using TensorProduct.inductionOn with
  | add X X' hX hX' => rw [map_add, add_sub_add_comm, add_lie, hX, hX', zero_add]
  | tmul a X =>
    induction Y using TensorProduct.inductionOn with
    | add Y Y' hY hY' => rw [LieRing.lie_add, hY, hY', zero_add]
    | tmul b Y =>
      rw [baseChangeHom_tmul, ← TensorProduct.tmul_sub, LieAlgebra.ExtendScalars.bracket_tmul,
        projectLie_sub_lie, TensorProduct.tmul_zero]

private theorem centerFinite_project {W : Type w} [AddCommGroup W] [Module ℂ W]
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (x : W) (hx : IsEnvelopingCenterFinite R d x) :
    IsEnvelopingCenterFinite R (d.comp (baseChangeHom (K := ℂ) (zeroLieEndomorphism hR))) x := by
  let p := baseChangeHom (K := ℂ) (zeroLieEndomorphism hR)
  let c := LieEnvelopingEquiv.centerMapOfComplement p id
    (fun X Y => projectComplex_sub_lie hR X (p Y))
  have he : UniversalEnvelopingAlgebra.lift ℂ (d.comp p) =
      (UniversalEnvelopingAlgebra.lift ℂ d).comp (LieEnvelopingEquiv.map p) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change UniversalEnvelopingAlgebra.lift ℂ (d.comp p) (UniversalEnvelopingAlgebra.ι ℂ X) =
      UniversalEnvelopingAlgebra.lift ℂ d (LieEnvelopingEquiv.map p (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [LieEnvelopingEquiv.map_generator, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  unfold IsEnvelopingCenterFinite at hx ⊢
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun z : R.envelopingCenter =>
    UniversalEnvelopingAlgebra.lift ℂ d z.val x))
  apply Submodule.span_mono
  rintro _ ⟨z, rfl⟩
  refine ⟨c z, ?_⟩
  exact congrArg (fun a => a x) (DFunLike.congr_fun he z.val).symm

/-- The pullback from the zero group after restriction preserves centre finiteness. -/
theorem IsEnvelopingCenterFiniteFunction.zeroProjection {f : G → ℂ}
    (hf : IsEnvelopingCenterFiniteFunction R f) :
    IsEnvelopingCenterFiniteFunction R (fun g => f (R.zeroProjection hR g)) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  obtain ⟨V, d₀, x, rfl, hs, hd, hx₀⟩ := hf
  let F : V →ₗ[ℂ] G → ℂ := LinearMap.pi fun g =>
    (LinearMap.proj (R.zeroProjection hR g : G)).comp V.subtype
  let dπ := d₀.comp (baseChangeHom (K := ℂ) (zeroLieEndomorphism hR))
  have hx : IsEnvelopingCenterFinite R dπ x := centerFinite_project hR d₀ x hx₀
  have hdiff (X : R.lieAlgebra) (y : V) (g : G) :
      F (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) y) g = deriv (fun t : ℝ => F y (g * R.exp (t • X))) 0 := by
    change (d₀ ((1 : ℂ) ⊗ₜ[ℝ] zeroLieEndomorphism hR X) y : G → ℂ) (R.zeroProjection hR g) = _
    rw [hd]
    congr 1
    funext t
    change (y : G → ℂ) _ = (y : G → ℂ) (R.zeroProjection hR (g * R.exp (t • X)))
    rw [R.mul_exp_eq_mul hR g, R.zeroProjection_mul, Subgroup.coe_mul, R.coe_exp_zeroReductive,
      map_smul, map_smul]
    rfl
  have hstable (Z : R.complexLieAlgebra) : F.ker ≤ F.ker.comap (dπ Z) := by
    intro y hy
    change F (dπ Z y) = 0
    have hy₀ : F y = 0 := LinearMap.mem_ker.mp hy
    induction Z using TensorProduct.inductionOn with
    | tmul z X =>
      have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hreal : F (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) y) = 0 := by
        ext g
        rw [hdiff, hy₀]
        simp
      rw [hz, map_smul, LinearMap.smul_apply, map_smul, hreal, smul_zero]
    | add Z W hZ hW =>
      rw [map_add, LinearMap.add_apply, map_add, hZ, hW, add_zero]
  let quotient := Langlands.Algebra.UniversalEnveloping.quotientLieAction dπ F.ker hstable
  let e := F.quotKerEquivRange
  let d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F.range :=
    (e.conjAlgEquiv ℂ).toAlgHom.toLieHom.comp quotient
  have hF (Z : R.complexLieAlgebra) (y : V) :
      F.rangeRestrict (dπ Z y) = d Z (F.rangeRestrict y) := by
    change e (F.ker.mkQ (dπ Z y)) = e (quotient Z (e.symm (e (F.ker.mkQ y))))
    rw [e.symm_apply_apply]
    rfl
  refine ⟨F.range, d, F.rangeRestrict x, rfl, ?_, ?_, ?_⟩
  · intro f
    obtain ⟨y, hy⟩ := f.property
    rw [← hy]
    have he : F y = R.extendTestFunction hR 1 (fun g => (y : G → ℂ) g) := by
      funext g
      simp [RealReductiveGroup.extendTestFunction, F]
    rw [he]
    exact
      R.contMDiff_extendTestFunction hR 1 (by simp [continuous_const]) (R.contMDiff_restrict hR (hs y))
  · intro X f g
    obtain ⟨y, hy⟩ := f.property
    have hf : F.rangeRestrict y = f := Subtype.ext hy
    rw [← hf, ← hF]
    exact hdiff X y g
  · unfold IsEnvelopingCenterFinite at hx ⊢
    have hspan :
        Set.range (fun z : R.envelopingCenter =>
          UniversalEnvelopingAlgebra.lift ℂ d z.val (F.rangeRestrict x)) =
        F.rangeRestrict '' Set.range (fun z : R.envelopingCenter =>
          UniversalEnvelopingAlgebra.lift ℂ dπ z.val x) := by
      rw [← Set.range_comp]
      congr 1
      funext z
      exact (envelopingAction_intertwine dπ d F.rangeRestrict hF z.val x).symm
    rw [hspan, Submodule.span_image]
    infer_instance

/-- The projection fixes compact elements, so it commutes with compact translations. -/
theorem IsKBifiniteFunction.zeroProjection {f : G → ℂ} (hf : IsKBifiniteFunction R f) :
    IsKBifiniteFunction R (fun g => f (R.zeroProjection hR g)) := by
  let F : (G → ℂ) →ₗ[ℂ] G → ℂ := LinearMap.pi fun g => LinearMap.proj (R.zeroProjection hR g : G)
  have he (k : R.maximalCompact) : (R.zeroProjection hR k : G) = k :=
    congrArg Subtype.val (R.zeroProjection_zeroGroup hR ⟨k, R.maximalCompact_le_zeroGroup k.2⟩)
  unfold IsKBifiniteFunction at hf ⊢
  let S := Set.range fun k : R.maximalCompact × R.maximalCompact =>
    fun g => f ((k.1 : G) * g * (k.2 : G))
  apply Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ S).map F)
  rw [← Submodule.span_image]
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  refine ⟨_, ⟨k, rfl⟩, ?_⟩
  funext g
  simp only [map_mul, Subgroup.coe_mul, he]
  rfl

end Langlands.RealReductive
