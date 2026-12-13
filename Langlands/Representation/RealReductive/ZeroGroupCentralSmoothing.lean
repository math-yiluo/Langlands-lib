import Langlands.Algebra.CentralLieProjection
import Langlands.Algebra.LieCentralRadicalBaseChange
import Langlands.Representation.RealReductive.ZeroIdentityComponentSplitRank
import Langlands.Representation.RealReductive.SmoothScalarCompactIntegral
import Langlands.Representation.RealReductive.SmoothCentralBitranslation
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

/-! # Central equations after projecting the differentiation directions -/

set_option autoImplicit false
noncomputable section

open MeasureTheory UniversalEnvelopingAlgebra Langlands.Algebra Langlands.LinearLieGroup
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (hI : R.IsInnerType)

local notation "Ug" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "S" => R.smoothScalarFunctions
local notation "D" => R.smoothScalarRightEnveloping

/-- The projection onto the Lie algebra of the zero group, as an endomorphism. -/
def zeroDirection : R.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra :=
  (R.zeroLieInclusion hI).comp (R.zeroLieProjectionHom hI)

theorem zeroDirection_mem (X : R.lieAlgebra) : R.zeroDirection hI X ∈ R.lieZeroGroup :=
  R.zeroLieInclusion_mem_lieZeroGroup hI _

theorem zeroDirection_eq {X : R.lieAlgebra} (hX : X ∈ R.lieZeroGroup) :
    R.zeroDirection hI X = X := by
  obtain ⟨Y, rfl⟩ := R.exists_zeroLieInclusion_eq hI hX
  exact congrArg (R.zeroLieInclusion hI) (R.lieZeroProjection_zeroLieInclusion hI Y)

/-- Extension of the projection to the complex enveloping algebra. -/
def zeroDirectionMap : Ug →ₐ[ℂ] Ug :=
  envelopingMap (LieCentralRadical.baseChangeHom (K := ℂ) (R.zeroDirection hI))

theorem zeroDirectionMap_real (X : R.lieAlgebra) :
    R.zeroDirectionMap hI (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)) =
      ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] R.zeroDirection hI X) := by
  rw [zeroDirectionMap, envelopingMap_ι, LieCentralRadical.baseChangeHom_tmul]

theorem zeroDirectionMap_mem_center (z : R.envelopingCenter) :
    R.zeroDirectionMap hI z.val ∈ R.envelopingCenter := by
  refine LieCasimir.lift_lieProjection_mem_center
    (LieCentralRadical.baseChangeHom (K := ℂ) (R.zeroDirection hI)) ?_ z.property
  intro X Y
  induction X using TensorProduct.inductionOn with
  | tmul a X =>
    rw [LieCentralRadical.baseChangeHom_tmul, ← TensorProduct.tmul_sub]
    have he : X - R.zeroDirection hI X = (R.lieSplitProjection X : R.lieAlgebra) := by
      exact sub_eq_iff_eq_add'.mpr (R.zeroLieInclusion_lieZeroProjection_add hI X).symm
    rw [he]
    induction Y using TensorProduct.inductionOn with
    | tmul b Y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, ← lie_skew,
        R.lie_eq_zero_of_mem_lieSplitComponent_left (R.lieSplitProjection X).property Y,
        neg_zero, TensorProduct.tmul_zero]
    | add Y Z hy hz => rw [add_lie, hy, hz, add_zero]
  | add X X' hx hx' => rw [map_add, add_sub_add_comm, lie_add, hx, hx', add_zero]

private theorem projectedFinite {V : Type x} [AddCommGroup V] [Module ℂ V]
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) (hv : IsEnvelopingCenterFinite R d v) :
    ∃ d' : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V, IsEnvelopingCenterFinite R d' v ∧
      ∀ u : Ug, lift ℂ d' u = lift ℂ d (R.zeroDirectionMap hI u) := by
  let q : R.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra := LieCentralRadical.baseChangeHom (K := ℂ) (R.zeroDirection hI)
  have he (u : Ug) : lift ℂ (d.comp q) u = lift ℂ d (R.zeroDirectionMap hI u) := by
    have he' : lift ℂ (d.comp q) = (lift ℂ d).comp (R.zeroDirectionMap hI) := by
      refine envelopingAlgHom_ext (F₁ := lift ℂ (d.comp q))
        (F₂ := (lift ℂ d).comp (R.zeroDirectionMap hI)) ?_
      intro X
      rw [AlgHom.comp_apply, zeroDirectionMap, envelopingMap_ι, lift_ι_apply, lift_ι_apply]
      rfl
    exact DFunLike.congr_fun he' u
  have hv' : IsEnvelopingCenterFinite R (d.comp q) v := by
    unfold IsEnvelopingCenterFinite at hv ⊢
    have hle : Submodule.span ℂ (Set.range fun z : R.envelopingCenter => lift ℂ (d.comp q) z.val v) ≤
        Submodule.span ℂ (Set.range fun z : R.envelopingCenter => lift ℂ d z.val v) := by
      apply Submodule.span_mono
      rintro _ ⟨z, rfl⟩
      exact ⟨⟨_, R.zeroDirectionMap_mem_center hI z⟩,
        (congrArg (fun T : Module.End ℂ V => T v) (he z.val)).symm⟩
    exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact ⟨_, hv', he⟩

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "IM" => 𝓘(ℝ, R.lieAlgebra)

/-- The projected central annihilator of a center-finite smooth function has finite codimension. -/
theorem exists_projectedCentralAnnihilator {f : G → ℂ} (hf : IsEnvelopingCenterFiniteFunction R f) :
    ∃ (F : S) (I : Ideal R.envelopingCenter), (F : G → ℂ) = f ∧
      Module.Finite ℂ (R.envelopingCenter ⧸ I) ∧ ∀ z ∈ I, D (R.zeroDirectionMap hI z.val) F = 0 := by
  obtain ⟨V, d, v, rfl, hs, hd, hv⟩ := hf
  have hV : V ≤ S := fun g hg => hs ⟨g, hg⟩
  obtain ⟨d', hv', he⟩ := R.projectedFinite hI d v hv
  refine ⟨Submodule.inclusion hV v, centralAnnihilator d' v, rfl,
    finiteDimensional_quotient_centralAnnihilator _ _ hv', fun z hz => ?_⟩
  rw [mem_centralAnnihilator, he] at hz
  rw [← R.smoothScalarRightEnveloping_inclusion hV d hd, hz, map_zero]

variable {X : Type x} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  (a : C(X, ℂ)) (j : C(X, G))

private theorem smooth_mul_pullback (f : S) :
    ContMDiff ((IM).prod (IM)) 𝓘(ℝ, ℂ) ∞ (fun p : G × G => (f : G → ℂ) (p.1 * p.2)) :=
  ContMDiff.comp (show ContMDiff IM 𝓘(ℝ, ℂ) ∞ (f : G → ℂ) from f.2)
    (contMDiff_fst.mul contMDiff_snd)

include hI in
/-- Compactly weighted integration of right translates preserves each homogeneous
central differential equation. -/
theorem exists_smoothIntegral_of_right_translates (f : S) :
    ∃ F : S, (∀ g, (F : G → ℂ) g = ∫ s, a s * (f : G → ℂ) (g * j s) ∂μ) ∧
      ∀ z : R.envelopingCenter, D z.val f = 0 → D z.val F = 0 := by
  let Q (p : G × G) := (f : G → ℂ) (p.1 * p.2)
  have hQ := R.smooth_mul_pullback f
  refine ⟨R.smoothScalarCompactIntegral μ a j Q hQ, fun _ => rfl, fun z hz => ?_⟩
  apply Subtype.ext
  funext g
  rw [R.smoothScalarCompactIntegral_enveloping]
  have he (y : G) : R.smoothScalarFamilySection Q hQ y = R.smoothScalarBiTranslate 1 y f := by
    ext x
    simp [smoothScalarFamilySection, Q]
  simp only [he, R.smoothCentralBitranslation hI, hz, map_zero, Submodule.coe_zero, Pi.zero_apply,
    smul_zero, integral_zero]

end Langlands.RealReductive.RealReductiveGroup
