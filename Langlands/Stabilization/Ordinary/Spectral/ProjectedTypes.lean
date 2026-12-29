import Langlands.Stabilization.Ordinary.Spectral.MixedKernels

/-! # Two-sided type bounds after convolution and central projection -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

open MeasureTheory Langlands.Analysis Langlands.TraceFormula.Ordinary Langlands.FiniteVectors
open scoped Classical CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

open private orbit includeTest include_apply from Langlands.Stabilization.Ordinary.Spectral.KernelRank

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (f : C_c(G, ℂ))

private def vector (k : K) : (orbit K f).toSubmodule :=
  ⟨_, action_mem_orbitSpan (left K) k (f : G → ℂ)⟩

private def shifted (k : K) := includeTest K f (vector K f k)

private theorem shifted_apply (k : K) (x : G) : shifted K f k x = f (k.val⁻¹ * x) :=
  include_apply K f _ _

private def coeff : Module.Dual ℂ (orbit K f).toSubmodule →ₗ[ℂ] (K → ℂ) :=
  { toFun := fun l k => l (vector K f k)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- A common space of left and right coefficients, independent of the middle kernel. -/
def types : Submodule ℂ (K → ℂ) :=
  (coeff K f).range ⊔ (coeff K f).range.map (starLinearEquiv ℂ (A := K → ℂ)).toLinearMap

omit [IsTopologicalGroup G] in
theorem types_fg (hf : IsFiniteVector (left K) (f : G → ℂ)) : (types K f).FG := by
  let : FiniteDimensional ℂ (orbit K f).toSubmodule := hf
  have h := Submodule.fg_range (coeff K f)
  exact h.sup (h.map _)

private theorem coeff_mem (l : C_c(G, ℂ) →ₗ[ℂ] ℂ) :
    (fun k => l (shifted K f k)) ∈ types K f :=
  Submodule.mem_sup_left ⟨l.comp (includeTest K f),rfl⟩

private theorem conj_mem (l : C_c(G, ℂ) →ₗ⋆[ℂ] ℂ) :
    (fun k => l (shifted K f k)) ∈ types K f := by
  let a : C_c(G, ℂ) →ₗ[ℂ] ℂ := (starLinearEquiv ℂ (A := ℂ)).toLinearMap.comp l
  apply Submodule.mem_sup_right
  refine ⟨_, ⟨a.comp (includeTest K f),rfl⟩, ?_⟩
  funext k
  exact star_star (l (shifted K f k))

private def invTest : C_c(G, ℂ) →ₗ⋆[ℂ] C_c(G, ℂ) where
  toFun := UnitaryOrbit.involution
  map_add' g h := CompactlySupportedContinuousMap.ext fun x => star_add (g x⁻¹) (h x⁻¹)
  map_smul' c g := CompactlySupportedContinuousMap.ext fun x => star_smul c (g x⁻¹)

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    (dg : Measure G) [dg.IsHaarMeasure]

private def convolution : C_c(G, ℂ) →ₗ[ℂ] C_c(G, ℂ) →ₗ[ℂ] C_c(G, ℂ) where
  toFun g :=
    { toFun := compactlySupportedMulConvolution dg g
      map_add' := by
        intro a b
        ext x
        simp only [CompactlySupportedContinuousMap.add_apply,
          compactlySupportedMulConvolution_apply, mul_add]
        exact integral_add (integrable_compactlySupportedMulConvolution_integrand dg g a.continuous x)
          (integrable_compactlySupportedMulConvolution_integrand dg g b.continuous x)
      map_smul' := by
        intro c a
        ext x
        simp only [CompactlySupportedContinuousMap.smul_apply, compactlySupportedMulConvolution_apply,
          RingHom.id_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul] }
  map_add' := by
    intro a b
    refine LinearMap.ext fun g => CompactlySupportedContinuousMap.ext fun x => ?_
    change (∫ y, (a y + b y) * g (y⁻¹ * x) ∂dg) = _ + _
    simp only [add_mul]
    exact integral_add (integrable_compactlySupportedMulConvolution_integrand dg a g.continuous x)
      (integrable_compactlySupportedMulConvolution_integrand dg b g.continuous x)
  map_smul' := by
    intro c a
    refine LinearMap.ext fun g => CompactlySupportedContinuousMap.ext fun x => ?_
    change (∫ y, c * a y * g (y⁻¹ * x) ∂dg) = c * ∫ y, a y * g (y⁻¹ * x) ∂dg
    simp only [mul_assoc, integral_const_mul]

private theorem left_conv (g h b : C_c(G, ℂ)) (a : G) (he : ∀ x, h x = g (a * x)) (x : G) :
    convolution dg h b x = convolution dg g b (a * x) := by
  change (∫ y, h y * b (y⁻¹ * x) ∂dg) = ∫ y, g y * b (y⁻¹ * (a * x)) ∂dg
  rw [← integral_mul_left_eq_self (fun y => g y * b (y⁻¹ * (a * x))) a]
  simp only [he, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

private theorem right_conv (b : C_c(G, ℂ)) (k : K) (x : G) :
    convolution dg b (invTest (shifted K f k)) x =
      convolution dg b (invTest f) (x * k.val) := by
  change (∫ y, b y * star (shifted K f k (y⁻¹ * x)⁻¹) ∂dg) =
    ∫ y, b y * star (f (y⁻¹ * (x * k.val))⁻¹) ∂dg
  simp only [shifted_apply, mul_inv_rev, mul_assoc]

variable {Z : Subgroup G} (hz : IsClosed (Z : Set G)) (dz : Measure Z)
    [IsFiniteMeasureOnCompacts dz] (χ : Z →* Circle) (hc : Continuous χ)

include hz hc in
theorem projected_types (hZ : Z ≤ Subgroup.center G) (b : C_c(G, ℂ)) (x : G) :
    let p := CentralLift.project dz χ (compactlySupportedMulConvolution dg
      (compactlySupportedMulConvolution dg f b) (UnitaryOrbit.involution f))
    (fun k : K => p (k.val⁻¹ * x)) ∈ types K f ∧ (fun k : K => p (x * k.val)) ∈ types K f := by
  let T := convolution dg
  let E : C_c(G, ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp (CentralLift.linearProject dz χ hz hc)
  constructor
  · let a := E.comp ((T.flip (invTest f)).comp (T.flip b))
    refine (congrArg (fun t => t ∈ types K f) ?_).mp (coeff_mem K f a)
    funext k
    apply integral_congr_ae
    filter_upwards with z
    have he := left_conv dg (T f b) (T (shifted K f k) b) (invTest f) k.val⁻¹
      (left_conv dg f (shifted K f k) b k.val⁻¹ (shifted_apply K f k)) (z.val * x)
    rw [← mul_assoc, Subgroup.mem_center_iff.mp (hZ z.property) k.val⁻¹, mul_assoc] at he
    exact congrArg (· * (χ z : ℂ)) he
  · let a := E.comp ((T (T f b)).comp invTest)
    refine (congrArg (fun t => t ∈ types K f) ?_).mp (conj_mem K f a)
    funext k
    apply integral_congr_ae
    filter_upwards with z
    have he := right_conv K f dg (T f b) k (z.val * x)
    rw [mul_assoc] at he
    exact congrArg (· * (χ z : ℂ)) he

end Group

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj
open CentralDatum.Level
attribute [local instance] Measures.haar Measures.haarZ secondCountableDomain

/-- Before assuming any global lift, the centrally projected local kernels
already satisfy uniform two-sided coefficient bounds. -/
theorem Factors.projected_bound {F : Type} [Field F] [NumberField F]
    {B : GroupScheme (Spec (CommRingCat.of F))} [IsAffine B.X.left] [LocallyOfFiniteType B.X.hom]
    {A : CentralDatum F B} {L : A.Level} (m : L.Measures)
    (P : ∀ v : L.V, Factors (PlaceGroupPoints F B v.val)) (j : Factors.Index P) :
    ∃ W : Submodule ℂ (Factors.subgroup P → ℂ), W.FG ∧
      ∀ (b : C_c(L.Domain, ℂ)) (x : L.Domain),
        let p := CentralLift.project m.dz L.character (outerProduct m (pure m (Factors.outer P j)) b)
        (fun k : Factors.subgroup P => p (k.val⁻¹ * x)) ∈ W ∧
        (fun k : Factors.subgroup P => p (x * k.val)) ∈ W := by
  have := m.lc
  let g := pure m (Factors.outer P j)
  have hf : IsFiniteVector (left (Factors.subgroup P)) (g : L.Domain → ℂ) :=
    finite_product _ (Factors.subgroup P) (fun v => (P v).H)
      (fun v => (Factors.outer P j v : PlaceGroupPoints F B v.val → ℂ))
      (fun k => k.property) (fun v => (P v).finite (j v))
  exact ⟨_,types_fg _ _ hf,projected_types _ g m.dg L.closed_centre m.dz L.character
    L.continuous_character L.centre_le⟩

end Langlands.Stabilization.Ordinary.Spectral.KernelRank
