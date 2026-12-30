import Langlands.Stabilization.Ordinary.Spectral.SliceIntegral

/-! Infinite slices of the two-sided level kernels. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5400

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj CompactlySupported Classical Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.TraceFormula.Ordinary
open Langlands.RealReductive Langlands.HarmonicAnalysis Langlands.Analysis

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

open CentralFibre CentralDatum.Level
open private closed from Langlands.Stabilization.Ordinary.Spectral.PureLevelKernel
attribute [local instance] Measures.haar Measures.haarZ secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} {L : A.Level}

local notation "I∞" => InfiniteAdelicGroupPoints F G
local notation "Y" => PlacesPoints F G L.V

/-- Insert arbitrary infinite components, without any condition on the height. -/
def archInclusion (L : A.Level) : I∞ →ₜ* PlacesPoints F G L.V :=
  (atPlaces F G L.V).comp (ofInfinite F G)

private def archProjection (L : A.Level) : PlacesPoints F G L.V →ₜ* I∞ :=
  (infinite F G).comp (ofPlaces F G L.V)

private theorem arch_component (w : NumberField.InfinitePlace F) (hw : Sum.inl w ∈ L.V)
    (y : Y) : archInclusion L (archProjection L y) ⟨Sum.inl w,hw⟩ = y ⟨Sum.inl w,hw⟩ := by
  refine Eq.trans ?_ (atPlace_ofPlaces F G L.V ⟨Sum.inl w,hw⟩ y)
  change atInfinitePlace F G w (ofInfinite F G (infinite F G (ofPlaces F G L.V y))) =
    atInfinitePlace F G w (ofPlaces F G L.V y)
  rw [atInfinitePlace_eq_atPlace_infinite, infinite_ofInfinite, atInfinitePlace_eq_atPlace_infinite]

section
variable (P : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val)) (j : Factors.Index P)

/-- The archimedean factors of the original product, on the ambient level group. -/
def archValue (y : Y) : ℂ :=
  ∏ v : L.V, if v.val.isLeft then (P v).kernel (j v) (y v) else 1

private def finiteValue (y : Y) : ℂ :=
  ∏ v : L.V, if v.val.isLeft then 1 else (P v).kernel (j v) (y v)

private theorem continuous_finiteValue : Continuous (finiteValue P j) := by
  apply continuous_finsetProd
  intro v _
  by_cases hv : v.val.isLeft = true
  · simp only [ite_eq_left hv]
    exact continuous_const
  simp only [ite_eq_right hv]
  exact ((P v).kernel (j v)).continuous.comp (continuous_apply v)

private def productKernel {V : Type} [Fintype V] {B : V → Type} [∀ v, Group (B v)]
    [∀ v, TopologicalSpace (B v)] (f : ∀ v, C_c(B v, ℂ)) : C_c((∀ v, B v), ℂ) where
  toFun y := ∏ v, f v (y v)
  continuous_toFun := continuous_finsetProd _ fun v _ => (f v).continuous.comp (continuous_apply v)
  hasCompactSupport' :=
    (isCompact_univ_pi (fun v => (f v).hasCompactSupport)).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_piTensor_subset fun v => (f v : B v → ℂ))

private def fullKernel : C_c(Y, ℂ) :=
  productKernel (B := fun v : L.V => PlaceGroupPoints F G v.val) fun v => (P v).kernel (j v)

private theorem split_kernel (y x : Y) (a : I∞) :
    fullKernel P j (y * archInclusion L a * x) =
      finiteValue P j (y * x) * archValue P j (archInclusion L (archProjection L y * a) * x) := by
  unfold finiteValue archValue
  rw [← Finset.prod_mul_distrib, map_mul (archInclusion L)]
  change (∏ v : L.V, (P v).kernel (j v) ((y * archInclusion L a * x) v)) = _
  apply Finset.prod_congr rfl
  rintro ⟨w,hw⟩ _
  cases w with
  | inl w =>
    simp only [Sum.isLeft_inl, ↓reduceIte, one_mul, Pi.mul_apply, arch_component w hw]
  | inr w =>
    have h1 : archInclusion L a ⟨Sum.inr w,hw⟩ = 1 := by
      change AdelicGroupPoints.atPlace F G (.inr w) (ofInfinite F G a) = 1
      rw [atPlace_inr_ofInfinite]
    simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, Pi.mul_apply, h1, mul_one]

variable [LocallyOfFiniteType G.X.hom]

/-- The full convolution and central projection preserve smooth extension of
the archimedean part of the right kernel along the height subgroup. -/
theorem infinite_regular (m : L.Measures) (hV : ∀ v, Sum.inl v ∈ L.V) {d : ℕ}
    (hd : SmoothOfRelativeDimension d G.X.hom)
    (hφ : ∀ x : L.Domain, (fun a : I∞ => archValue P j (archInclusion L a * x.val)) ∈
      InfinitePlotSmoothFunctions F G)
    (b : C_c(L.Domain, ℂ)) (x : L.Domain) :
    ∃ φ : InfinitePlotSmoothFunctions F G,
      ∀ (a : I∞) (ha : ofInfinite F G a ∈ normOneSubgroup F G),
        φ.val a = CentralLift.project m.dz L.character
          (outerProduct m (pure m (Factors.outer P j)) b) (LevelRegularity.insert L hV a ha * x) := by
  have := m.lc
  have : LocallyCompactSpace L.centre := L.closed_centre.locallyCompactSpace
  have : SecondCountableTopology L.centre :=
    TopologicalSpace.Subtype.secondCountableTopology (L.centre : Set L.Domain)
  have hx := closed (localDomain L.V A.Z)
  let h := compactlySupportedMulConvolution m.dg (pure m (Factors.outer P j)) b
  let u : L.centre × L.Domain → Y := fun t => t.2.val⁻¹ * t.1.val.val
  have hu : Continuous u := (continuous_subtype_val.comp continuous_snd).inv.mul
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  let g := fun a : I∞ => SliceIntegral.integrand h (fullKernel P j) L.character x (archInclusion L a)
  let w : L.centre × L.Domain → ℂ := fun t =>
    h t.2 * (L.character t.1 : ℂ) * finiteValue P j (u t * x.val)
  have hw : Continuous w := ((h.continuous.comp continuous_snd).mul
    (continuous_subtype_val.comp (L.continuous_character.comp continuous_fst))).mul
      ((continuous_finiteValue P j).comp (hu.mul continuous_const))
  have hs : (fun a => ∫ t, g a t ∂m.dz.prod m.dg) ∈ InfinitePlotSmoothFunctions F G := by
    apply SliceIntegral.smooth (m.dz.prod m.dg) hd g hw ((archProjection L).continuous.comp hu) (hφ x)
    · intro a t
      change h t.2 * (L.character t.1 : ℂ) * fullKernel P j (u t * archInclusion L a * x.val) = _
      rw [split_kernel, ← mul_assoc]
      rfl
    · intro U hU
      obtain ⟨S,hS,hg⟩ := SliceIntegral.compact hx L.closed_centre h (fullKernel P j)
        L.character x (hU.image (archInclusion L).continuous)
      exact ⟨S,hS,fun a ha => hg _ (mem_image_of_mem _ ha)⟩
  refine ⟨⟨_,hs⟩,fun a ha => ?_⟩
  exact SliceIntegral.on_subgroup hx L.closed_centre h (fullKernel P j) L.character x m.dz m.dg
    L.continuous_character (UnitaryOrbit.involution (pure m (Factors.outer P j)))
    (right_kernel m P j) (LevelRegularity.insert L hV a ha)

end
end Langlands.Stabilization.Ordinary.Spectral.KernelRank
