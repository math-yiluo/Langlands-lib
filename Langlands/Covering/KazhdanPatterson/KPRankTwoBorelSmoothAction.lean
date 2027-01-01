import Langlands.Covering.KazhdanPatterson.KPRankTwoEisensteinValue
import Langlands.Covering.KazhdanPatterson.KPTruncationCompactAverageProof
import Langlands.Global.AdelicInducedConvolutionSmooth
import Langlands.Global.AdelicMaximalCompactFactors
import Langlands.Analysis.CompactHeightAverage
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
open scoped Real
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (proj : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
local notation "P[" S "]" => Standard.parabolicScheme i ν (ArthurTruncation.StandardIndex.roots S)
open scoped Classical TensorProduct
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace
open Langlands.FiniteVectors Langlands.CompactRepresentativeWeights

section Averaging
variable {L : Subgroup (InfiniteAdelicGroupPoints F G)} [CompactSpace L]
  (m : Measure L) [IsFiniteMeasure m]

omit [IsAffineHom G.X.hom] in
private theorem detect_scalar [m.IsHaarMeasure] [m.InnerRegularCompactLTTop]
    (a b : C_c(H, ℂ)) {f : H → ℂ} (hf : Continuous f) (c : ℂ) (y : H)
    (h : ∀ w ∈ finiteWeights, rightConvolution F G (leftCompactKernelAverage m w a) f y =
      c * rightConvolution F G (leftCompactKernelAverage m w b) f y) :
    rightConvolution F G a f y = c * rightConvolution F G b f y := by
  let r (k : L) := y * ofInfinite F G k
  have hr : Continuous r := continuous_const.mul ((ofInfinite F G).continuous.comp continuous_subtype_val)
  let A : C(L, ℂ) := ⟨_, (continuous_rightConvolution_of_continuous a.continuous
    a.hasCompactSupport hf).comp hr⟩
  let B : C(L, ℂ) := ⟨_, ((continuous_rightConvolution_of_continuous b.continuous
    b.hasCompactSupport hf).comp hr).const_mul c⟩
  have hab : A = B := by
    apply Langlands.Analysis.CompactHeightAverage.eq_of_finiteWeights m
    intro w hw
    have he := h w hw
    rw [rightConvolution_leftCompactKernelAverage m w (h := ⇑a) a.continuous a.hasCompactSupport hf,
      rightConvolution_leftCompactKernelAverage m w (h := ⇑b) b.continuous b.hasCompactSupport hf,
      ← integral_const_mul] at he
    refine he.trans (integral_congr_ae (ae_of_all _ fun k => ?_))
    exact mul_left_comm c (w k) (rightConvolution F G b f (r k))
  have he := DFunLike.congr_fun hab 1
  change rightConvolution F G a f (r 1) = c * rightConvolution F G b f (r 1) at he
  simpa only [r, Subgroup.coe_one, map_one, mul_one] using he

omit [IsAffineHom G.X.hom] in
private theorem average_induced {P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine P.X.left]
    {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (hk : IsIwasawaCompact p K)
    (x : ComplexCharacterParameter F P) {φ : H → ℂ} (hφ : Continuous φ) (a b : C_c(H, ℂ))
    (c : ℂ) (h : ∀ g, hk.inducedConvolution x a φ g = c * hk.inducedConvolution x b φ g)
    (w : C(L, ℂ)) (y : H) :
    hk.inducedConvolution x (leftCompactKernelAverage m w a) φ y =
      c * hk.inducedConvolution x (leftCompactKernelAverage m w b) φ y := by
  have he (u : H → ℂ) (g : H) : hk.inducedConvolution x u φ g * hk.heightPower x g =
      rightConvolution F G u (hk.parameterTwist φ x) g :=
    hk.parameterTwist_inducedConvolution x u φ g
  apply mul_right_cancel₀ (hk.heightPower_ne_zero x y)
  rw [mul_assoc,he,he,
    rightConvolution_leftCompactKernelAverage m w (h := ⇑a) a.continuous a.hasCompactSupport (hk.continuous_parameterTwist hφ x),
    rightConvolution_leftCompactKernelAverage m w (h := ⇑b) b.continuous b.hasCompactSupport (hk.continuous_parameterTwist hφ x),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [← he, ← he, h, mul_assoc c, mul_left_comm (w k)]

end Averaging

variable (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (Standard.parabolicHom i ν J.roots))
local notation "im" => imaginaryParameter F P[J]

include hν in
/-- Compact averages transfer the scalar identity on induced convolutions
to the smooth Eisenstein convolutions without a finite-span assumption. -/
theorem LineWordAction.of_smooth_induced (hk : IsMaximalCompactSubgroup F G K) (hr : IsClosedSubgroup rho)
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    {Ix W : Type} {φ : Ix → H → ℂ} {E : Ix → Λ → H → ℂ} {u : C_c(H, ℂ)}
    {U : List (W × ℕ × ℤ) → C_c(H, ℂ)} {z : Ix → ℝ → W → Pair}
    (ha : ∀ (j : Ix) (f : C_c(H, ℂ)), IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) f →
      ∃ B : Λ → H → ℂ, Nonempty (StandardExpansion hG hi D J hK rho hs hc proj (φ j) f B) ∧
        ∀ t : RealCharacterParameter F P[J], ∀ g,
          rightConvolution F G f (E j (im t)) g = B (im t) g)
    (hφ : ∀ j, Continuous (φ j)) (hE : ∀ j x, Continuous (E j (im (er x).val)))
    (hu : IsAdelicTestFunction F G u) (hU : ∀ l, IsAdelicTestFunction F G (U l))
    (hz : ∀ l j (t : ℝ) y, let x := im (er (fun _ => t)).val
      (hK J).inducedConvolution x (U l) (φ j) y =
        word l (z j t) * (hK J).inducedConvolution x u (φ j) y) :
    LineWordAction hG hi J er E u U z := by
  let L := K.comap (ofInfinite F G).toMonoidHom
  have : CompactSpace L := isCompact_iff_compactSpace.mp hk.isMaximalCompact_comap_ofInfinite.1
  have : SecondCountableTopology (InfiniteAdelicGroupPoints F G) :=
    InfiniteAdelicGroupPoints.secondCountableTopology F G
  have : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology _
  let m : Measure L := Measure.haar
  intro l j t g
  apply detect_scalar m (U l) u (hE j (fun _ => t)) (word l (z j t)) g
  intro w hw
  have hw' : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : L => fun r => w (k⁻¹ * r))) := by
    let T₁ : C(L, ℂ) →ₗ[ℂ] (L → ℂ) := ContinuousMap.coeFnLinearMap ℂ
    have : Module.Finite ℂ (orbitSpan leftRegular w) := hw
    apply Submodule.finiteDimensional_of_le (S₂ := (orbitSpan leftRegular w).map T₁)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact ⟨leftRegular k w, action_mem_orbitSpan leftRegular k w, rfl⟩
  have hf (a : C_c(H, ℂ)) (h : IsAdelicTestFunction F G a) :
      IsLeftFiniteTestFunction F G L (leftCompactKernelAverage m w a) :=
    (kpTruncationCompactAverage F G d hs T i ν hG hi hν D K hK₀ hρ L m
      (fun k => k.property) w a h).2.1 hw'
  let A (a : C_c(H, ℂ)) (h : IsAdelicTestFunction F G a) : C_c(H, ℂ) :=
    ⟨⟨_,(hf a h).1⟩,(hf a h).2.1⟩
  refine LineWordAction.of_induced hG hi hν D J hK rho hs hc proj er hk hr
    (u := A u hu) (U := fun q => A (U q) (hU q)) (z := z)
    ha (hf u hu) (fun q => hf (U q) (hU q)) ?_ l j t g
  intro q k s y
  exact average_induced m (hK J) _ (hφ k) (U q) u (word q (z k s)) (hz q k s) w y

end Langlands.KazhdanPatterson.RankTwoMoments
