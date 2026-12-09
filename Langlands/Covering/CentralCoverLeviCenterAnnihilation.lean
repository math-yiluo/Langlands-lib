import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Covering.CentralCoverConstantTermDifferentiation
import Langlands.Covering.CentralCoverSmoothRightTranslation

/-! # Levi central annihilators of radical-invariant covering functions -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter NumberField
open scoped Classical CategoryTheory.MonObj ContDiff Manifold TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Algebra.ParabolicCenterProjection Langlands.Geometry.Manifold

section Operators

variable {F : Type u} [Field F] [NumberField F]
  {G V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine V.X.left]
  {d c : ℕ} {hG : SmoothOfRelativeDimension d G.X.hom}
  {hV : SmoothOfRelativeDimension c V.X.hom}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {φ : E → ℂ}
  (hcG : AdelicDifferentialCommutator F G hG)

omit [IsTopologicalGroup E] in
private def coverEnvelopingAtOne (hφ : IsSmoothFunction π φ) :
    AdelicEnvelopingAlgebra F G hG →ₗ[ℂ] ℂ where
  toFun D := coverEnvelopingValue hcG hφ D 1
  map_add' D D' := by
    unfold coverEnvelopingValue
    rw [map_add, LinearMap.add_apply]
    rfl
  map_smul' t D := by
    unfold coverEnvelopingValue
    rw [map_smul, LinearMap.smul_apply]
    rfl

private theorem pointEnvelopingMap_generator (j : V ⟶ G)
    (X : AdelicComplexLieAlgebra F V hV) :
    let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    let := smoothChartedSpace F G hG
    let := smoothLieGroup F G hG
    let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    let := smoothChartedSpace F V hV
    let := smoothLieGroup F V hV
    let : LieGroup 𝓘(ℝ, smoothModel F c) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F V) := LieGroup.of_le (n := ∞) (by simp)
    pointEnvelopingMap F hV hG j (UniversalEnvelopingAlgebra.ι ℂ X) =
      UniversalEnvelopingAlgebra.ι ℂ (complexPointDifferential F hV hG j X) := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hG
  let := smoothLieGroup F G hG
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let := smoothChartedSpace F V hV
  let := smoothLieGroup F V hV
  let : LieGroup 𝓘(ℝ, smoothModel F c) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F V) := LieGroup.of_le (n := ∞) (by simp)
  unfold pointEnvelopingMap
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

omit [IsTopologicalGroup E] in
private theorem coverEnvelopingValue_radical_generator (j : V ⟶ G)
    (hπ : IsFiniteCentralCovering π) (hφ : IsSmoothFunction π φ)
    (s : InfiniteAdelicGroupPoints F V →* E) (hs : Continuous s)
    (hsπ : ∀ a, π (s a) =
      ofInfinite F G (V.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) a))
    (hLeft : ∀ a x, φ (s a * x) = φ x) (X : AdelicComplexLieAlgebra F V hV) :
    let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    let := smoothChartedSpace F G hG
    let := smoothLieGroup F G hG
    let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    coverEnvelopingValue hcG hφ
      (UniversalEnvelopingAlgebra.ι ℂ (complexPointDifferential F hV hG j X)) 1 = 0 := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hG
  let := smoothLieGroup F G hG
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let := smoothChartedSpace F V hV
  let := smoothLieGroup F V hV
  let : LieGroup 𝓘(ℝ, smoothModel F c) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F V) := LieGroup.of_le (n := ∞) (by simp)
  let hcV := adelicDifferentialCommutator_of_smooth F V hV
  obtain ⟨h, hh⟩ := hφ.2.1 (1 : E)
  let hconst : InfinitePlotSmoothFunctions F V :=
    ⟨fun _ => φ 1, by
      intro A _ _ N _ _ p hp
      exact contMDiff_const⟩
  have hGerm : (plotSmoothPullback j h).val =ᶠ[𝓝 1] hconst.val := by
    have ht : Tendsto s (𝓝 1) (𝓝 1) := hs.tendsto' 1 1 (map_one s)
    filter_upwards [ht hh] with a ha
    let b := V.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) a
    change (∀ x, π (s a) = ofInfinite F G x → φ (1 * s a) = h.val x) at ha
    change h.val b = φ 1
    calc
      h.val b = φ (s a * 1) := by simpa only [one_mul, mul_one] using (ha b (hsπ a)).symm
      _ = φ 1 := hLeft a 1
  have hPull := congrArg (fun f : InfinitePlotSmoothFunctions F V => f.val 1)
    (pointPullback_envelopingAction hV hG hcV hcG j (UniversalEnvelopingAlgebra.ι ℂ X) h)
  change (plotSmoothEnvelopingAction F G hG hcG
      (pointEnvelopingMap F hV hG j (UniversalEnvelopingAlgebra.ι ℂ X)) h).val
      (V.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) 1) =
    (plotSmoothEnvelopingAction F V hV hcV (UniversalEnvelopingAlgebra.ι ℂ X)
      (plotSmoothPullback j h)).val 1 at hPull
  rw [map_one, pointEnvelopingMap_generator] at hPull
  rw [coverEnvelopingValue_of_slice hcG hπ hφ _ hh, hPull,
    (plotSmoothEnvelopingAction_eventuallyEq hcV (UniversalEnvelopingAlgebra.ι ℂ X) hGerm).eq_of_nhds,
    plotSmoothEnvelopingAction_generator]
  clear hPull
  induction X using TensorProduct.inductionOn with
  | tmul t X =>
    rw [complexPlotSmoothLieAction_tmul, LinearMap.smul_apply]
    change t • groupDirectionalValue 𝓘(ℝ, smoothModel F c) X (fun _ => φ 1) 1 = 0
    simp [groupDirectionalValue, mvfderiv_const]
  | add X Y hX hY =>
    rw [map_add, LinearMap.add_apply]
    change (complexPlotSmoothLieAction F V hV hcV X hconst).val 1 +
      (complexPlotSmoothLieAction F V hV hcV Y hconst).val 1 = 0
    rw [hX, hY, add_zero]

private theorem coverEnvelopingValue_positiveRightIdeal (j : V ⟶ G)
    (hπ : IsFiniteCentralCovering π) (hφ : IsSmoothFunction π φ)
    (s : InfiniteAdelicGroupPoints F V →* E) (hs : Continuous s)
    (hsπ : ∀ a, π (s a) =
      ofInfinite F G (V.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) a))
    (hLeft : ∀ a x, φ (s a * x) = φ x) (H : AdelicComplexLieAlgebra F G hG) :
    let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    let := smoothChartedSpace F G hG
    let := smoothLieGroup F G hG
    let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    LinearMap.range (complexPointDifferential F hV hG j) =
      Submodule.span ℂ {Y : AdelicComplexLieAlgebra F G hG |
        ∃ k : ℕ, ⁅H, Y⁆ = ((k + 1 : ℕ) : ℂ) • Y} →
    ∀ D : AdelicEnvelopingAlgebra F G hG, D ∈ positiveRightIdeal H →
      coverEnvelopingValue hcG hφ D 1 = 0 := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hG
  let := smoothLieGroup F G hG
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  dsimp only
  intro hrad D hD
  change coverEnvelopingAtOne hcG hφ D = 0
  induction hD using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨k, Y, hY, w, rfl⟩ := hD
    have hYr : Y ∈ LinearMap.range (complexPointDifferential F hV hG j) := by
      rw [hrad]
      exact Submodule.subset_span ⟨k, hY⟩
    obtain ⟨X, rfl⟩ := hYr
    change coverEnvelopingValue hcG hφ
      (UniversalEnvelopingAlgebra.ι ℂ (complexPointDifferential F hV hG j X) * w) 1 = 0
    rw [coverEnvelopingValue_mul hcG hπ hφ]
    exact coverEnvelopingValue_radical_generator hcG j hπ
      (coverEnvelopingValue_smooth hcG hπ hφ w) s hs hsπ
      (fun a x => by
        simpa only [one_mul] using
          coverEnvelopingValue_left_covariant hcG hπ hφ w (s a) 1
            (fun y => by rw [one_mul, hLeft a]) x) X
  | zero => rw [map_zero]
  | add D D' _ _ hD hD' => rw [map_add, hD, hD', add_zero]
  | smul t D _ hD => rw [map_smul, hD, smul_zero]

private theorem coverEnvelopingValue_central_zero_of_zero (hπ : IsFiniteCentralCovering π)
    (hφ : IsSmoothFunction π φ) (w : AdelicEnvelopingAlgebra F G hG)
    (z : AdelicEnvelopingCenter F G hG) (hz : coverEnvelopingValue hcG hφ z.val = 0) :
    coverEnvelopingValue hcG (coverEnvelopingValue_smooth hcG hπ hφ w) z.val = 0 := by
  rw [← coverEnvelopingValue_mul hcG hπ hφ, ← Subalgebra.mem_center_iff.mp z.property w,
    coverEnvelopingValue_mul hcG hπ hφ]
  funext x
  have hSlice : IsArchimedeanSlice π (coverEnvelopingValue hcG hφ z.val) x
      (0 : InfinitePlotSmoothFunctions F G).val := by
    rw [hz]
    exact Filter.Eventually.of_forall fun _ _ _ => rfl
  rw [coverEnvelopingValue_of_slice hcG hπ (coverEnvelopingValue_smooth hcG hπ hφ z.val) w hSlice,
    map_zero]
  rfl

end Operators

/-- The finite Harish-Chandra projection gives equality of the ambient and Levi
central derivatives at the identity on radical-invariant covering functions. -/
def CoverLeviCenterComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G Q M V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine V.X.left]
    (q : Q ⟶ G) (iV : V ⟶ Q) (l : M ⟶ Q),
    IsConnectedReductive G → IsParabolicSubgroup q →
    LeviSubgroup.IsGeometricUnipotentRadical iV → IsRationalLeviSubgroup l →
    IsIso (subgroupMultiplication l iV) →
    ∀ (d m : ℕ) (hG : SmoothOfRelativeDimension d G.X.hom)
      (hM : SmoothOfRelativeDimension m M.X.hom)
      (hcG : AdelicDifferentialCommutator F G hG),
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G), IsFiniteCentralCovering π →
    let R := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
    ∀ (jV : R →* E), Continuous jV → (∀ a, π (jV a) = a.val) →
    ∃ p : AdelicEnvelopingCenter F G hG →ₐ[ℂ] AdelicEnvelopingCenter F M hM,
      p.Finite ∧
      ∀ (φ : E → ℂ) (hφ : IsSmoothFunction π φ),
        (∀ (a : R) (x : E), φ (jV a * x) = φ x) →
        ∀ w : AdelicEnvelopingCenter F G hG,
          coverEnvelopingValue hcG hφ (pointEnvelopingMap F hM hG (l ≫ q) (p w).val) 1 =
            coverEnvelopingValue hcG hφ w.val 1

theorem coverLeviCenterComparison : CoverLeviCenterComparisonStatement.{u, v} := by
  intro F _ _ G Q M V _ _ _ q iV l hGr hq hiV hl hiso d m hG hM hcG E _ _ _ π hπ
    R jV hjV hjVπ
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hG
  let := smoothLieGroup F G hG
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let := smoothChartedSpace F M hM
  let := smoothLieGroup F M hM
  let : LieGroup 𝓘(ℝ, smoothModel F m) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F M) := LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨c, hV⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension V.X.left _
    V.X.hom hiV.1.smooth hiV.1.connectedSpace
  obtain ⟨hred, H, hspan, hinj, hlevi, hrad⟩ :=
    parabolicLeviTangentGrading F G Q M V q iV l hGr hq hiV hl hiso hG hM hV
  let j := complexPointLieDifferential hM hG (l ≫ q)
  have hj : Function.Injective j := hinj
  have hRange : ∀ X, X ∈ Set.range j ↔ ⁅H, X⁆ = 0 := fun X => hlevi X
  obtain ⟨p, hp⟩ := exists_centerProjection j H hspan hj hRange
  have hpFinite := parabolicCenterProjectionFinite _ _ j H hred hspan hj hRange p hp
  let A := pointEnvelopingMap F hM hG (l ≫ q)
  let vMap := (map F V G (iV ≫ q)).toMonoidHom.comp (ofInfinite F V).toMonoidHom
  let r : InfiniteAdelicGroupPoints F V →* R :=
    vMap.codRestrict R (fun a => ⟨ofInfinite F V a, rfl⟩)
  let s := jV.comp r
  have hs : Continuous s := hjV.comp
    (((map F V G (iV ≫ q)).continuous.comp (ofInfinite F V).continuous).subtype_mk _)
  have hsπ (a : InfiniteAdelicGroupPoints F V) :
      π (s a) = ofInfinite F G
          (V.affinePointsTarget (iV ≫ q) (CommAlgCat.of F (InfiniteAdeleRing F)) a) := by
    change π (jV (r a)) = _
    rw [hjVπ]
    exact map_ofInfinite (iV ≫ q) a
  refine ⟨p, hpFinite, fun φ hφ hLeft w => ?_⟩
  have hDiff : w.val - A (p w).val ∈ positiveRightIdeal H := hp w
  have hZero :=
    coverEnvelopingValue_positiveRightIdeal hcG (iV ≫ q) hπ hφ s hs hsπ
      (fun a x => hLeft (r a) x) H hrad _ hDiff
  change coverEnvelopingAtOne hcG hφ (w.val - A (p w).val) = 0 at hZero
  rw [map_sub, sub_eq_zero] at hZero
  exact hZero.symm

/-- Harish-Chandra projection sends a cofinite ambient central annihilator to
a cofinite Levi central annihilator for evaluation at the identity of
radical-invariant smooth covering functions. -/
def CoverLeviCenterAnnihilationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G Q M V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine V.X.left]
    (q : Q ⟶ G) (iV : V ⟶ Q) (l : M ⟶ Q),
    IsConnectedReductive G → IsParabolicSubgroup q →
    LeviSubgroup.IsGeometricUnipotentRadical iV → IsRationalLeviSubgroup l →
    IsIso (subgroupMultiplication l iV) →
    ∀ (d m : ℕ) (hG : SmoothOfRelativeDimension d G.X.hom)
      (hM : SmoothOfRelativeDimension m M.X.hom)
      (hcG : AdelicDifferentialCommutator F G hG),
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G), IsFiniteCentralCovering π →
    let R := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
    ∀ (jV : R →* E), Continuous jV → (∀ a, π (jV a) = a.val) →
    ∀ (J : Ideal (AdelicEnvelopingCenter F G hG)),
      Module.Finite ℂ (AdelicEnvelopingCenter F G hG ⧸ J.restrictScalars ℂ) →
    ∃ I : Ideal (AdelicEnvelopingCenter F M hM),
      Module.Finite ℂ (AdelicEnvelopingCenter F M hM ⧸ I.restrictScalars ℂ) ∧
      ∀ z ∈ I, ∀ (φ : E → ℂ) (hφ : IsSmoothFunction π φ),
        (∀ (a : R) (x : E), φ (jV a * x) = φ x) →
        (∀ w ∈ J, coverEnvelopingValue hcG hφ w.val = 0) →
        coverEnvelopingValue hcG hφ (pointEnvelopingMap F hM hG (l ≫ q) z.val) 1 = 0

theorem coverLeviCenterAnnihilation : CoverLeviCenterAnnihilationStatement.{u, v} := by
  intro F _ _ G Q M V _ _ _ q iV l hGr hq hiV hl hiso d m hG hM hcG E _ _ _ π hπ
    R jV hjV hjVπ J hJ
  obtain ⟨p, hpFinite, hcompare⟩ := coverLeviCenterComparison F G Q M V q iV l hGr hq hiV hl
    hiso d m hG hM hcG E π hπ jV hjV hjVπ
  let I := J.map p.toRingHom
  let : Module.Finite ℂ (AdelicEnvelopingCenter F G hG ⧸ J) :=
    (Module.Finite.equiv_iff (Submodule.Quotient.restrictScalarsEquiv ℂ J)).mp hJ
  let A := pointEnvelopingMap F hM hG (l ≫ q)
  refine ⟨I, ?_, fun z hz => ?_⟩
  · have hI : Module.Finite ℂ (AdelicEnvelopingCenter F M hM ⧸ I) :=
      Langlands.Algebra.quotientFinite_map p hpFinite J
    exact (Module.Finite.equiv_iff (Submodule.Quotient.restrictScalarsEquiv ℂ I)).mpr hI
  change z ∈ J.map p.toRingHom at hz
  rw [Ideal.map] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, hw, rfl⟩ := hz
    intro φ hφ hLeft hAnn
    exact (hcompare φ hφ hLeft w).trans (congrFun (hAnn w hw) 1)
  | zero =>
    intro φ hφ _ _
    change coverEnvelopingAtOne hcG hφ (A 0) = 0
    rw [map_zero, map_zero]
  | add z z' _ _ hz hz' =>
    intro φ hφ hLeft hAnn
    change coverEnvelopingAtOne hcG hφ (A (z.val + z'.val)) = 0
    have hZ : coverEnvelopingAtOne hcG hφ (A z.val) = 0 := hz φ hφ hLeft hAnn
    have hZ' : coverEnvelopingAtOne hcG hφ (A z'.val) = 0 := hz' φ hφ hLeft hAnn
    rw [map_add, map_add, hZ, hZ', add_zero]
  | smul t z _ hz =>
    intro φ hφ hLeft hAnn
    let D := A t.val
    let hD := coverEnvelopingValue_smooth hcG hπ hφ D
    change coverEnvelopingValue hcG hφ (A (t.val * z.val)) 1 = 0
    rw [show t.val * z.val = z.val * t.val from congrArg Subtype.val (mul_comm t z),
      map_mul, coverEnvelopingValue_mul hcG hπ hφ]
    exact hz _ hD
      (fun a x => by
        simpa only [one_mul] using
          coverEnvelopingValue_left_covariant hcG hπ hφ D (jV a) 1
            (fun y => by rw [one_mul, hLeft a]) x)
      (fun w hw => coverEnvelopingValue_central_zero_of_zero hcG hπ hφ D w (hAnn w hw))

/-- The same cofinite Levi ideal annihilates the constant term at the identity
after every right translation, using the Levi operators mapped into the ambient
enveloping algebra. -/
theorem coverConstantTerm_leviCenterAnnihilation
    {F : Type u} [Field F] [NumberField F]
    {G Q M V : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left] [IsAffine V.X.left]
    (q : Q ⟶ G) (iV : V ⟶ Q) (l : M ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (hGr : IsConnectedReductive G) (hq : IsParabolicSubgroup q)
    (hiV : LeviSubgroup.IsGeometricUnipotentRadical iV) (hl : IsRationalLeviSubgroup l)
    (hiso : IsIso (subgroupMultiplication l iV))
    (hQ : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (iV ≫ q))))
    {d m : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom) (hM : SmoothOfRelativeDimension m M.X.hom)
    (hcG : AdelicDifferentialCommutator F G hG)
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π) :
    let R := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
    let Γ := AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range (iV ≫ q))
    ∀ (jV : R →* E), Continuous jV → (∀ a, π (jV a) = a.val) →
    ∀ {φ : E → ℂ}, IsSmoothFunction π φ → IsCenterFinite hG hcG π φ →
    (∀ a : Γ, ∀ e : E, φ (jV a.val * e) = φ e) →
    ∃ (hct : IsSmoothFunction π (coverSubgroupConstantTerm (iV ≫ q) jV φ))
      (I : Ideal (AdelicEnvelopingCenter F M hM)),
      Module.Finite ℂ (AdelicEnvelopingCenter F M hM ⧸ I.restrictScalars ℂ) ∧
      ∀ z ∈ I, ∀ b : E,
        coverEnvelopingValue hcG (hct.rightTranslate hπ b) (pointEnvelopingMap F hM hG (l ≫ q) z.val) 1 =
          0 := by
  intro R Γ jV hjV hjVπ φ hφ hZ hφR
  obtain ⟨hct, _, hctZ⟩ :=
    coverConstantTermDifferentiation F G V (iV ≫ q) hQ E π d hG hcG hπ jV hjV φ hφ hφR
  obtain ⟨J, hJ, hAnn⟩ := hctZ hZ
  obtain ⟨I, hI, hIAnn⟩ := coverLeviCenterAnnihilation F G Q M V q iV l hGr hq hiV hl hiso
    d m hG hM hcG E π hπ jV hjV hjVπ J hJ
  have hInv := (coverConstantTermContinuity F G V (iV ≫ q) hQ E jV hjV φ hφ.1 hφR).2
  refine ⟨hct, I, hI, fun z hz b => hIAnn z hz _ (hct.rightTranslate hπ b) ?_ ?_⟩
  · intro a e
    change coverSubgroupConstantTerm (iV ≫ q) jV φ ((jV a * e) * b) =
      coverSubgroupConstantTerm (iV ≫ q) jV φ (e * b)
    rw [mul_assoc, hInv]
  · intro w hw
    funext e
    obtain ⟨h, hh⟩ := hct.2.1 (e * b)
    rw [coverEnvelopingValue_rightTranslate_center hcG hGr hπ hct,
      coverEnvelopingValue_of_slice hcG hπ hct w.val hh]
    exact hAnn w hw (e * b) h hh

end Langlands.Covering.CentralCover
