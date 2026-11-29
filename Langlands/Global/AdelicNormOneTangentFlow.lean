import Langlands.Automorphic.GroupSchemeNormOneSmooth
import Langlands.Global.InfiniteAdelicLinearRealization
import Langlands.Global.AdelicArchimedeanCharacterLog
import Langlands.Automorphic.GroupSchemeAdelicUniformGrowth
import Langlands.Geometry.Manifold.SmoothGroupListDerivative
import Langlands.Geometry.Manifold.SmoothGroupLieDifferential
import Mathlib.Topology.Instances.RealVectorSpace

/-! # Archimedean tangent flows in the actual norm-one subgroup -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical CategoryTheory.MonObj Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.LinearLieGroup

/-- In a closed linear realization, every real tangent vector is the initial tangent
of a smooth one-parameter subgroup. -/
theorem exists_smoothOneParameter
    {E H G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
    {I : ModelWithCorners ℝ E H} {rho : G →* Aˣ}
    (hρ : IsClosedLinearRealization I rho) (X : E) :
    ∃ c : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ c 0 = 1 ∧
      (∀ s t, c (s + t) = c s * c t) ∧ (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ) : E) = X := by
  let L := lieSubmodule rho.range hρ.isClosed_range
  let hL := hρ.isExpLieAlgebra
  let := hL.chartedSpace
  let IL := 𝓘(ℝ, L)
  let : IsManifold IL 1 rho.range := hL.isManifold 1
  let e := hρ.rangeEquiv
  have he : ContMDiff I IL ∞ e := hρ.contMDiff_rangeRestrict_and_symm.1
  have hei : ContMDiff IL I ∞ e.symm := hρ.contMDiff_rangeRestrict_and_symm.2
  let Y : L := mfderiv I IL e 1 X
  let line := ContinuousLinearMap.toSpanSingleton ℝ Y
  let b : ℝ → rho.range := hL.expG ∘ line
  let c : ℝ → G := e.symm ∘ b
  have hb : ContMDiff 𝓘(ℝ, ℝ) IL ∞ b := hL.contMDiff_expG.comp line.contDiff.contMDiff
  have hb0 : b 0 = 1 := by simp [b]
  refine ⟨c, hei.comp hb, by simp [c, hb0], fun s t => ?_, ?_⟩
  · change e.symm (hL.expG ((s + t) • Y)) = _
    rw [hL.expG_add_smul, map_mul]
    rfl
  have hexp : hL.expG = (extChartAt IL (1 : rho.range)).symm := by
    funext x
    change hL.expG x = 1 * hL.expG x
    exact (one_mul _).symm
  have hchart : extChartAt IL (1 : rho.range) 1 = 0 := hL.chart_self 1
  have hExp := mfderivWithin_range_extChartAt_symm (I := IL) (x := (1 : rho.range))
  change mfderivWithin IL IL (extChartAt IL (1 : rho.range)).symm
    (Set.range (id : L → L)) (extChartAt IL (1 : rho.range) 1) = _ at hExp
  rw [Set.range_id, mfderivWithin_univ, hchart, ← hexp] at hExp
  have hbDeriv : (mfderiv 𝓘(ℝ, ℝ) IL b 0 (1 : ℝ) : L) = Y := by
    have hline : MDifferentiableAt 𝓘(ℝ, ℝ) IL line 0 :=
      (line.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    rw [show b = hL.expG ∘ line from rfl,
      mfderiv_comp 0 (hL.contMDiff_expG.mdifferentiableAt (by simp)) hline,
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    change mfderiv IL IL hL.expG (line 0) (line 1) = Y
    rw [map_zero, ContinuousLinearMap.toSpanSingleton_apply_one, hExp]
    rfl
  rw [show c = e.symm ∘ b from rfl,
    mfderiv_comp 0 (hei.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))]
  have hinv := mfderiv_comp_of_eq (I := I) (I' := IL) (I'' := I)
    (hei.mdifferentiableAt (x := 1) (by simp))
    (he.mdifferentiableAt (x := 1) (by simp)) (map_one e)
  rw [show (e.symm : rho.range → G) ∘ (e : G → rho.range) = id
    from funext e.symm_apply_apply, mfderiv_id] at hinv
  calc
    _ = (mfderiv IL I e.symm (b 0) Y : E) :=
      congrArg (fun v : L => (mfderiv IL I e.symm (b 0) v : E)) hbDeriv
    _ = (mfderiv IL I e.symm 1 Y : E) :=
      congrArg (fun z : rho.range => (mfderiv IL I e.symm z Y : E)) hb0
    _ = (mfderiv IL I e.symm (e 1) Y : E) :=
      congrArg (fun z : rho.range => (mfderiv IL I e.symm z Y : E)) (map_one e).symm
    _ = X := (DFunLike.congr_fun hinv X).symm

end Langlands.LinearLieGroup

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions InfiniteAdelicGroupPoints
  Langlands.Geometry.Manifold

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

/-- On the actual infinite points, every rational character's logarithm is smooth. -/
theorem contMDiff_infiniteCharacterLog {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (χ : rationalCharacters G) :
    let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℝ) ∞
      (fun a : InfiniteAdelicGroupPoints F G => characterLog F G (ofInfinite F G a) χ) := by
  intro _ _
  rw [show (fun a => characterLog F G (ofInfinite F G a) χ) =
    archimedeanLogRegular F G (characterRegularFunction F G χ)
    from funext (characterLog_apply_ofInfinite F G χ)]
  intro a
  apply contMDiffAt_archimedeanLogRegular
  intro v
  rw [← characterUnits_val_eq_evaluation]
  exact Units.ne_zero (Units.map (Pi.evalMonoidHom _ v) (characterUnits F G χ.toMul _ a))

/-- The real differential of an actual rational character logarithm at the identity. -/
def infiniteCharacterLogDifferential {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (χ : rationalCharacters G) :
    let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    smoothModel F d →L[ℝ] ℝ :=
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  mfderiv 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℝ)
    (fun a : InfiniteAdelicGroupPoints F G => characterLog F G (ofInfinite F G a) χ) 1

/-- Each logarithmic character differential annihilates Lie brackets. -/
theorem infiniteCharacterLogDifferential_lie {d : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (χ : rationalCharacters G) :
    let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    let := smoothLieGroup F G hsmooth
    let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
      LieGroup.of_le (n := ∞) (by simp)
    ∀ X Y : GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G),
      infiniteCharacterLogDifferential F G hsmooth χ
        (⁅X, Y⁆ : GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)) = 0 := by
  intro _ _ _ _ X Y
  let M := InfiniteAdelicGroupPoints F G
  let I := 𝓘(ℝ, smoothModel F d)
  let IC := 𝓘(ℝ, ℂ)
  let ell (a : M) := characterLog F G (ofInfinite F G a) χ
  let f : M → ℂ := Complex.ofRealCLM ∘ ell
  have hell : ContMDiff I 𝓘(ℝ, ℝ) ∞ ell := contMDiff_infiniteCharacterLog F G hsmooth χ
  have hf : ContMDiff I IC ∞ f := Complex.ofRealCLM.contDiff.contMDiff.comp hell
  have hAdd (a b : M) : f (a * b) = f a + f b := by
    change Complex.ofReal (characterLog F G (ofInfinite F G (a * b)) χ) = _
    rw [map_mul, characterLog_mul, AddMonoidHom.add_apply, Complex.ofReal_add]
    rfl
  have hconst (Z : GroupLieAlgebra I M) :
      groupDirectionalValue I Z f = fun _ => mfderiv I IC f 1 Z := by
    funext a
    change mvfderiv I (fun b => f (a * b)) 1 Z = _
    rw [show (fun b => f (a * b)) = (fun _ => f a) + f from funext (hAdd a)]
    have hd := ((hasMFDerivAt_const (I := I) (I' := IC) (f a) (1 : M)).add
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [zero_add] at hd
    exact congrArg (fun D : TangentSpace I (1 : M) →L[ℝ] ℂ => D Z) hd
  have hcomm :=
    groupDirectionalValue_commutator_of_vectorFieldCommutator I hcalc X Y hf 1
  rw [hconst X, hconst Y, groupDirectionalValue_const, groupDirectionalValue_const,
    hconst ⁅X, Y⁆] at hcomm
  have hD (Z : GroupLieAlgebra I M) : mfderiv I IC f 1 Z =
      (infiniteCharacterLogDifferential F G hsmooth χ Z : ℂ) := by
    rw [show f = Complex.ofRealCLM ∘ ell from rfl,
      mfderiv_comp 1 ((Complex.ofRealCLM.contDiff (n := ∞)).contMDiff.mdifferentiableAt
        (by simp)) (hell.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  apply Complex.ofReal_eq_zero.mp
  simpa only [sub_self, Pi.zero_apply, hD] using hcomm

/-- The slope of each rational character logarithm on an actual smooth one-parameter
subgroup is its identity differential on the initial tangent. -/
theorem characterLog_of_smoothOneParameter {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom) :
    let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    ∀ (c : ℝ → InfiniteAdelicGroupPoints F G),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) ∞ c → c 0 = 1 →
      (∀ s t, c (s + t) = c s * c t) → ∀ (t : ℝ) (χ : rationalCharacters G),
      characterLog F G (ofInfinite F G (c t)) χ =
        t * infiniteCharacterLogDifferential F G hsmooth χ
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) c 0 (1 : ℝ)) := by
  intro _ _ c hc hc0 hcAdd t χ
  let I := 𝓘(ℝ, smoothModel F d)
  let X : smoothModel F d := mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ)
  let ell (a : InfiniteAdelicGroupPoints F G) := characterLog F G (ofInfinite F G a) χ
  let L : ℝ →+ ℝ :=
    { toFun := fun s => ell (c s)
      map_zero' := by unfold ell; rw [hc0, map_one, characterLog_one]; rfl
      map_add' := fun a b => by unfold ell; rw [hcAdd, map_mul, characterLog_mul]; rfl }
  change L t = t * infiniteCharacterLogDifferential F G hsmooth χ X
  have hLc : Continuous L :=
    (continuous_characterLog_eval F G χ).comp ((ofInfinite F G).continuous.comp hc.continuous)
  have hLt : L t = t * L 1 := by
    simpa only [smul_eq_mul, mul_one] using map_real_smul L hLc t (1 : ℝ)
  have hLderiv : HasDerivAt (fun s => L s) (L 1) 0 :=
    (L.toRealLinearMap hLc).hasFDerivAt.hasDerivAt
  have hLog := contMDiff_infiniteCharacterLog F G hsmooth χ
  have hd := ((hLog.mdifferentiableAt (x := c 0) (by simp)).hasMFDerivAt.comp
    0 (hc.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun s => L s) (mfderiv I 𝓘(ℝ, ℝ) ell (c 0) X) 0 at hd
  have hD : L 1 = infiniteCharacterLogDifferential F G hsmooth χ X :=
    (hLderiv.unique hd).trans (congrArg (fun a => (mfderiv I 𝓘(ℝ, ℝ) ell a X : ℝ)) hc0)
  rw [hLt, hD]

/-- A real archimedean tangent direction in the common kernel of the rational
character logarithms is generated by a smooth one-parameter subgroup contained
in the actual infinite norm-one subgroup. -/
def NormOneTangentFlowStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
    let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    ∀ X : smoothModel F d, (∀ χ, infiniteCharacterLogDifferential F G hsmooth χ X = 0) →
    ∃ c : ℝ → InfiniteAdelicGroupPoints F G,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) ∞ c ∧ c 0 = 1 ∧
      (∀ s t, c (s + t) = c s * c t) ∧
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) c 0 (1 : ℝ) : smoothModel F d) = X ∧
      ∀ t, c t ∈ infiniteNormOneSubgroup F G

theorem normOneTangentFlow : NormOneTangentFlowStatement.{u} := by
  classical
  intro F _ _ G _ N d rho hsmooth hρ _ _ X hX
  obtain ⟨c, hc, hc0, hcAdd, hcX⟩ := Langlands.LinearLieGroup.exists_smoothOneParameter
    (A := ArchimedeanMatrix F N)
    (isClosedLinearRealization_matrixRealization_of_smooth F G hsmooth rho hρ) X
  refine ⟨c, hc, hc0, hcAdd, hcX, fun t => ?_⟩
  change ofInfinite F G (c t) ∈ normOneSubgroup F G
  apply (characterLog_eq_zero_iff F G _).mp
  apply AddMonoidHom.ext
  intro χ
  change characterLog F G (ofInfinite F G (c t)) χ = 0
  have hd := (congrArg (fun v : smoothModel F d =>
    infiniteCharacterLogDifferential F G hsmooth χ v) hcX).trans (hX χ)
  rw [characterLog_of_smoothOneParameter F G hsmooth c hc hc0 hcAdd, hd, mul_zero]

end Langlands.Global.AdelicGroupPoints
