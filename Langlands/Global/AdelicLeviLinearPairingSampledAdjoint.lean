import Langlands.Global.AdelicLeviCentreLeftAutomorphy
import Langlands.Global.AdelicLeviLinearPairingCentralTranslation
import Langlands.Global.AdelicNormOneTruncationSampledAdjoint
import Langlands.Global.AdelicIwasawaLeviSliceAutomorphy
import Langlands.Automorphic.GroupSchemeAutomorphicFunctionUniformGrowthProof
import Langlands.Automorphic.GroupSchemeAutomorphicUniformGrowthProof

/-! # Sampled adjunction on a fixed compact Levi slice -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints InfiniteAdelicGroupPoints
  ArthurParabolicSpaces ArthurRelative

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (P : Finset (characterLattice T))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "J" => (Fam).finsetIndex P
local notation "M" => (Fam).M J
local notation "emb" => (Fam).l J ≫ (Fam).p J
local notation "lev" => map F M G emb
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "aut" => (Fam).IsAutomorphicOn hsmooth Kinf rho J
local notation "hsM" => (Fam).leviSmooth J
local notation "calcG" => adelicDifferentialCommutator_of_smooth F G hsmooth
local notation "calcM" => adelicDifferentialCommutator_of_smooth F M hsM
local notation "UM" => AdelicEnvelopingAlgebra F M hsM
local notation "ZM" => AdelicEnvelopingCenter F M hsM
local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "Mₐ" => AdelicGroupPoints F M
local notation "Forms" => FinitePlotSmoothRationalFunctions F M
local notation "ev" => finitePlotSmoothEvaluation F M
local notation "act" => adelicEnvelopingAction F M hsM calcM
local notation "j∞" => (lev).toMonoidHom.comp (ofInfinite F M).toMonoidHom
local notation "Adj" => adelicEnvelopingAdjoint hsM
local notation "right[" s "]" => finitePlotSmoothRightAction F M (ofInfinite F M s)
local notation "uPair" => relativeLeviRightTranslatedLinearPairing hG hi hν D hK hρ P
local notation "trPair" => relativeLeviFullRightTranslatedLinearPairing hG hi hν D hK hρ P

local instance : IsAffineHom (M).X.hom := ((Fam).isCompatible J).levi.isConnectedReductive.isAffineHom
local instance : IsAffine (M).X.left := ((Fam).isCompatible J).levi.isConnectedReductive.affineScheme
local instance : LocallyOfFiniteType (M).X.hom := (Fam).finiteTypeM J

/-- The ambient differential whose restriction to a fixed translated Levi
is the intrinsic right derivative. -/
def translatedLeviEnvelopingOperator (g : Points) (a : UM) : AdelicEnvelopingAlgebra F G hsmooth :=
  adelicEnvelopingConjugation F G hsmooth (infinite F G g)⁻¹
    (pointEnvelopingMap F hsM hsmooth emb a)

/-- The ambient function inducing a prescribed differentiated Levi slice. -/
def translatedLeviEnvelopingExtension {φ : Points → ℂ} (hφ : IsAdelicSmoothFunction F G φ)
    (g : Points) (a : UM) : Points → ℂ :=
  adelicSliceOperatorValue hφ (plotSmoothEnvelopingAction F G hsmooth calcG
    (translatedLeviEnvelopingOperator hG hi hν hsmooth P g a))

local notation "extn" => translatedLeviEnvelopingExtension hG hi hν hsmooth P

private theorem evaluate_enveloping_ofRationalSmoothFunction {f : Mₐ → ℂ}
    (hf : IsAdelicSmoothFunction F M f) (hinv : IsLeftInvariantUnder F M (rationalSubgroup F M) f)
    (a : UM) : ev (act a (ofRationalSmoothFunction F M f hinv hf)) =
      adelicSliceOperatorValue hf (plotSmoothEnvelopingAction F M hsM calcM a) := by
  let v := ofRationalSmoothFunction F M f hinv hf
  funext m
  let u := infinite F M m
  let b := finite F M m
  have hq : m = pair F M u b := (pair_projections F M m).symm
  have hsl : finitePlotSmoothSlice F M b v = adelicSmoothSlice hf b := by
    apply Subtype.ext
    funext y
    exact finitePlotSmoothSlice_apply F M b v y
  change ev (act a v) m = _
  rw [hq, adelicSliceOperatorValue_pair, ← hsl, ← finitePlotSmoothSlice_envelopingAction,
    finitePlotSmoothSlice_apply] <;> rfl

set_option maxHeartbeats 6900000 in
/-- If the simultaneous translations of all differentiated slices have
zero weighted difference, the two centre derivatives give the same
weighted sum of one-factor pairings at each compact point. -/
theorem exists_relativeLeviLinearPairing_sampledAdjoint (hP : P ⊆ simpleFinset ν hG hi)
    (hmax : IsMaximalCompactSubgroup F G K) (hClosed : IsClosedSubgroup rho) (hN : 0 < N) :
    ∃ c : ℝ, ∀ {I : Type} [Fintype I] (w : I → ℂ) (Tp : I → V T),
      (∀ j α, α ∈ Δ → c < eval T α (Tp j)) →
      ∀ {φ ψ φ' ψ' : Points → ℂ} (hφ : aut φ) (hψ : aut ψ), aut φ' → aut ψ' →
      ∀ z : ZM, HasLeviCentreLeftAction hsM calcM j∞ z φ φ' →
        HasLeviCentreLeftAction hsM calcM j∞ (adelicCenterAdjoint hsM z) ψ ψ' →
      (∀ (g : K) (a b : UM) (s : Mₐ),
        let u := extn hφ.2.1 g.val a
        let v := extn hψ.2.1 g.val b
        (∑ j, w j * trPair (Tp j) u v g s) = ∑ j, w j * trPair (Tp j) u v g 1) →
      ∀ g : K, (∑ j, w j * uPair (Tp j) φ' ψ g 1) = ∑ j, w j * uPair (Tp j) φ ψ' g 1 := by
  let hL := ((Fam).isCompatible J).levi.isConnectedReductive
  let hiL := ((Fam).intrinsicStandardRootData J).1
  let hνL := ((Fam).intrinsicStandardRootData J).2.1
  let tL := (Fam).torus J
  let : Mono tL.hom.hom.left := hiL.isSplitSubtorus.mono
  obtain ⟨DL, -⟩ := relativeRootReflectionExistence F M hL T tL hiL
  let hρL := bijective_restrictToTorus_minimal F M T tL ν hL hiL hνL
  let hKL := (Fam).projectedLevi_isIwasawaCompact J hK
  let rhoM := rho.restrict emb
  have hClosedM : IsClosedSubgroup rhoM :=
    (((Fam).isCompatible J).levi.isClosedSubgroup.comp
      ((Fam).isCompatible J).parabolic.isClosedSubgroup).comp hClosed
  obtain ⟨e, ⟨atlas⟩⟩ := exists_normOneLieAtlas F M hL
  obtain ⟨c, hc⟩ := exists_normOneSingleTruncation_sampledAdjoint hsM calcM rhoM atlas
    hL hiL hνL DL hKL hρL hN hClosedM
  refine ⟨c, ?_⟩
  intro I _ w Tp hTp φ ψ φ' ψ' hφ hψ hφ' hψ' z hz hz' hTranslate g
  have hTpM (j : I) (α : Roots) (ha : α ∈ simpleRelativeRoots tL ν) : c < eval T α (Tp j) := by
    have hroots := ((Fam).intrinsicStandardRootData J).2.2.1
    have h' : α ∈ simpleRelativeRoots ((Fam).torus J) (Fam).ν := ha
    rw [hroots] at h'
    exact hTp j α ((J).property h')
  have hExtAuto {θ : Points → ℂ} (hθ : aut θ) (a : UM) : aut (extn hθ.2.1 g.val a) := by
    have hGrowth := automorphicFunctionUniformGrowth F G _ Kinf rho hsmooth calcG hG hClosed
      hmax.isMaximalCompact_comap_ofInfinite hN θ hθ
    exact IsAutomorphicFunctionOn.envelopingSliceOperator hsmooth calcG hθ hGrowth
      (translatedLeviEnvelopingOperator hG hi hν hsmooth P g.val a)
  let restrict (θ : Points → ℂ) (m : Mₐ) := θ (lev m * g.val)
  have hSliceGrowth {θ : Points → ℂ} (hθ : aut θ) :
      ∃ (f : Forms) (hf : IsAdelicSmoothFunction F M (restrict θ)),
        ev f = restrict θ ∧ HasAdelicUniformPolynomialGrowth F M rhoM hsM calcM f ∧
        ∀ a : UM, ev (act a f) = restrict (extn hθ.2.1 g.val a) := by
    obtain ⟨H, hH, hAll⟩ := (Fam).exists_leviCompact_isAutomorphicOn_slices J hmax hθ
    let h := hAll g
    let f := ofRationalSmoothFunction F M (restrict θ) h.1 h.2.1
    have hEval : ev f = restrict θ := rfl
    have hForm : IsAdelicAutomorphicForm F M H rhoM hsM calcM f :=
      (isAutomorphicFunctionOn_evaluate_iff F M hsM calcM rhoM H f).mp h
    have hGrowth := (hasAdelicUniformModerateGrowth_iff F M rhoM hsM calcM hN f).mp
      (adelicAutomorphicUniformGrowth F M H rhoM hsM hL hClosedM hH hN f hForm)
    refine ⟨f, h.2.1, hEval, hGrowth, fun a => ?_⟩
    rw [evaluate_enveloping_ofRationalSmoothFunction hG hi hν P h.2.1 h.1 a]
    funext m
    exact adelicSliceOperatorValue_translatedLeviRestriction hsmooth hsM calcG calcM emb
      θ hθ.2.1 g.val h.2.1 a m
  obtain ⟨f, _, hf, hfg, hActf⟩ := hSliceGrowth hφ
  obtain ⟨q, _, hq, hqg, hActq⟩ := hSliceGrowth hψ
  let KPair (T₂ : V T) (u v : Mₐ → ℂ) :=
    ∫ p, normOneSingleTruncationKernel hL hiL DL hKL hρL T₂ u v p ∂(normOneRationalQuotientHaarMeasure F M)
  have hTrPair {u v : Points → ℂ} (hu : aut u) (T₂ : V T) (s : Mₐ) :
      trPair T₂ u v g s = KPair T₂ (fun m => restrict u (m * s⁻¹)) (fun m => restrict v (m * s⁻¹)) :=
    relativeLeviFullRightTranslatedLinearPairing_eq_intrinsic hG hi hν D hK hρ hP T₂
      hu.2.1.1 hu.1 g s DL hρL
  have hBasePair {u v : Points → ℂ} (hu : aut u) (T₂ : V T) :
      uPair T₂ u v g 1 = KPair T₂ (restrict u) (restrict v) := by
    have he : uPair T₂ u v g 1 = trPair T₂ u v g (1 : Mₐ) := rfl
    simpa only [inv_one, mul_one] using he.trans (hTrPair (v := v) hu T₂ 1)
  have hRight (s : M∞) (v : Forms) : ev (right[s] v) = fun m => ev v (m * ofInfinite F M s) := rfl
  have hsam (a b : UM) (s : M∞) :
      (∑ j, w j * KPair (Tp j) (ev (right[s] (act a f))) (ev (right[s] (act b q)))) =
        ∑ j, w j * KPair (Tp j) (ev (act a f)) (ev (act b q)) := by
    have h := hTranslate g a b (ofInfinite F M s)⁻¹
    dsimp only at h
    simp only [hTrPair (v := extn hψ.2.1 g.val b) (hExtAuto hφ a), inv_inv, inv_one, mul_one] at h
    simpa only [hRight, hActf, hActq] using h
  have hs := hc w Tp hTpM f q hfg hqg hsam z.val
  have hzφ : restrict φ' = ev (act z.val f) := by
    rw [hActf]
    funext m
    exact HasLeviCentreLeftAction.rightEnveloping_on_slice hsmooth hsM calcG calcM emb
      hz hL hφ.2.1 g.val m
  have hzψ : restrict ψ' = ev (act (Adj z.val) q) := by
    rw [hActq]
    funext m
    exact HasLeviCentreLeftAction.rightEnveloping_on_slice hsmooth hsM calcG calcM emb
      hz' hL hψ.2.1 g.val m
  simpa only [hBasePair hφ', hBasePair hφ, hzφ, hzψ, ← hf, ← hq, KPair] using hs

end Langlands.Global.ArthurTruncation
