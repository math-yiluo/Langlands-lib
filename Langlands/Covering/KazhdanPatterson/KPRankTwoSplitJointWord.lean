import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitAbelWord
import Langlands.Covering.KazhdanPatterson.KPJointOrdinaryPresentation
import Langlands.Covering.KazhdanPatterson.KPTraceLinearFixed

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] {V : Finset (FinitePlace K)}
local notation "W" => {v // v ∉ V}
local notation "Letter" => W × Fin 3 × Bool
open HarmonicAnalysis
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
local notation "G" v:max => FiniteLocalGL K 2 v
local notation "μ" v:max => sphericalHaar (padicField v) 1

private local instance (v : FinitePlace K) : SecondCountableTopology (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology 2
private local instance (v : FinitePlace K) : T2Space (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearT2Space 2
private local instance (v : FinitePlace K) : LocallyCompactSpace (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearLocallyCompactSpace 2
private local instance (v : FinitePlace K) : (sphericalHaar (padicField v) 1).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) 1
open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
open scoped NNReal
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
open KTheory KPSphericalCuspidalFamily
open scoped Classical CompactlySupported
open private normalize from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open private linear_left from Langlands.Covering.KazhdanPatterson.KPTraceLinearFixed
attribute [local instance] trivialCoefficientAction
local notation "N" => AdelicGL.determinantNormOne K 2
local notation "A" => AdelicGL K 2
local notation "T" => C_c(↥N, ℂ)
local notation "D" v:max => splitPlaceShifts v
local notation "H" v:max => sphericalOpenSubgroup (padicField v) 1
local notation "e" => adelicHomeomorph K 2
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero 1))
local notation "J" v:max => fun g : G v => (e) (kpLinearPlaceMap K 1 v g)
local notation "ι" => fun w : W => w.val

private theorem disjoint_commute {v w : FinitePlace K} (h : v ≠ w) (x : G v) (y : G w) :
    Commute ((D v).j x) ((D w).j y) := by
  have h₁ := (FiniteAdelicGL.localInclusion_commute K 2 v w h x y).map (AdelicGL.ofFinite K 2)
  exact h₁.map (normalize (Nat.succ_ne_zero 1) : A →* (↥N))

private theorem insert_fixed (v : FinitePlace K) (i : Fin 3) (s : Bool) (u : T)
    (k : G v) (hk : k ∈ H v) (g : N) :
    (D v).insert i s u ((D v).j k * g) = (D v).insert i s u g := by
  unfold SplitAbelShifts.insert splitLetterIntegral
  conv_lhs => rw [← integral_mul_left_eq_self _ k]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only
  have he := Hecke.HeckeAlgebra.Corner.leftInvariant _ _ _ (jointLetterTest (padicField v) i s) ⟨k,hk⟩ y
  rw [show jointLetterTest (padicField v) i s (k*y) = _ from he,map_mul (D v).j,mul_inv_rev,
    mul_assoc ((D v).j y)⁻¹,inv_mul_cancel_left]

/-- Left invariance of the initial function propagates through every word. -/
theorem splitSphericalWord_of_insert (U : List Letter → T)
    (h0 : ∀ w : W, ∀ k ∈ H w.val, ∀ g, U [] ((D w.val).j k * g) = U [] g)
    (hi : ∀ (w : W) (i : Fin 3) (s : Bool) l g,
      U ((w,i,s)::l) g = (D w.val).insert i s (U l) g) : SplitSphericalWord ι U := by
  refine ⟨?_,hi⟩
  intro w l k hk g
  induction l generalizing g with
  | nil => exact h0 w k hk g
  | cons a l ih =>
    obtain ⟨w',i,s⟩ := a
    rw [hi,hi]
    by_cases h : w' = w
    · subst w'
      exact insert_fixed w.val i s (U l) k hk g
    · unfold SplitAbelShifts.insert
      refine congrArg (splitLetterIntegral _ i s) (funext fun y => ?_)
      have hc := disjoint_commute (show w'.val ≠ w.val from fun hw => h (Subtype.ext hw)) y k
      rw [← mul_assoc,hc.inv_left.eq,mul_assoc,ih]

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
    [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
local notation "U" l:max => kpJointFullLinearTest a (kpJointWordLinear l f)

omit [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] in
private theorem initial_fixed (w : W) (hf : f w.val = kpTraceLinearTailUnit (.inl w.val))
    (k : G w.val) (hk : k ∈ H w.val) (g : A) :
    kpJointFullLinearTest a f ((J w.val) k * g) = kpJointFullLinearTest a f g := by
  have he : kpJointLinearWeights f (.inl w.val) = (1 : ℂ) • kpTraceLinearTailUnit (.inl w.val) := by
    rw [one_smul]
    exact hf
  rw [kpJointFullLinearTest.tensor 1,Pi.mul_apply,Pi.mul_apply,linear_left 1 w.val he k hk g]
  refine congrArg (_ * ·) (congrArg a (funext fun z => ?_))
  dsimp only
  rw [map_mul,← kpTraceLinearCoordinate.single (r := 1) 1 w.val k,
    kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph,RestrictedProduct.mulSingle_eq_of_ne _ _ (by simp),one_mul]

private local instance : T2Space (AdelicGL K 2) := (kpTrace_adelic_topology K 2).1
private local instance : T2Space N := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : SecondCountableTopology (AdelicGL K 2) := (kpTrace_adelic_topology K 2).2.2.1
private local instance : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace N := (kpTrace_adelic_topology K 2).2.2.2
variable (h : kpJointFiniteData C f u) (hc : Continuous (kpJointFullLinearTest a f))
    (hs : HasCompactSupport (kpJointFullLinearTest a f))

/-- The ordinary joint test on determinant norm one after an arbitrary list of spherical letters. -/
def splitJointTest (l : List Letter) : T :=
  let ht := h.linear_word_test n V hc hs l
  let hn := kpTraceNormalizedSplit_test d α 1 ht.1 ht.2
  ⟨⟨_,hn.1⟩,hn.2⟩

theorem splitJointTest_eq (l : List Letter) :
    ⇑(splitJointTest α h hc hs l) = kpJointLinearTest (kpJointSplitSource α a) (kpJointWordLinear l f) :=
  kpJointFullLinearTest_normalized _ _ _

theorem splitJointTest_word (hf : ∀ w : W, f w.val = kpTraceLinearTailUnit (.inl w.val)) :
    SplitSphericalWord ι (splitJointTest (V := V) α h hc hs) := by
  apply splitSphericalWord_of_insert
  · intro w k hk g
    change kpTraceNormalizedSplit d α 1 (kpJointFullLinearTest a f) (splitPlaceHom w.val k * g) =
      kpTraceNormalizedSplit d α 1 (kpJointFullLinearTest a f) g
    rw [splitPlaceHom_apply,kpTraceNormalizedSplit_translate,
      show (fun y => kpJointFullLinearTest a f ((J w.val) k * y)) = kpJointFullLinearTest a f from
        funext (initial_fixed w (hf w) k hk)]
  · intro w i s l g
    let t : Letter := (w,i,s)
    let b := ⇑(kpTraceLinearLetter (r := 1) t)
    have hj : Continuous (J w.val) := kpTraceLinearCoordinate.continuous w.val
    have ht := h.linear_word_test n V hc hs l
    have he : U (t::l) = kpTraceInsert (μ w.val) (J w.val) b (U l) := by
      rw [h.linear_word,h.linear_word]
      rfl
    change kpTraceNormalizedSplit d α 1 (U (t::l)) g = _
    have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
    rw [he,kpTraceInsert.split (X := G w.val) (b := b) (j := J w.val) (μ w.val)
      d α 1 hj (kpTraceLinearLetter (r := 1) t).continuous
      (kpTraceLinearLetter (r := 1) t).hasCompactSupport ht.1 ht.2]
    have hj' : (fun z => ((d) ((J w.val) z)).2) = ⇑(splitPlaceHom w.val) :=
      funext fun z => (splitPlaceHom_apply w.val z).symm
    rw [hj']
    rfl

end Langlands.KazhdanPatterson.RankTwoMoments
