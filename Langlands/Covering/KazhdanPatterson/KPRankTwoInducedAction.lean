import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelSmoothing
import Langlands.Covering.KazhdanPatterson.KPRankTwoWordInsert
import Langlands.Covering.KazhdanPatterson.KPRankTwoEisensteinValue
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CompactlySupported CategoryTheory.MonObj InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Global.GeneralLinearGroupPoints Langlands.Correspondence Langlands.Unramified CompletionPadic
  Langlands.Global.RestrictionSplitCentre Langlands.Automorphic

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {F : Type} [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
local notation "A" => AdelicGL F 2
local notation "eGL" => adelicHomeomorph F 2
local notation "ef" => finiteHomeomorph F 2
variable (V : Finset (FinitePlace F))
local notation "W" => {v // v ∉ V}
local notation "Words" => List (W × ℕ × ℤ)
open Langlands.Conductor.UnramifiedPrincipalSeries

/-- Left invariance of the starting test by all outside spherical subgroups. -/
def LeftFixedOutside (u : H → ℂ) : Prop :=
  ∀ (w : W) (k : sphericalOpenSubgroup (padicField w.val) 1) (x : H),
    u (kpLinearPlaceMap F 1 w.val k.val * x) = u x

/-- A normalized local Borel transformation law at every outside place.
No unramifiedness condition is put on the inducing characters. -/
def HasOutsideType (z : W → Pair) (φ : H → ℂ) : Prop :=
  ∀ w : W, ∃ χ : Fin 2 → (padicField w.val).Carrierˣ →* ℂˣ,
    borelParameters (padicField w.val) χ = z w ∧
    ∀ (b : Borel (F := (padicField w.val).Carrier) 1) (x : H),
      φ (kpLinearPlaceMap F 1 w.val b.val * x) = (borelMultiplier (padicField w.val) χ b : ℂ) * φ x

/-- The convolved function has precisely the spherical transformation laws
needed to evaluate repeated Hecke convolutions. -/
theorem HasOutsideType.convolve {u φ : H → ℂ} {z : W → Pair}
    (h : HasOutsideType V z φ) (hu : LeftFixedOutside V u) (w : W) :
    IsOrdinarySectionAt w.val (z w) (fun x => rightConvolution F G u φ ((eGL).symm x)) := by
  obtain ⟨χ, rfl', hχ⟩ := h w
  have he (a : FiniteLocalGL F 2 w.val) : (eGL).symm (sectionPlace w.val a) = kpLinearPlaceMap F 1 w.val a :=
    (kpLinearPlaceMap_adelic (r := 1) w.val a).symm
  rw [← rfl']
  apply ordinarySection_of_multiplier
  · intro b x
    dsimp only
    rw [map_mul (eGL).symm, he, rightConvolution, rightConvolution, ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun g => ?_
    dsimp only
    rw [mul_assoc, hχ, mul_left_comm]
  · intro k x
    dsimp only
    rw [map_mul (eGL).symm, he, rightConvolution, rightConvolution]
    rw [← integral_mul_left_eq_self (fun g => u g * φ ((eGL).symm x * g)) (kpLinearPlaceMap F 1 w.val k.val)]
    simp only [hu w k, mul_assoc]

theorem RealizesSectionWord.induced {P : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine P.X.left] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup H}
    (hK : IsIwasawaCompact p K) (lam : ComplexCharacterParameter F P)
    {l : Words} {u v : C_c(H, ℂ)} (h : RealizesSectionWord V l u v) (hu : LeftFixedOutside V u)
    {z : W → Pair} {φ : H → ℂ} (hc : Continuous φ) (hz : HasOutsideType V z (hK.parameterTwist φ lam))
    (y : H) : hK.inducedConvolution lam v φ y = word l z * hK.inducedConvolution lam u φ y := by
  have he := h (hK.parameterTwist φ lam) (hK.continuous_parameterTwist hc lam) ((eGL) y)
  rw [sectionWord_eq V (hz.convolve V hu) l, Pi.smul_apply, smul_eq_mul,
    ContinuousMulEquiv.symm_apply_apply] at he
  apply mul_right_cancel₀ (hK.heightPower_ne_zero lam y)
  rw [mul_assoc]
  change hK.parameterTwist (hK.inducedConvolution lam v φ) lam y =
    word l z * hK.parameterTwist (hK.inducedConvolution lam u φ) lam y
  rw [hK.parameterTwist_inducedConvolution, hK.parameterTwist_inducedConvolution]
  exact he

open Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic

/-- The same family of adelic test functions realizes the word on the
canonical quotient and acts by the prescribed scalars on the convolved
Eisenstein series, given the local Borel laws of the twisted vectors. -/
theorem exists_lineWordTests {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
    [Mono i.hom.hom.left] {ν : cocharacterLattice T} (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
    (J : ArthurTruncation.StandardIndex hG hi ν) {K : Subgroup H}
    (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hc : AdelicDifferentialCommutator F G hs)
    (proj : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)
    (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (Standard.parabolicHom i ν J.roots))
    (hk : IsMaximalCompactSubgroup F G K) (hr : IsClosedSubgroup rho)
    {Ix : Type} {φ : Ix → H → ℂ} {E : Ix → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → H → ℂ}
    {u : C_c(H, ℂ)} {z : Ix → ℝ → W → Pair}
    (ha : ∀ (j : Ix) (f : C_c(H, ℂ)), IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) f →
      ∃ B : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → H → ℂ,
        Nonempty (StandardExpansion hG hi D J hK rho hs hc proj (φ j) f B) ∧
        ∀ t : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots), ∀ g,
          rightConvolution F G f (E j (imaginaryParameter F _ t)) g = B (imaginaryParameter F _ t) g)
    (hu : IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) u)
    (hu' : IsAdelicTestFunction F G u) (hf : LeftFixedOutside V u) (hφ : ∀ j, Continuous (φ j))
    (hz : ∀ j (t : ℝ), HasOutsideType V (z j t)
      ((hK J).parameterTwist (φ j) (imaginaryParameter F _ (er (fun _ => t)).val))) :
    ∃ U : Words → C_c(H, ℂ), (∀ l, IsAdelicTestFunction F G (U l)) ∧
      (∀ l, RealizesSectionWord V l u (U l)) ∧ LineWordAction hG hi J er E u U z := by
  choose U hU hU' hw using exists_sectionWordTest V _ hu hu'
  refine ⟨U, hU', hw, LineWordAction.of_induced hG hi hν D J hK rho hs hc proj er hk hr ha hu hU ?_⟩
  intro l j t y
  exact (hw l).induced V (hK J) _ hf (hφ j) (hz j t) y

end Langlands.KazhdanPatterson.RankTwoMoments
