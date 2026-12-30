import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelFinitePole
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineFourier
import Langlands.Covering.KazhdanPatterson.KPJointSpectralAsymptotic
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj NNReal CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.RestrictionSplitCentre
  Langlands.GeneralLinear.BlockShape Langlands.Correspondence Langlands.Unramified
  Langlands.Conductor.UnramifiedPrincipalSeries CompletionPadic

open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.Aubert.General.RepresentedParabolic

variable {F : Type} [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped Classical Real _root_.Topology
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace

section Discriminant
variable {W I : Type}
local notation "Words" => List (W × ℕ × ℤ)

/-- Inserting the same letter before every word multiplies the densities by
a bounded continuous function on the unitary lines. -/
theorem LineTrace.cons {T : Words → ℂ} (h : LineTrace T) (a : W × ℕ × ℤ) :
    LineTrace (fun l => T (a :: l)) := by
  obtain ⟨L,v,d,hv,hd,hs,he⟩ := h
  obtain ⟨hi,hs'⟩ := unitaryLine_word_integrable (d := d) hv hd hs [a]
  refine ⟨L,v,fun i t => word [a] (v i t) * d i t,hv,hi,hs',fun l => ?_⟩
  apply (he (a :: l)).congr_fun
  intro i
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

/-- One outside discriminant removes a family of repeated-root terms
from a truncated trace while preserving its line asymptotic. -/
theorem LineAsymptotic.discriminant {T : ℝ → Words → ℂ} {z : I → W → Pair} {c : I → ℂ}
    (h : LineAsymptotic atTop id (fun R l => T R l - ∑' j, word l (z j) * c j))
    (he : ∀ j, c j ≠ 0 → ∀ w, z j w 0 = z j w 1) (w : W) :
    LineAsymptotic atTop id (fun R l => T R ((w,2,0) :: l) - 4 * T R ((w,0,1) :: l)) := by
  obtain ⟨t,ht,hh⟩ := h
  refine ⟨_,(ht.cons (w,2,0)).sub ((ht.cons (w,0,1)).scale 4),fun l => ?_⟩
  obtain ⟨a,ha⟩ := hh ((w,2,0) :: l)
  obtain ⟨b,hb⟩ := hh ((w,0,1) :: l)
  have hcancel : (∑' j, word ((w,2,0) :: l) (z j) * c j) =
      4 * ∑' j, word ((w,0,1) :: l) (z j) * c j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    by_cases hj : c j = 0
    · simp [hj]
    simp only [word, List.map_cons, List.prod_cons, trace, det, he j hj w,
      zpow_zero, zpow_one, pow_zero]
    ring
  refine ⟨a - 4 * b,(ha.sub (hb.const_mul 4)).congr' (Eventually.of_forall fun R => ?_)⟩
  simp only [hcancel]
  ring

end Discriminant

section Roots
open Langlands.Global.GeneralLinearGroupPoints
local notation "B" => singletons 2
local notation "J" => GeneralLinearStandardFamily.blockIndex F 2 B
local notation "P" => StandardParabolicFamily.P (family F 2) J
local notation "M" => StandardParabolicFamily.M (family F 2) J
local notation "p" => StandardParabolicFamily.p (family F 2) J
local notation "l" => StandardParabolicFamily.l (family F 2) J
variable (V : Finset (FinitePlace F))
local notation "W" => {v // v ∉ V}
section Family
local notation "P[" T "]" => StandardParabolicFamily.P (𝓕) T
local notation "p[" T "]" => StandardParabolicFamily.p (𝓕) T
local notation "l[" T "]" => StandardParabolicFamily.l (𝓕) T
local notation "u[" T "]" => StandardParabolicFamily.iU (𝓕) T

/-- At zero spectral parameter the two entries of a determinant type agree. -/
theorem BorelDeterminantType.equal_roots (S : Langlands.Global.StandardIndex F G (𝓕).i (𝓕).ν)
    (hS : Subtype.val S = ∅) {K : Subgroup H} (hK : IsIwasawaCompact p[S] K)
    {φ : H → ℂ} (h : BorelDeterminantType S φ) (hne : φ ≠ 0)
    (hv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p[S] u[S] l[S]) φ)
    {z : W → Pair} (hz : HasOutsideType V z (hK.parameterTwist φ 0)) (w : W) :
    z w 0 = z w 1 := by
  have hs : S = GeneralLinearStandardFamily.blockIndex F 2 (singletons 2) :=
    Subtype.ext (hS.trans (singletonBlockIndex_empty F).symm)
  subst S
  obtain ⟨χ,ξ,hχ,_,he⟩ := h
  have ht : hK.parameterTwist φ 0 = φ := by
    funext g
    change φ g * Complex.exp (complexParameterPairing F P 0 (hK.height g)) = φ g
    simp
  rw [HasOutsideType.unique V hz (hχ.hasOutsideType V hK hv 0) (ht.trans_ne hne)]
  let a := finiteIdeleInclusion F w.val (padicField w.val).canonicalTopologicalData.uniformizerUnit
  let m (i : Fin 2) := diagonalLevi F (Pi.mulSingle i a)
  have hdet (i : Fin 2) : AdelicGL.determinant F 2
      (adelicHomeomorph F 2 (map F P G p (map F M P l (m i)))) = a := by
    apply Units.ext
    change (adelicHomeomorph F 2 (map F P G p (map F M P l (diagonalLevi F (Pi.mulSingle i a))))).val.det =
      (a : Adeles F)
    rw [diagonalLevi_matrix, Matrix.det_diagonal, Fin.prod_univ_two]
    fin_cases i <;> simp
  have hm (i : Fin 2) : χ (m i) = ξ a := (he _).trans (congrArg ξ (hdet i))
  apply Units.ext
  change (χ (m 0) : ℂ) * parameterPower F P 0 (map F M P l (m 0)) =
    (χ (m 1) : ℂ) * parameterPower F P 0 (map F M P l (m 1))
  rw [InducedInnerProductIntegrable.parameterPower_zero,
    InducedInnerProductIntegrable.parameterPower_zero, hm, hm]

end Family
end Roots

local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "AI" => ArthurTruncation.StandardIndex hG hi (StandardParabolicFamily.ν 𝓕)
local notation "J" => borelTruncationIndex F
local notation "P[" S "]" => Standard.parabolicScheme (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "M[" S "]" => Standard.leviScheme (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "p[" S "]" => Standard.parabolicHom (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "l[" S "]" => Standard.leviToParabolic (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "u[" S "]" => Standard.unipotentToParabolic (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "Λ" => ComplexCharacterParameter F P[J]
local notation "std" => MatrixRepresentation.standard (Fin 2) (CommRingCat.of F)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "ι₀" => StandardParabolicFamily.i 𝓕
local notation "ν₀" => StandardParabolicFamily.ν 𝓕
local notation "X₁" => (Fin 1 → ℝ)
open Langlands.Automorphic

/-- Ordinary continuous word asymptotics with equal roots for every nonzero atom. -/
private theorem borelFinite : BorelFinite F := by
  obtain ⟨d,hs,hc,K,hK,hK₀,hρ,proj,er,L,Z,hk,hp,_,hL,_,hm,htop,htend,
    κ,_,s,b,φ,E,hφ,he,_,h⟩ := borelAsymptotic F
  refine ⟨K,hK₀,hρ,hk,hm,htop,htend,fun V => ?_⟩
  obtain ⟨z,hz,ht,hz'⟩ := h V
  have hne (j) : φ j ≠ 0 := by
    intro heq
    apply b.orthonormal.ne_zero j
    apply Subtype.ext
    apply Lp.ext
    refine (hφ j).2.trans ?_
    rw [heq]
    exact (Lp.coeFn_zero ℂ 2 _).symm
  have hz₀ (j) : HasOutsideType V (z j 0) ((hK J).parameterTwist (φ j) 0) := by
    have hz0 := ht j 0
    rw [show (fun _ : Fin 1 => (0 : ℝ)) = 0 from rfl, map_zero] at hz0
    simpa using hz0
  refine ⟨s,fun j => z j 0, fun j w => (hz j w).bounds 0, fun j => ?_, ?_⟩
  · exact heckePair_at_empty V (familyIndex (𝓕) J) (borelTruncationIndex_roots F) (hK J)
      (hne j) (he j) (hφ j).1.2.1 (hφ j).1.1.1 (hz₀ j)
  intro u hu hui huo
  obtain ⟨U,hU,hr,_,hB⟩ := hz' u hui hu huo
  refine ⟨U,hU,hr,fun v hv hvi => ?_⟩
  obtain ⟨B,B',A,A',_,_,σ,σ',hσ,hσ',hline⟩ := hB v hvi hv
  let W₀ := fun j => weylGram hG hi D J hK std hs hc proj (fun S => (L S).measure) (fun S => (L S).n)
    (fun S => (L S).e) (fun S => (L S).β) Z.c (A j) (A' j) (corootPath (L J).e er)
  have h₀ := borelPoleLocal_leftFinite hK hs hc proj er L Z hk (hp J) hL b hφ he hui hvi A A' false
    (fun j => σ j false) (fun j => σ' j true) (fun j => hσ j false) (fun j => hσ' j true)
  have h₁ := borelPoleLocal_leftFinite hK hs hc proj er L Z hk (hp J) hL b hφ he hui hvi A A' true
    (fun j => σ j true) (fun j => σ' j false) (fun j => hσ j true) (fun j => hσ' j false)
  let m := (Z.haarFactor : ℂ) * (4 * π : ℂ) * (κ : ℂ)^2
  let f := fun j t => W₀ j (σ j false) (σ' j true) t t
  let c := fun j => (π : ℂ) * f j 0 / m
  have ha (l) : weylAtom z f m l = ∑' j, word l (z j 0) * c j := by
    rw [weylAtom, ← tsum_mul_left, ← tsum_div_const]
    refine tsum_congr fun j => ?_
    unfold c
    ring
  have hroots (j) (hj : c j ≠ 0) (w) : z j 0 w 0 = z j 0 w 1 := by
    have hd : BorelDeterminantType (familyIndex (𝓕) J) (φ j) := by
      by_contra hn
      have hzj : f j 0 = 0 := borelWeyl_support hK hs hc proj er L Z hk (hp J) hL
        (hφ j).1 (he j) hn (A j) (A' j) false (σ j false) (σ' j true)
        (hσ j false) (hσ' j true) 0 0
      exact hj (by simp [c,hzj])
    exact BorelDeterminantType.equal_roots V (familyIndex (𝓕) J) (borelTruncationIndex_roots F)
      (hK J) hd (hne j) (hφ j).1.1.1 (hz₀ j) w
  have hres : LineAsymptotic atTop id (fun R l =>
      continuousDiagonal (discreteSpectrum F G hG) (canonicalRow hG (U l)) (canonicalRow hG v)
        (canonicalHeightCutoff hG hi hK₀ hρ α₀ (corootVector D α₀) R) -
      ∑' j, word l (z j 0) * c j) := by
    simp_rw [← ha]
    exact hline h₀ h₁
  exact ⟨c, (h₀.1.mul_left _).div_const _, hroots, hres, hres.discriminant hroots⟩

/-- Ordinary Borel asymptotics for left-finite tests over any number field. -/
theorem kpRankTwoBorelFinite : KPRankTwoBorelFiniteStatement :=
  fun _ _ _ => borelFinite

end Langlands.KazhdanPatterson.RankTwoMoments
