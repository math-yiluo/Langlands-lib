import Langlands.Global.AdelicNormOneTruncationRightOrbitDerivative
import Langlands.Global.AdelicEnvelopingSesquilinearAdjoint

/-! # Enveloping adjunction for a sampled single-truncation pairing -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.ArthurTruncation

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints InfiniteAdelicGroupPoints
  ArthurParabolicSpaces Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {d e N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (rho : MatrixRepresentation G (Fin N))
  (atlas : NormOneLieAtlas F G hsmooth e)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "Q" => NormOneRationalQuotient F G
local notation "μ" => normOneRationalQuotientHaarMeasure F G
local notation "Γ" => rationalSubgroup F G
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "U" => AdelicEnvelopingAlgebra F G hsmooth
local notation "act" => adelicEnvelopingAction F G hsmooth hcalc
local notation "ev" => finitePlotSmoothEvaluation F G
local notation "kernel" => normOneSingleTruncationKernel hG hi D hK hρ
local notation "Λ" => truncation hG hi D hK hρ
local notation "right[" k "]" => finitePlotSmoothRightAction F G (ofInfinite F G k)
local notation "growth" => HasAdelicUniformPolynomialGrowth F G rho hsmooth hcalc
local notation "adj" => adelicEnvelopingAdjoint hsmooth

include hν

omit [IsAffine G.X.left] in
private theorem truncation_add_of_rationalInvariant (Tp : V T) (φ ψ : A → ℂ)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hφi : IsLeftInvariantUnder F G Γ φ)
    (hψi : IsLeftInvariantUnder F G Γ ψ) (x : A) :
    Λ Tp (φ + ψ) x = Λ Tp φ x + Λ Tp ψ x := by
  have h := truncation_finsetSum hG hi hν D hK hρ Tp
    (Finset.univ : Finset (Fin 2)) ![φ, ψ]
    (fun j _ => by fin_cases j <;> assumption) (fun j _ => by fin_cases j <;> assumption) x
  have hfun : (φ + ψ) = fun y => ∑ j ∈ (Finset.univ : Finset (Fin 2)), ![φ, ψ] j y := by
    funext y
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply]
  rw [hfun, h]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

set_option maxHeartbeats 3650000 in
/-- The integral of an absolutely integrable single-truncation kernel
is sesquilinear in the two acting enveloping elements. -/
def normOneSingleTruncationPairingSesquilinear (Tp : V T) (f g : S)
    (hint : ∀ a b : U, Integrable (kernel Tp (ev (act a f)) (ev (act b g))) μ) :
    U →ₗ[ℂ] (U →ₛₗ[starRingEnd ℂ] ℂ) := by
  let B (a b : U) := ∫ q, kernel Tp (ev (act a f)) (ev (act b g)) q ∂μ
  have hLeftAdd (a a' b : U) : B (a + a') b = B a b + B a' b := by
    unfold B
    rw [← integral_add (hint a b) (hint a' b)]
    apply integral_congr_ae
    refine ae_of_all _ fun q => ?_
    simp only [normOneSingleTruncationKernel, map_add, LinearMap.add_apply]
    rw [truncation_add_of_rationalInvariant hG hi hν D hK hρ Tp (ev (act a f)) (ev (act a' f))
      (act a f).val.property (act a' f).val.property _ _ q.out.val, add_mul]
    all_goals
      rintro _ ⟨r, rfl⟩ x
      exact evaluate_rational_mul F G _ r x
  have hLeftSmul (c : ℂ) (a b : U) : B (c • a) b = c • B a b := by
    unfold B
    rw [← integral_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun q => ?_
    simp only [normOneSingleTruncationKernel, map_smul, LinearMap.smul_apply]
    rw [show (c • ev (act a f)) = (fun x => c * ev (act a f) x) from rfl, truncation_const_mul,
      smul_eq_mul, mul_assoc]
  have hRightAdd (a b b' : U) : B a (b + b') = B a b + B a b' := by
    unfold B
    rw [← integral_add (hint a b) (hint a b')]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by
      simp only [normOneSingleTruncationKernel, map_add, LinearMap.add_apply, Pi.add_apply, mul_add]
  have hRightSmul (c : ℂ) (a b : U) : B a (c • b) = starRingEnd ℂ c • B a b := by
    unfold B
    rw [← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by
      simp only [normOneSingleTruncationKernel, map_smul, LinearMap.smul_apply, Pi.smul_apply,
        smul_eq_mul, map_mul]
      ring
  exact
    { toFun := fun a => { toFun := B a, map_add' := hRightAdd a, map_smul' := fun c b => hRightSmul c a b }
      map_add' := fun a b => LinearMap.ext (hLeftAdd a b)
      map_smul' := fun c a => LinearMap.ext (hLeftSmul c a) }

theorem normOneSingleTruncationPairingSesquilinear_apply (Tp : V T) (f g : S)
    (hint : ∀ a b : U, Integrable (kernel Tp (ev (act a f)) (ev (act b g))) μ) (a b : U) :
    normOneSingleTruncationPairingSesquilinear hsmooth hcalc hG hi hν D hK hρ Tp f g hint a b =
      ∫ q, kernel Tp (ev (act a f)) (ev (act b g)) q ∂μ :=
  rfl

set_option maxHeartbeats 2600000 in
include atlas in
/-- A finite sum of single-truncation pairings has the enveloping
adjunction identity when it is invariant under simultaneous right
translation of every differentiated pair. -/
theorem exists_normOneSingleTruncation_sampledAdjoint (hN : 0 < N) (hClosed : IsClosedSubgroup rho) :
    ∃ c : ℝ, ∀ {I : Type} [Fintype I] (w : I → ℂ) (Tp : I → V T),
    (∀ j α, α ∈ simpleRelativeRoots i ν → c < eval T α (Tp j)) →
    ∀ f g : S, growth f → growth g →
    (∀ (a b : U) (s : G∞),
      (∑ j, w j * (∫ q, kernel (Tp j) (ev (right[s] (act a f))) (ev (right[s] (act b g))) q ∂μ)) =
        ∑ j, w j * (∫ q, kernel (Tp j) (ev (act a f)) (ev (act b g)) q ∂μ)) →
    ∀ z : U,
      (∑ j, w j * (∫ q, kernel (Tp j) (ev (act z f)) (ev g) q ∂μ)) =
        ∑ j, w j * (∫ q, kernel (Tp j) (ev f) (ev (act (adj z) g)) q ∂μ) := by
  obtain ⟨c, hc⟩ := exists_hasDerivAt_normOneSingleTruncationPairing_rightOrbit hsmooth hcalc rho
    atlas hG hi hν D hK hρ hN hClosed
  refine ⟨c, ?_⟩
  intro I _ w Tp hTp f g hf hg hinv z
  choose curve h0 hD using hc
  have hint (j : I) (a b : U) : Integrable (kernel (Tp j) (ev (act a f)) (ev (act b g))) μ :=
    (hD 0 (Tp j) (hTp j) (act a f) (act b g) (hf.envelopingAction a) (hg.envelopingAction b)).1
  let B (j : I) := normOneSingleTruncationPairingSesquilinear hsmooth hcalc hG hi hν D hK hρ
    (Tp j) f g (hint j)
  have hB (j : I) (a b : U) : B j a b =
      ∫ q, kernel (Tp j) (ev (act a f)) (ev (act b g)) q ∂μ :=
    normOneSingleTruncationPairingSesquilinear_apply hsmooth hcalc hG hi hν D hK hρ (Tp j) f g
      (hint j) a b
  let tr (X : smoothModel F d) (a b : U) (t : ℝ) (j : I) :=
    ∫ q, kernel (Tp j) (ev (right[curve X t] (act a f))) (ev (right[curve X t] (act b g))) q ∂μ
  have htr0 (X : smoothModel F d) (a b : U) (j : I) :
      tr X a b 0 j = ∫ q, kernel (Tp j) (ev (act a f)) (ev (act b g)) q ∂μ := by
    simp only [tr, h0, map_one, Module.End.one_apply]
  have ht (X : smoothModel F d) (a b : U) :
      (fun t => ∑ j, w j * tr X a b t j) = fun _ => ∑ j, w j * tr X a b 0 j := by
    funext t
    simp only [htr0]
    exact hinv a b (curve X t)
  have hder (X : smoothModel F d) (a b : U) (j : I) :
      HasDerivAt (fun t => tr X a b t j)
        (B j (adelicDirectionalWordEnveloping hsmooth [X] * a) b +
          B j a (adelicDirectionalWordEnveloping hsmooth [X] * b)) 0 := by
    have h := (hD X (Tp j) (hTp j) (act a f) (act b g) (hf.envelopingAction a)
      (hg.envelopingAction b)).2.2.2
    rw [hB, hB, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact h
  have h := adelicEnvelopingSesquilinearAdjoint_of_sampledTranslation hsmooth w B tr
    (fun X a b => (ht X a b).eventuallyEq) hder z 1 1
  simpa only [hB, mul_one, map_one, Module.End.one_apply] using h

end Langlands.Global.ArthurTruncation
