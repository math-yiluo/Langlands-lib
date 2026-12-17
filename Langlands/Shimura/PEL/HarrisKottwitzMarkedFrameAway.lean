import Langlands.Shimura.PEL.HarrisKottwitzMarkedAwayLevelProof
import Langlands.Shimura.PEL.HarrisKottwitzFrameOrbit
import Langlands.Shimura.PEL.HarrisKottwitzChangeSimilarity

/-! # The away coordinate of a marked fixed point -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {γ : D.rationalInvolution.PrimeToPoints p}
    {Z : VirtualDatum C P v r} (away : Z.AwayComparison hAway compatibility γ)

local notation "Af" => PrimeToFiniteAdeles p
local notation "V" => Af ⊗[ℚ] A
local notation "κ" => LocalResidueClosure v.1
local notation "c" => traitAwayPoint v
local notation "pt" => Over.mk (c).hom
local notation "O" => (fun m : ℕ => m.Coprime p)
local notation "act" => Tate.rationalHomMap pt O
private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of κ)))

open private exists_marked_frame from Langlands.Shimura.PEL.HarrisKottwitzMarkedAwayLevelProof
local notation "G" => D.rationalInvolution.PrimeToPoints p
variable {U : TameLevel D p} {g : G}
local notation "g₀" => MulOpposite.op g⁻¹
local notation "W" => CompactOpenLevel.heckeLevel U U g₀
local notation "a₀" => CompactOpenLevel.heckeLeft U U g₀
local notation "b₀" => CompactOpenLevel.heckeRight U U g₀

section
variable (X : HarrisKottwitzPrimeLocalTuple Dat P (traitGeometricBase v).obj.hom)
    (e : Rationalization.of X.abelian ≅ Rationalization.of Z.abelian) (q : ℚˣ)
    (he : ∀ a, comp0 _ _ _ (X.rationalAction a).asHom e.hom =
      comp0 _ _ _ e.hom (Z.action a).asHom)
    (hq : X.dualWitness.rationalPullback P Z.dualWitness e.hom Z.polarization =
      (q : ℚ) • homPToHom0 p _ _ X.polarization)

include he hq in
private theorem exists_awayTranslate (level : X.AwayLevel hAway compatibility W) :
    ∃ x : G, TameOrbit.postcomp (act e.hom) (level.orbit c) = awayTranslate W away.η x := by
  let := scalarExtensionAlgebraModule A A Af
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian pt hAway X.rationalAction
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp pt hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((pt).left, ⊤) hAway
  obtain ⟨η, hη⟩ := exists_marked_frame away X e q he hq 1
  obtain ⟨ξ, hξ⟩ := level.represented c
  obtain ⟨s, hs⟩ := FormIso.exists_precomp_eq η ξ
  obtain ⟨u, hu⟩ := (D.harrisPrimeToScalarExtensionContinuousEquiv (D.harrisHodgePELUnit C)
    (D.harrisHodgePELUnit_skew C) p).surjective s
  have hu' : AwayFrame.precomp η u = ξ := by
    change FormIso.precomp η (ScalarExtensionSimilitudePoints.toSimilitudes _) = ξ
    rw [hu]
    exact hs
  refine ⟨u.unop⁻¹, ?_⟩
  rw [hξ, ← hu', TameOrbit.postcomp_mk, awayTranslate, inv_inv]
  apply congrArg (TameOrbit.mk W)
  funext x
  rw [Function.comp_apply, AwayFrame.precomp_apply, hη, inv_one]
  change away.η (_ * (1 : V)) = _
  rw [mul_one]

end

omit [Fact p.Prime] in
private theorem fixed_of_translate {M : Type} (η : V → M) (hη : Function.Injective η)
    (F : M → M) (hF : ∀ x : V, F (η x) = η (x * (γ.val.1 : V))) (x : G)
    (h : TameOrbit.postcomp F (TameOrbit.translate b₀ (awayTranslate W η x)) =
      TameOrbit.translate a₀ (awayTranslate W η x)) :
    HeckeFixedAt U.inverseOpposite (g₀).unop⁻¹ γ x := by
  have ht : awayTranslate U η (γ⁻¹ * x * g) = awayTranslate U η x := by
    unfold awayTranslate at h ⊢
    rw [TameOrbit.translate_mk, TameOrbit.postcomp_mk, TameOrbit.translate_mk] at h
    change TameOrbit.mk U (F ∘ fun z : V => η (z * ((g⁻¹).val.1 : V) * ((x⁻¹).val.1 : V))) =
      TameOrbit.mk U (fun z : V => η (z * 1 * ((x⁻¹).val.1 : V))) at h
    simp only [mul_one] at h
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← h]
    apply congrArg (TameOrbit.mk U)
    funext z
    rw [Function.comp_apply, hF, mul_assoc, mul_assoc]
    rfl
  have hm := (awayTranslate_eq_iff U η hη _ _).mp ht
  simpa only [HeckeFixedAt, MulOpposite.unop_op, inv_inv, mul_inv_rev, mul_assoc] using hm

variable {X : HarrisKottwitzPrimeLocalTuple Dat P (traitGeometricBase v).obj.hom}

/-- The away coordinate recovers the given source level under the marking
and satisfies the ordinary fixed-point equation in the chosen coset. -/
def awayConjugatorOfLevel (level : X.AwayLevel hAway compatibility W)
    (e : Rationalization.of X.abelian ≅ Rationalization.of Z.abelian) (q : ℚˣ)
    (π : End0 X.abelian)
    (he : ∀ a, comp0 _ _ _ (X.rationalAction a).asHom e.hom =
      comp0 _ _ _ e.hom (Z.action a).asHom)
    (hq : X.dualWitness.rationalPullback P Z.dualWitness e.hom Z.polarization =
      (q : ℚ) • homPToHom0 p _ _ X.polarization)
    (hπ : comp0 _ _ _ π.asHom e.hom = comp0 _ _ _ e.hom Z.frobenius.asHom)
    (hl : TameOrbit.postcomp (act π.asHom) (TameOrbit.translate b₀ (level.orbit c)) =
      TameOrbit.translate a₀ (level.orbit c)) :
    {x : G // HeckeFixedAt U.inverseOpposite (g₀).unop⁻¹ γ x ∧
      TameOrbit.postcomp (act e.hom) (level.orbit c) = awayTranslate W away.η x} := by
  let h₀ := exists_awayTranslate (U := U) (g := g) away X e q he hq level
  let x := h₀.choose
  have hx : TameOrbit.postcomp (act e.hom) (level.orbit c) = awayTranslate W away.η x := h₀.choose_spec
  refine ⟨x, fixed_of_translate (U := U) (g := g) away.η away.η.injective _ away.frobenius x ?_, hx⟩
  have hc : (act e.hom).comp (act π.asHom) = (act Z.frobenius.asHom).comp (act e.hom) := by
    rw [← Tate.rationalHomMap_comp, ← Tate.rationalHomMap_comp]
    exact congrArg (fun f : Hom0 X.abelian Z.abelian => act f) hπ
  rw [← hx, ← TameOrbit.postcomp_translate, TameOrbit.postcomp_comp, ← LinearMap.coe_comp, ← hc,
    LinearMap.coe_comp, ← TameOrbit.postcomp_comp, hl, TameOrbit.postcomp_translate]

end Langlands.Shimura.PEL.KottwitzPointCount
