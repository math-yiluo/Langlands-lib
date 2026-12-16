import Langlands.Shimura.PEL.HarrisKottwitzMarkedAwayLevel
import Langlands.Shimura.PEL.HarrisKottwitzAwayLevelFieldFrame
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIsoFrames
import Langlands.Shimura.PEL.ScalarExtensionRegular

/-! # Constructing a marked away level on the geometric residue field -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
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
local notation "weil" => awayAdelicWeilAlongHom0BilinearMap P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability Z.dualWitness.hasDual
  Z.dualWitness.geometry Z.dualWitness.inverseBundle Z.dualWitness.evaluation compatibility
  pt Z.polarization hAway
local notation "form" => D.harrisHodgePELFormBaseChange C Af

private def comparisonFrame :
    letI := scalarExtensionAlgebraModule A A Af
    letI := Tate.primeToFiniteAdeleAlgebraModule Z.abelian pt hAway Z.action
    letI := GroupScheme.Tate.primeToFiniteAdeleModule Z.abelian.toGrp pt hAway
    letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((pt).left, ⊤) hAway
    FormIso (A ⊗[ℚ] Af) form weil := by
  letI := scalarExtensionAlgebraModule A A Af
  letI := Tate.primeToFiniteAdeleAlgebraModule Z.abelian pt hAway Z.action
  letI := GroupScheme.Tate.primeToFiniteAdeleModule Z.abelian.toGrp pt hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((pt).left, ⊤) hAway
  refine ⟨{ away.η.toAddEquiv with map_smul' := ?_ }, away.s.symm, ?_⟩
  · intro b x
    change away.η (b • x) = b • away.η x
    induction b using TensorProduct.inductionOn with
    | add b d hb hd => rw [add_smul, add_smul, map_add, hb, hd]
    | tmul a t =>
      rw [scalarExtensionRegular_smul, Algebra.TensorProduct.comm_tmul]
      change away.η ((t ⊗ₜ[ℚ] a) * x) = act (Z.action a).asHom (t • away.η x)
      rw [show t ⊗ₜ[ℚ] a = t • ((1 : Af) ⊗ₜ[ℚ] a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], smul_mul_assoc,
        ← map_smul, away.action, mul_smul_comm]
  · intro x y
    exact away.s.eq_symm_apply.mpr (away.pairing x y)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of κ)))

variable (X : HarrisKottwitzPrimeLocalTuple Dat P (traitGeometricBase v).obj.hom)
    (e : Rationalization.of X.abelian ≅ Rationalization.of Z.abelian) (q : ℚˣ)
    (he : ∀ a, comp0 _ _ _ (X.rationalAction a).asHom e.hom =
      comp0 _ _ _ e.hom (Z.action a).asHom)
    (hq : X.dualWitness.rationalPullback P Z.dualWitness e.hom Z.polarization =
      (q : ℚ) • homPToHom0 p _ _ X.polarization)

omit [Module.Finite ℚ A] in
include he hq in
private theorem exists_marked_frame (x : D.rationalInvolution.PrimeToPoints p) :
    ∃ η : X.AwayFrame hAway compatibility c, ∀ u : V,
      act e.hom (η.1 u) = away.η (u * ((x⁻¹).val.1 : V)) := by
  let := scalarExtensionAlgebraModule A A Af
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian pt hAway X.rationalAction
  let := Tate.primeToFiniteAdeleAlgebraModule Z.abelian pt hAway Z.action
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp pt hAway
  let := GroupScheme.Tate.primeToFiniteAdeleModule Z.abelian.toGrp pt hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((pt).left, ⊤) hAway
  let F := Tate.primeToFiniteAdeleAlgebraIso pt hAway X.rationalAction Z.action e he
  let M := LinearEquiv.smulOfUnit (M := TateTwist.Divisibility.RationalAway Γ((pt).left, ⊤) p)
    (Units.map (algebraMap ℚ Af).toMonoidHom q)
  have hF : ∀ u w, weil (F u) (F w) = M (X.awayWeil hAway compatibility c u w) := by
    intro u w
    let WX := X.dualWitness
    let WZ := Z.dualWitness
    have hp := rationalWeilAlongHom0BilinearMap_similitude P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability WX.hasDual
      WZ.hasDual WX.geometry WZ.geometry WX.inverseBundle WX.evaluation WZ.inverseBundle
      WZ.evaluation (WX.additivity P WZ) compatibility rationalWeilFunctoriality pt O
      q e.hom (homPToHom0 p _ _ X.polarization) Z.polarization hq u w
    exact hp.trans (TateTwist.Divisibility.primeToFiniteAdeleAction_diagonal
      Γ((pt).left, ⊤) hAway (q : ℚ) _).symm
  let g := D.harrisPrimeToScalarExtensionContinuousEquiv (D.harrisHodgePELUnit C)
    (D.harrisHodgePELUnit_skew C) p (MulOpposite.op x⁻¹)
  let ξ := FormIso.precomp (comparisonFrame away) (ScalarExtensionSimilitudePoints.toSimilitudes g)
  refine ⟨(FormIso.transport F M hF).symm ξ, fun u => ?_⟩
  exact F.apply_symm_apply (ξ.1 u)

/-- The level obtained by pulling the comparison frame back along the marking
and transporting its orbit to the geometric points of the residue field. -/
theorem markedAwayLevel (π : End0 X.abelian) (U : TameLevel D p)
    (g x : D.rationalInvolution.PrimeToPoints p) :
    MarkedAwayLevelStatement away X e q π U g x := by
  unfold MarkedAwayLevelStatement
  dsimp only
  intro hπ ha hpol hx
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  let g₀ := MulOpposite.op g⁻¹
  let W := CompactOpenLevel.heckeLevel U U g₀
  obtain ⟨η, hη⟩ := exists_marked_frame away X e q ha hpol x
  let level := AwayLevel.ofFieldFrame W η
  have hl : level.orbit c = TameOrbit.mk W (fun u => η.1 u) :=
    AwayLevel.ofFieldFrame_orbit_identity η
  refine ⟨level, ?_, ?_⟩
  · rw [hl, TameOrbit.postcomp_mk]
    exact congrArg (TameOrbit.mk W) (funext hη)
  · rw [hl, TameOrbit.translate_mk, TameOrbit.translate_mk, TameOrbit.postcomp_mk]
    let := precomposition (D := D) (p := p) (X.AwayTate c)
    change RightOrbit.mk U.subgroup ((act π.asHom : _ → _) ∘
        fun u : V => η.1 (u * ((g⁻¹).val.1 : V))) =
      RightOrbit.mk U.subgroup (fun u : V => η.1 (u * 1))
    simp only [mul_one]
    let k := g⁻¹ * (x⁻¹ * γ * x)
    have hk : k ∈ U.inverseOpposite.subgroup := by
      simpa only [HeckeFixedAt, g₀, MulOpposite.unop_op, inv_inv] using hx
    symm
    apply (RightOrbit.mk_eq_mk U.subgroup _ _).mpr
    refine ⟨MulOpposite.op k, ?_, ?_⟩
    · simpa only [← MulOpposite.op_inv, inv_inv] using
        U.subgroup.inv_mem ((CompactOpenLevel.mem_inverseOpposite U k).mp hk)
    · funext u
      change act π.asHom (η.1 (u * ((g⁻¹).val.1 : V))) = η.1 (u * (k.val.1 : V))
      apply (Tate.rationalIso pt O e).injective
      change act e.hom (act π.asHom (η.1 (u * ((g⁻¹).val.1 : V)))) = act e.hom _
      have hc : (act e.hom).comp (act π.asHom) = (act Z.frobenius.asHom).comp (act e.hom) := by
        rw [← Tate.rationalHomMap_comp, ← Tate.rationalHomMap_comp]
        exact congrArg (fun f : Hom0 X.abelian Z.abelian => act f) hπ
      rw [← LinearMap.comp_apply, hc, LinearMap.comp_apply, hη, hη, away.frobenius]
      change away.η _ = away.η (u * (((g⁻¹).val.1 : V) *
        ((((x⁻¹).val.1 : V) * (γ.val.1 : V)) * (x.val.1 : V))) * ((x⁻¹).val.1 : V))
      have hm : (x.val.1 : V) * ((x⁻¹).val.1 : V) = 1 := x.val.1.mul_inv
      simp only [mul_assoc, hm, mul_one]

end Langlands.Shimura.PEL.KottwitzPointCount
