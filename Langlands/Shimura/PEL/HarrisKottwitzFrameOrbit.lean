import Langlands.Shimura.PEL.HarrisKottwitzShiftedPeriodOrbit
import Langlands.Shimura.PEL.HarrisKottwitzTripleConjugators
import Langlands.Shimura.PEL.HarrisAwayFrameIntegralOrbit

/-! # Coordinates for the diagonal equivalence on pairs of frames -/
noncomputable section
open MeasureTheory NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Shimura.LevelHecke
open Langlands.Shimura.KottwitzDual Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open scoped BigOperators ENNReal TensorProduct Langlands.Shimura.KottwitzLocal

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

set_option backward.isDefEq.respectTransparency.types false
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

variable {D} {p : ℕ} [Fact p.Prime]
local notation "Af" => PrimeToFiniteAdeles p
local notation "V" => Af ⊗[ℚ] A
local notation "G" => D.rationalInvolution.PrimeToPoints p

section Away
variable {M : Type} (W : TameLevel D p) (η : V → M)

/-- The level orbit represented in the coordinates of `η`. -/
def awayTranslate (x : G) : TameOrbit W M :=
  TameOrbit.mk W (fun u => η (u * (x⁻¹).val.1.val))

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Fact p.Prime] in
theorem awayTranslate_eq_iff (hi : Function.Injective η) (x y : G) :
    awayTranslate W η x = awayTranslate W η y ↔ x⁻¹ * y ∈ W.inverseOpposite.subgroup := by
  unfold awayTranslate
  rw [TameOrbit.mk_eq_mk_iff, CompactOpenLevel.mem_inverseOpposite]
  constructor
  · rintro ⟨g, hg, he⟩
    have h := hi (congrFun he 1)
    simp only [one_mul] at h
    have hu : y⁻¹ = g.unop * x⁻¹ := by
      let : IsSimpleRing A := D.simple
      have hinj : Function.Injective (algebraMap Af V) :=
        Algebra.TensorProduct.includeLeft_injective (S := Af) (algebraMap ℚ A).injective
      exact (D.rationalInvolution.baseChange Af).underlyingUnit_injective hinj (Units.ext h)
    rw [mul_inv_rev, inv_inv, hu, inv_mul_cancel_right, MulOpposite.op_unop]
    exact hg
  · intro h
    refine ⟨_, h, ?_⟩
    funext u
    have e : (x⁻¹ * y)⁻¹ * x⁻¹ = y⁻¹ := by group
    rw [mul_assoc]
    exact congrArg (fun z : G => η (u * z.val.1.val)) e.symm

end Away
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.KottwitzGlobal
variable
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
  [IsCMField K] {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] {τ₀ : L →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀)}

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier
variable {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)
    {t : KottwitzTriple D p T.extension.field.Carrier} {μaway : Measure G}
    {μp : letI := T.extension.localData.topology
      Measure T.ExtensionPoints}
    (I : RegularTripleOrbitalData T t μaway μp)
    (U : TameLevel D p) (g : TameGroup D p)
local notation "W" => U.heckeLevel U g
local notation "B" => T.extension.field.Carrier ⊗[ℚ] A
local notation "back" => markingBack c T t.delta

/-- Equality of the two level orbits as a condition on any injective
away comparison and the integral loci of the shifted period frames. -/
theorem RegularTripleOrbitalData.orbitOf_eq_iff_coordinates
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
    {M : Type} (η : V → M) (hi : Function.Injective η) (s : ℕ)
    (x y : TripleConjugators U g.unop⁻¹ T t) :
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    I.orbitOf U g x = I.orbitOf U g y ↔
    ∃ h : I.diagonal, awayTranslate W η (h.val.1 * x.pair.1) = awayTranslate W η y.pair.1 ∧
      ∀ u : B, u * h.val.2.val.1.val ∈ periodTranslate c T Dat ((back)^[s] x.pair.2) ↔
        u ∈ periodTranslate c T Dat ((back)^[s] y.pair.2) := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  refine (I.orbitOf_eq_iff U g x y).trans (exists_congr fun h => ?_)
  have ht : h.val.2⁻¹ * t.delta * T.twist h.val.2 = t.delta :=
    (finiteOrbitDiagonal_le I.awayEquiv I.atPEquiv h.property).2
  have hd : h.val.2 * t.delta = t.delta * T.twist h.val.2 := by
    rw [mul_assoc] at ht
    exact (inv_mul_eq_iff_eq_mul.mp ht).symm
  exact and_congr (awayTranslate_eq_iff W η hi _ _).symm
    (shifted_periodTranslate_iff c T Kp he _ _ _ _ hd s)

end Langlands.Shimura.PEL.KottwitzPointCount
