import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMRealComparison
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMIndexStatement

/-! # The averaged period row with its integral index -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open Langlands.CentralSimple Langlands.BaseChange.Unitary
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 300000
open Langlands.GroupScheme.SU3Root VirtualAway
open Langlands.Global.PrimeToFiniteAdeleCoordinates

/-- The period row for a prescribed rational functional, retaining the comparison
of the Gram determinants for this very period frame. -/
def VirtualCMModel.IndexedRow {M : Type} [Field M] [NumberField M] [IsCMField M]
    {p : ℕ} [Fact p.Prime] {θ : ℂ ≃+* PadicAlgCl p} {r : ℕ} {g : M}
    (T : VirtualCMModel θ r g) (k : Type) [Field k] [Algebra (ResidueField T.trait.R) k]
    [CharP k p] [PerfectRing k p] (P : Prerequisites.{0}) (u : ComplexExponentialSystem)
    (H : CMTraceBasis M) (d : VirtualDieudonne.FiniteSource p k) (cD : d.D.CoherentDual)
    (f : u.RegularPeriodFrame T.complexAction)
    (Ω : ComplexRiemannForm (u.obj T.complexFibre).periodLattice) (b c : M) (l : M → ℚ) : Prop :=
  T.PeriodIndex k P u H d cD f Ω ∧ ∀ x, InitialPolarization.averageForm
    (u.normalizedRegularForm T.complexAction f Ω) H 1 (c * (x * b)) = l x

open scoped NumberField
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {p : ℕ} {M : Type} [Field M] [Algebra ℚ M] (t : KottwitzTriple D p M)

variable {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
open KottwitzLocal HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
local notation "S" => D.similitudeSubfield t.rational
local notation "κ" => LocalResidueClosure v.1

namespace VirtualReference
variable (Z : VirtualReference C P v r hAway t.rational)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
variable (hD : D.IsDivision)
local notation "g" => (⟨(D.rationalInvolution.underlyingUnit t.rational : A),
  Algebra.self_mem_adjoin_singleton _ _⟩ : S)
local notation "pt" => Over.mk (traitAwayPoint v).hom
open private change_algebra from Langlands.Shimura.PEL.HarrisKottwitzVirtualCMWeil
open private away_nontrivial from Langlands.Shimura.PEL.HarrisKottwitzVirtualCMComparison
open private factor_real remove_factor from Langlands.Shimura.PEL.HarrisKottwitzVirtualCMRealComparison

local notation "pair[" W "]" => rationalWeilAlongHom0BilinearMap P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  (W).hasDual (W).geometry (W).inverseBundle (W).evaluation compatibility pt

private theorem exists_averagedWeilFrame (I : RationalIdempotentImage (Z.diagonalEnd hD))
    (hell : IsElliptic D t.rational) {B : AbelianScheme (Spec (.of (LocalResidueClosure v.1)))}
    {α : (D.similitudeSubfield t.rational) →+* End0 B}
    (e : Z.DiagonalIsogeny hD I B α) (a : A) (J : InitialPolarization P B) :
    letI := D.finite
    letI := D.similitudeSubfieldField t.rational hD
    letI := D.similitudeSubfieldBaseAlgebra t.rational
    letI : NumberField (S) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD t.rational hell
    ∀ (ψ : LinearMap.BilinForm ℚ (S)) (_V : J.RegularCoordinates α ψ compatibility hAway pt)
      (H : CMTraceBasis (S)) (c : S),
    J.W.rationalPullback P Z.X.dualWitness (e.translated a) Z.X.polarization =
      comp0 _ _ _ (α c).asHom (J.W.cmAverage P α (homToHom0 J.lam) H) →
    ∃ Q : DiagonalWeilFrame t Z compatibility hD I a,
      ∀ x, Q.row x = InitialPolarization.averageForm ψ H 1 (c * x) := by
  let alg : Unit → Algebra ℚ (S) := fun _ => inferInstance
  let := D.finite
  let := D.similitudeSubfieldField t.rational hD
  let := D.similitudeSubfieldBaseAlgebra t.rational
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD t.rational hell
  intro ψ V H c hc
  have hV := change_algebra compatibility J α ψ V H c (alg ())
  refine hV.elim fun η h₁ => h₁.elim fun δ h₂ => h₂.elim fun l h₃ => ?_
  refine ⟨transferRow t Z compatibility hD I e a J.W η δ h₃.1 l ?_, h₃.2.2⟩
  intro x
  let Away := fun m : ℕ => Nat.Coprime m p
  let := alg ()
  exact (congrArg (fun lam => δ (pair[J.W] lam Away (η 1) (η (1 ⊗ₜ[ℚ] x)))) hc).trans (h₃.2.1 x)

variable [CharP (LocalResidueClosure v.1) p] [PerfectRing (LocalResidueClosure v.1) p]

private theorem exists_indexedWeilFrame (hindex : VirtualCMModel.GeometricPeriodIndexStatement)
    (d : VirtualDieudonne.FiniteSource p κ) (cD : d.D.CoherentDual)
    (I : RationalIdempotentImage (Z.diagonalEnd hD))
    (θ : ℂ ≃+* PadicAlgCl p) (U : FrobeniusExtension.{0} p r)
    (ha : VirtualReferenceConditions (D := D) U t.rational)
    (u : ComplexExponentialSystem) (a : Aˣ) :
    letI := D.finite
    letI := D.similitudeSubfieldField t.rational hD
    letI := D.similitudeSubfieldBaseAlgebra t.rational
    letI : NumberField (S) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD t.rational ha.2.1
    ∀ (T : VirtualCMModel θ r g) [Algebra (ResidueField T.trait.R) κ]
      (e : Z.DiagonalIsogeny hD I (T.geometric κ) (T.geometricAction κ)) (H : CMTraceBasis (S)),
    let J := T.geometricPolarization κ P
    ∃ (f : u.RegularPeriodFrame T.complexAction)
      (Ω : ComplexRiemannForm (u.obj T.complexFibre).periodLattice) (c : S)
      (Q : DiagonalWeilFrame t Z compatibility hD I a.val),
      T.PeriodIndex κ P u H d cD f Ω ∧
      J.W.rationalPullback P Z.X.dualWitness (e.translated a.val) Z.X.polarization =
        comp0 _ _ _ (T.geometricAction κ c).asHom
          (J.W.cmAverage P (T.geometricAction κ) (homToHom0 J.lam) H) ∧
      ∀ x, Q.row x = InitialPolarization.averageForm
        (u.normalizedRegularForm T.complexAction f Ω) H 1 (c * x) := by
  let := D.finite
  let := D.similitudeSubfieldField t.rational hD
  let := D.similitudeSubfieldBaseAlgebra t.rational
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD t.rational ha.2.1
  intro T _ e H J
  let : IsAlgClosed κ := (placeClosedResidue_isAlgClosure v.1).1
  refine (hindex T κ P compatibility hAway u H d cD).elim fun f hf => hf.elim fun Ω hΩ => ?_
  refine hΩ.1.elim fun F => ?_
  let ψ := u.normalizedRegularForm T.complexAction f Ω
  refine (J.nonempty_regularCoordinates (T.geometricAction κ) ψ compatibility hAway pt F).elim fun V => ?_
  refine (Z.exists_translated_cmFactor hD I θ ha.2.1 T e a.val J.W _ J.rational H).elim fun c hc => ?_
  refine (exists_averagedWeilFrame t Z compatibility hD I ha.2.1 e a.val J ψ V H c hc).elim
    fun Q hQ => ⟨f, Ω, c, Q, hΩ.2, hc, hQ⟩

set_option maxRecDepth 4800 in
/-- For a prescribed comparison of integral indices, choose one period frame giving
the away and real comparisons together with the row and pullback identities. -/
theorem exists_indexedRow (hindex : VirtualCMModel.GeometricPeriodIndexStatement)
    (d : VirtualDieudonne.FiniteSource p κ) (cD : d.D.CoherentDual)
    (I : RationalIdempotentImage (Z.diagonalEnd hD))
    (θ : ℂ ≃+* PadicAlgCl p) (U : FrobeniusExtension.{0} p r)
    (ha : VirtualReferenceConditions (D := D) U t.rational) (he : Even (Module.finrank ℚ E * n))
    (u : ComplexExponentialSystem) (a : Aˣ)
    (ha₀ : VirtualForms.diagonalFunctional D t.rational C a.val ≠ 0) :
    letI := D.finite
    letI := D.similitudeSubfieldField t.rational hD
    letI := D.similitudeSubfieldBaseAlgebra t.rational
    letI : NumberField (S) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD t.rational ha.2.1
    ∀ (T : VirtualCMModel θ r g) [Algebra (ResidueField T.trait.R) κ]
      (e : Z.DiagonalIsogeny hD I (T.geometric κ) (T.geometricAction κ)) (H : CMTraceBasis (S)),
    let J := T.geometricPolarization κ P
    ∃ (b : VirtualChange (D := D) t.rational) (f : u.RegularPeriodFrame T.complexAction)
      (Ω : ComplexRiemannForm (u.obj T.complexFibre).periodLattice) (c : S),
      CMRealComparison t Z compatibility hD ha.2.1 T.Φ b ∧ c ≠ 0 ∧
      J.W.rationalPullback P Z.X.dualWitness (e.translated a.val) Z.X.polarization =
        comp0 _ _ _ (T.geometricAction κ c).asHom
          (J.W.cmAverage P (T.geometricAction κ) (homToHom0 J.lam) H) ∧
      T.IndexedRow κ P u H d cD f Ω b.val.val c (VirtualForms.diagonalFunctional D t.rational C a.val) := by
  have some_x : ∃ x, VirtualForms.diagonalFunctional D t.rational C a.val x ≠ 0 := by
    by_contra! hzero
    exact ha₀ (LinearMap.ext hzero)
  let := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  let := D.similitudeSubfieldField t.rational hD
  let := D.similitudeSubfieldBaseAlgebra t.rational
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD t.rational ha.2.1
  let := away_nontrivial p
  intro T _ e H J
  have hw := exists_indexedWeilFrame t Z compatibility hD hindex d cD I θ U ha u a T e H
  refine hw.elim fun f hf => hf.elim fun Ω hΩ => hΩ.elim fun c hz => hz.elim fun Q hQ => ?_
  obtain ⟨hidx, hc, hr⟩ := hQ
  let ψ := u.normalizedRegularForm T.complexAction f Ω
  obtain ⟨b, hb, hrow⟩ := DiagonalWeilFrame.exists_rationalAwayFrame t Z compatibility hD
    ha.2.2.1 I a.val ha₀ Q
  have hformula (x : S) : InitialPolarization.averageForm ψ H 1 (c * (x * b.val.val)) =
      VirtualForms.diagonalFunctional D t.rational C a.val x :=
    (hr (x * b.val.val)).symm.trans (hrow x)
  have hn : c ≠ 0 := by
    intro hz
    obtain ⟨x, hx⟩ := some_x
    apply hx
    rw [← hformula, hz, zero_mul, map_zero]
  refine ⟨b, f, Ω, c, ⟨hb, ?_⟩, hn, hc, hidx, hformula⟩
  have hh := VirtualForms.exists_realParity_change D t.rational C hD ha.2.2.1
    ha.2.1 (isCMSection_harrisCMSection E (algebraMap L K) τ₀) he L a ha₀ b
    (p := p) (θ := θ) (r := r) T u f Ω H c hn hformula
  refine hh.elim fun y hy => ?_
  let B (x : S) := J.W.rationalPullback P Z.X.dualWitness (e.translated a.val) Z.X.polarization =
    comp0 _ _ _ (T.geometricAction κ x).asHom
      (J.W.cmAverage P (T.geometricAction κ) (homToHom0 J.lam) H)
  have hlast := remove_factor (L := L) t hD b y c hy.1 _ hy.2 B hc
    (factor_real t Z hD I θ ha.2.1 a T e H)
  exact hlast.elim fun _ hz => hz.2

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
