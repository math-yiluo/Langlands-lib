import Langlands.Shimura.PEL.HarrisKottwitzPrimitiveDifferences
import Langlands.Shimura.PEL.HarrisKottwitzSupportedMultiplier
import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualParityReductionProof
import Langlands.Shimura.PEL.HarrisKottwitzFibreIntertwinerProof
import Langlands.Shimura.PEL.HarrisKottwitzMarkingLocalization

/-! # The Hasse parameters of the regular geometric fibre -/
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Coefficients.AdicSystem
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CrystalPeriod KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open LevelHecke
open scoped KottwitzLocal
private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀)}
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove K (rationalPrimePlace p))
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {P : Prerequisites.{0}} {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
  {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {U : TameLevel D p} (RU : IntegralRepresentation Dat P hAway compatibility U)
  (g : D.rationalInvolution.PrimeToPoints p)
local notation "g₀" => MulOpposite.op g⁻¹
variable (RW : IntegralRepresentation Dat P hAway compatibility (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹)))
local notation "a₀" => CompactOpenLevel.heckeLeft U U g₀
local notation "b₀" => CompactOpenLevel.heckeRight U U g₀
local notation "a" => traitLevelMap v (RW.levelMap (a₀) RU)
local notation "b" => traitLevelMap v (RW.levelMap (b₀) RU)
local notation "κ" => LocalResidueClosure v.1
local notation "Z" => Spec (.of κ)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace Z)
variable {D v RU g RW}
variable {m : ℕ}
local notation "σ" => D.rationalInvolution
local notation "J₀" => (CompactOpenLevel.inverseOpposite U).subgroup
variable (hU : TameLevelSufficientlySmall D p U)
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : ∀ x ∈ DoubleCoset.doubleCoset g J₀ J₀, f x ≠ 0)
variable {θ : ℂ →+* PadicAlgCl p}
variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
open MeasureTheory Langlands.GroupScheme
local notation "J" => frobeniusRegularEllipticClasses T
local notation "r" => fun i : J => tripleRepresentative D C T i.val
local notation "H" => NumberFieldHasseKernel ℚ D.rationalGroupScheme
local notation "R" => fun i : J => NumberFieldHasseKernel.Relative
  (rationalCentralizer D ((r) i).rational).hom
local notation "X" => traitCorrespondenceFixedPoints v a b m
local notation "Y" => fixedPointRegularFibre (RU := RU) (RW := RW)
  hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he
variable {μaway : Measure ((σ).PrimeToPoints p)}
  {μp : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}
  (I : ∀ i : J, RegularTripleOrbitalData T ((r) i) μaway μp)
local notation "O" => fun i : J => (I i).levelOrbits U g₀

open IsLocalRing
local notation "e₀" => FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1))
local notation "V₀" => VirtualDatum C P v (e₀ * m)

variable (i : J)
local notation "B₀" => H × (R) i
local notation "F₀'" => TripleConjugators U g T ((r) i)
local notation "π₀" => (I i).orbitOf U g₀
local notation "V" => fixedPointVirtualDatum (RU := RU) (RW := RW) hU hm
local notation "Y₀" => (Y) i
local notation "P₀" => regularFibreParameters (g := g) (U := U) c T I i

set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 300000
open VirtualReference
open private fixed_degree from Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualParityReductionProof

local notation "s₀" => tripleRepresentative D C T i.val
local notation "U₀" => fixedPointExtension c T hv
local notation "Δ₀" => fixedPointDieudonne v
local notation "Z₀" => VirtualReference C P v (e₀ * m) hAway (s₀).rational
local notation "Y₁" => fixedPointIsogenyClass (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i

/-- The marked realization attached to a geometric point in the fibre,
with no change in its polarization at either local factor. -/
def fixedPoint_identifiedRealization (Z' : Z₀) (z : Y₀) :
    Z'.IdentifiedRealization compatibility U₀ s₀ Δ₀ (V z.val) := by
  have hiso := fixedPoint_intertwiner (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i Z' z
  refine ⟨⟨hiso.1.symm.trans Z'.multiplier, ?_, ?_⟩, hiso.2.choose, hiso.2.choose_spec⟩
  · exact fixedPoint_matchesAway (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i z
  · exact fixedPoint_matchesAtP (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i z

include hdiv in
theorem supported_fibre_admissible (hx : Nonempty F₀') :
    VirtualAdmissible U₀ C T.geometric s₀ := by
  have hδ := ((nonempty_tripleConjugators_iff U g).mp hx).2
  exact (supported_admissible T i hdiv hδ).atPeriod (traitCMTriple_period (C := C) (m := m) c T hv)

/-- A localized family of differences supplies the two Hasse factors.
Only the orbit parametrization within each polarized class is required. -/
theorem regularFibreEquiv_of_localization (H₀ : VirtualAdmissible U₀ C T.geometric s₀)
    (Z' : Z₀) {β : VirtualDifferences (D := D) (s₀).rational p} {d : VirtualChange (D := D) (s₀).rational}
    (hβ : Z'.Differences compatibility U₀ s₀ Δ₀ β) (hd : β.Localizes d)
    (orbits : ∀ (X' : V₀) b', Z'.ChangedBy U₀ s₀ b' X' → X'.Realizes compatibility U₀ s₀ hAway Δ₀ →
      Nonempty ((Y₁) X' ≃ (O) i)) : Nonempty (Y₀ ≃ P₀) := by
  let : IsScalarTower ℚ E K :=
    IsScalarTower.of_algebraMap_eq (fun r' => ((algebraMap E K).map_rat_algebraMap r').symm)
  refine regularFibreEquiv_of_isogenyClasses (RU := RU) (RW := RW)
    hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he I i (Equiv.refl _)
    (hasseObject (U := U₀) hdiv H₀.regular hβ hd) ?_ ?_ ?_
  · intro z
    let M := fixedPoint_identifiedRealization (RU := RU) (RW := RW)
      hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i Z' z
    exact (M.unique_class (U := U₀) hdiv H₀.regular H₀.matching.2.2 H₀.matching.1 hβ hd).exists
  · exact fun j k => (hasseObject_isogenous_iff (U := U₀) hdiv H₀.regular hβ hd j k).mp
  · exact fun j => orbits _ _ (hasseObject_changedBy (U := U₀) hdiv H₀.regular hβ hd j)
      (hasseObject_realizes (U := U₀) hdiv H₀.regular hβ hd j)

/-- One geometric point suffices to lift the local differences on every
reference of its type. -/
theorem fixedPoint_localizes (H₀ : VirtualAdmissible U₀ C T.geometric s₀) (Z' : Z₀)
    {β : VirtualDifferences (D := D) (s₀).rational p} (hβ : Z'.Differences compatibility U₀ s₀ Δ₀ β)
    (z : Y₀) : ∃ d, β.Localizes d := by
  let M := fixedPoint_identifiedRealization (RU := RU) (RW := RW)
    hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i Z' z
  obtain ⟨d, hd, _⟩ := M.locallyMarked (U := U₀) hdiv H₀.regular H₀.matching.2.2 H₀.matching.1 hβ
  exact ⟨d, hd⟩

/-- For a supported triple the arithmetic input is needed only in even
degree, and only for one reference and one family of representatives. -/
theorem regularFibreEquiv_of_parity
    (parity : VirtualAdmissible U₀ C T.geometric s₀ → Even (Module.finrank ℚ E * n) →
      ∃ Z' : Z₀, ∃ β, Z'.Differences compatibility U₀ s₀ Δ₀ β ∧ β.FiniteParity F₀)
    (orbits : Nonempty F₀' → ∀ (Z' : Z₀) (X' : V₀) b', Z'.ChangedBy U₀ s₀ b' X' →
      X'.Realizes compatibility U₀ s₀ hAway Δ₀ → Nonempty ((Y₁) X' ≃ (O) i)) :
    Nonempty (Y₀ ≃ P₀) := by
  by_cases hx : Nonempty F₀'
  · have H₀ := supported_fibre_admissible c hdiv T hv i hx
    have hu : ∃ Z' : Z₀, ∃ β, Z'.Differences compatibility U₀ s₀ Δ₀ β ∧ β.Unobstructed F₀ := by
      rcases Nat.even_or_odd (Module.finrank ℚ E * n) with hEven | hOdd
      · obtain ⟨Z', β, hβ, hp⟩ := parity H₀ hEven
        exact ⟨Z', β, hβ, (VirtualDifferences.unobstructed_iff hdiv F₀ β).mpr (.inr hp)⟩
      · let Z' := H₀.reference P v hAway hdiv
        obtain ⟨β, hβ⟩ := H₀.primitive_differences hdiv compatibility Z'
        refine ⟨Z', β, hβ, (VirtualDifferences.unobstructed_iff hdiv F₀ β).mpr (.inl ?_)⟩
        rwa [fixed_degree hdiv H₀.regular]
    obtain ⟨Z', β, hβ, hp⟩ := hu
    obtain ⟨d, hd⟩ := VirtualDifferences.exists_localizes_of_unobstructed hdiv β hp
    exact regularFibreEquiv_of_localization (RU := RU) (RW := RW)
      hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he I i H₀ Z' hβ hd (orbits hx Z')
  · exact regularFibreEquiv_of_no_conjugators (RU := RU) (RW := RW)
      hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he I i hx

end Langlands.Shimura.PEL.KottwitzPointCount
