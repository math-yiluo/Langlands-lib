import Langlands.Shimura.PEL.HarrisKottwitzMarkedProductOrbitTuple
import Langlands.Shimura.PEL.HarrisKottwitzIntegralClassMap

/-! # The rational class of a marked product orbit's integral tuple -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Shimura.PEL HarrisPolarizedWeilLevel HarrisTaylorCMWeilLevel
open GroupScheme.Tate (Index)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S] [IsLocallyNoetherian S]
    [ConnectedSpace S]
    [hμfin : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu S k.val).X.hom]
    [hμet : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu S k.val).X.hom]
    {b : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (s : S ⟶ Spec (.of K))
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0}) (U : TameLevel D p)
    (additivity : PositivePairAdditivity D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S))
    (hb : b = s ≫ primeLocalGenericMap K p)

local notation "sCM" => s ≫ cmConjugationBaseMap E K
local notation "reflexStructure" => D.harrisTaylorReflexStructure C sCM
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L K) τ₀
local notation "lev" => Kp.productLevelFunctor.obj U
local notation "hu" => cmBaseTorsionUnit s
local notation "Reps" => WithAwayLevel (Dat := Dat) (P := P) (s := b) hAway compatibility U
variable (a : HarrisGeometricPoint S) [CharZero a.Ω]
    (Y : PositivePolarizedAction D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S))

local notation "ψ" => D.harrisHodgePELForm C
local notation "T" => Over.mk a.hom
local notation "B" => (letI := auxiliaryStarRing D C; Y.actionObj.abelianScheme)
local notation "W" => (letI := auxiliaryStarRing D C;
  DualWitness.mk Y.hasDual Y.geometry Y.inversePoincare Y.evaluation)
local notation "μ" => (letI := auxiliaryStarRing D C; Y.polarization)
local notation "ρ" => (letI := auxiliaryStarRing D C; Y.actionObj.action)
local notation "FullFrame" => Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility μ h ρ A ψ a.hom
local notation "G" => ScalarExtensionSimilitudePoints A A (FiniteAdeles ℚ) ψ
local notation "LevelSub" => ((hodgeLevelFunctor D C).obj lev).subgroup
local notation "rightAct" => Tate.weilAdelicFrameRightAction P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility μ h ρ A ψ a.hom
local notation "Level" => Tate.WeilAdelicLevel P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability compatibility rationalWeilGeometricTransport
  (W).hasDual (W).geometry (W).inverseBundle (W).evaluation μ h ρ A ψ
  a.hom a.finiteFibers torsionFiniteEtale hu LevelSub
local notation "Data" => HarrisLevelData D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility
  h a.hom a.finiteFibers torsionFiniteEtale hu lev
local notation "classOf" => HarrisNumericalWeilLevel.classOf D C hΦ P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  P.square P.universality reflexStructure compatibility h a.hom a.finiteFibers
  torsionFiniteEtale hu additivity L sCM
local notation "Good" => PositiveObjectCondition D C hΦ P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  reflexStructure
local notation "Num" => HarrisNumericalWeilLevel.NumericalObjectCondition D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality L sCM
local notation "primePart[" f "]" => (splitWeilHom0Frame p hAway P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility T (homToHom0 μ) A ρ A ψ f).1.1
local notation "image" => GroupScheme.Tate.PrimeAdic.integralImage (B).toGrp T p

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 2400 in
/-- A rational Harris class represented by a full orbit with a marked prime
frame is the forward comparison of its integral tuple. -/
def integralClassOfMarkedProductOrbit (l : Level) (f : FullFrame)
    (hl : letI : MulAction Gᵐᵒᵖ FullFrame := rightAct; l.val = RightOrbit.mk LevelSub f)
    (hf : primeFrameLattice D C p Dat B T ρ (primePart[f]).1 = image)
    (hgood : Good Y) (hnum : Num Y) :
    {x : Reps // integralProductClassAt Kp s x.tuple x.tuple.polarizationNumerator hAway
      compatibility x.level additivity hb a = classOf (⟨Y, l⟩ : Data) hgood hnum} := by
  subst b
  let := auxiliaryStarRing D C
  let g := primePart[f]
  have hdim : HarrisTaylor.PrescribedRelativeDimension E B n := hnum.1
  have hdet : D.HarrisRationalLieDeterminantCondition C hΦ reflexStructure B ρ := hgood
  let X := primeFrameTuple D C p Dat P s W μ compatibility torsionFiniteEtale ρ a.hom
    g hf Y.isPolarization Y.involutionCompatible hdim hdet
  let η := primeFrameTupleAwayLevel (P := P) Kp s W μ hAway compatibility U a ρ Y.isPolarization
    Y.involutionCompatible hdim hdet f hf l
  let x : WithAwayLevel (Dat := Dat) (P := P) (s := s ≫ primeLocalGenericMap K p)
      hAway compatibility U := ⟨X, η.1⟩
  let u := X.polarizationNumerator
  let o := X.toGenericPolarizedAction s (inferInstance : Nonempty S) u
  let rx := integralProductRepresentativeAt Kp s X u hAway compatibility x.level a
  let ry : Data := ⟨Y, l⟩
  refine ⟨x, ?_⟩
  symm
  have hx := integralProductRepresentativeAt_condition Kp s X u hAway compatibility x.level rfl a
  apply (HarrisNumericalWeilLevel.classOf_eq_iff D C hΦ P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
    reflexStructure compatibility h a.hom a.finiteFibers torsionFiniteEtale hu additivity L sCM
    ry rx hgood hx hnum (X.toGenericPolarizedAction_numerical s u rfl)).mpr
  have hρ : X.rationalAction = ρ := primeFrameTuple_rationalAction D C p Dat P s W μ
    compatibility torsionFiniteEtale ρ a.hom g hf Y.isPolarization Y.involutionCompatible hdim hdet
  let e : Y.actionObj ≅ o.actionObj :=
    RationalAlgebraAction.isoMk (Iso.refl (Rationalization.of B)) (by
      intro d
      change comp0 B B B (ρ d).asHom (id0 B) = comp0 B B B (id0 B) (X.rationalAction d).asHom
      exact (comp0_id0 _).trans
        ((congrArg (fun i : A →ₐ[ℚ] End0 B => (i d).asHom) hρ.symm).trans (id0_comp0 _).symm))
  let c := primeFramePolarizationScale D C p P W (homToHom0 μ) compatibility ρ a.hom g
  let qc := Units.mk0 c (primeFramePolarizationScale_pos D C p P W (homToHom0 μ)
    compatibility ρ a.hom g).ne'
  let q := Units.mk0 (u.denominator : ℚ) (by exact_mod_cast u.denominator_pos.ne') * qc
  have hp : homPToHom0 p X.abelian (X.dualWitness.dual P) X.polarization = c • homToHom0 μ :=
    primeFrameTuple_rationalPolarization D C p Dat P s W μ compatibility
      torsionFiniteEtale ρ a.hom g hf Y.isPolarization Y.involutionCompatible hdim hdet
  have hnumEq : homToHom0 u.numerator = (q : ℚ) • homToHom0 μ := by
    change Langlands.Rationalization.ofHom u.numerator = (q : ℚ) • homToHom0 μ
    rw [u.rational_eq, hp, smul_smul]
    rfl
  let μ' : B ⟶ (W).dual P := u.numerator
  have hpull := (DualWitness.homPToHom0_pullbackP P p W W (idP p B) (homToHomP p μ')).symm
  simp only [DualWitness.pullbackP_idP, homPToHom0_idP, homPToHom0_homToHomP] at hpull
  have hm : PolarizedWeilLevel.Multiple P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality
      additivity Y o q e := hpull.trans hnumEq
  refine ⟨q, e, hm, ?_⟩
  apply productInvariantOrbitLocalData_injective Kp (P := P) hAway compatibility a
    torsionFiniteEtale hu o U
  have hmap := productInvariantOrbitLocalData_levelIso Kp (P := P) hAway compatibility a
    torsionFiniteEtale hu additivity Y o U q e hm l
  have hr := integralProductOrbit_localData Kp s X u hAway compatibility x.level a
  let source := productInvariantOrbitLocalData Kp (P := P) hAway compatibility a
    torsionFiniteEtale hu Y U l
  let target : Set (Tate.PrimeAdic.Rational B T p) × TameOrbit U (Tate.RationalAway B T p) :=
    ((image : Set (Tate.PrimeAdic.Rational B T p)), x.level.orbit a)
  have hsource : source = target := by
    apply Prod.ext
    · let : MulAction Gᵐᵒᵖ FullFrame := rightAct
      change (productOrbitLocalData D C p Kp U hAway P W μ compatibility ρ a.hom l.1).1 = _
      rw [hl]
      exact congrArg (fun M : Submodule ℤ_[p] (Tate.PrimeAdic.Rational B T p) =>
        (M : Set (Tate.PrimeAdic.Rational B T p))) hf
    · exact η.2.symm
  have hmap' : productInvariantOrbitLocalData Kp (P := P) hAway compatibility a
      torsionFiniteEtale hu o U
      (PolarizedWeilLevel.levelIso P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability P.square P.universality compatibility h A ψ a.hom
        a.finiteFibers torsionFiniteEtale hu additivity Y o ((hodgeLevelFunctor D C).obj lev)
        q e hm l) = source := by
    have hp' : Tate.PrimeAdic.rationalHomMap T p (id0 B) = LinearMap.id :=
      Tate.PrimeAdic.rationalHomMap_identity T p
    have ha' : Tate.rationalHomMap T (fun m => m.Coprime p) (id0 B) = LinearMap.id :=
      Tate.rationalHomMap_identity T (fun m => m.Coprime p)
    exact hmap.trans (by
      change ((Tate.PrimeAdic.rationalHomMap T p (id0 B)) '' source.1,
        TameOrbit.postcomp (Tate.rationalHomMap T (fun m => m.Coprime p) (id0 B)) source.2) = source
      rw [hp', ha', LinearMap.id_coe, LinearMap.id_coe, Set.image_id, TameOrbit.postcomp_id])
  exact hmap'.trans (hsource.trans hr.symm)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
