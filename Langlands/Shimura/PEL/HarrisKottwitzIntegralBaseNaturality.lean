import Langlands.Shimura.PEL.HarrisKottwitzIntegralClassMap
import Langlands.Shimura.PEL.HarrisKottwitzProductOrbitBaseChange
import Langlands.Shimura.PEL.HarrisKottwitzPullbackNumerator
import Langlands.Shimura.PEL.HarrisKottwitzPrimeToLevelPresheaf
import Langlands.Shimura.PEL.HarrisComplexPointClasses
import Langlands.Shimura.PEL.HarrisTaylorCMPolarizedFamilyBaseChange

/-! # Naturality of the generic Harris comparison under base pullback -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField

set_option autoImplicit false
set_option quotPrecheck false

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
    {P : Prerequisites.{0}} {S T : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T]
    [IsLocallyNoetherian S] [IsLocallyNoetherian T] [ConnectedSpace S] [ConnectedSpace T]
    [hμfinS : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu S k.val).X.hom]
    [hμetS : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu S k.val).X.hom]
    [hμfinT : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu T k.val).X.hom]
    [hμetT : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu T k.val).X.hom]
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (b : T ⟶ S)
    (s : S ⟶ Spec (.of K)) (t : T ⟶ Spec (.of K)) (hst : b ≫ s = t)
    {s₀ : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {t₀ : T ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    (hs : s₀ = s ≫ primeLocalGenericMap K p) (ht : t₀ = t ≫ primeLocalGenericMap K p)
    (hb : b ≫ s₀ = t₀)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (U : TameLevel D p)

local notation "ψ" => D.harrisHodgePELForm C
local notation "lev" => Kp.productLevelFunctor.obj U
local notation "huS" => cmBaseTorsionUnit s
local notation "huT" => cmBaseTorsionUnit t
local notation "sCM" => s ≫ cmConjugationBaseMap E K
local notation "tCM" => t ≫ cmConjugationBaseMap E K
local notation "dual" => genericPullbackDualData D C P b

section Point

variable (a : HarrisGeometricPoint T)

local notation "T₀" => Over.mk a.hom
local notation "DataS" => HarrisLevelData D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility
  h (a.comp b).hom (a.comp b).finiteFibers torsionFiniteEtale huS lev
local notation "DataT" => HarrisLevelData D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility
  h a.hom a.finiteFibers torsionFiniteEtale huT lev
local notation "pull[" x "]" => productDataBaseChange (P := P) Kp b compatibility
  dualityNaturality huS huT U a dual x
local notation "localT[" x "]" => productInvariantOrbitLocalData Kp (P := P) hAway
  compatibility a torsionFiniteEtale huT (x : DataT).1 U (x : DataT).2
local notation "localS[" x "]" => productInvariantOrbitLocalData Kp (P := P) hAway
  compatibility (a.comp b) torsionFiniteEtale huS (x : DataS).1 U (x : DataS).2

omit [IsCMField K] [IsLocallyNoetherian T] [ConnectedSpace T] in
private theorem productData_eq_of_object_localData (x y : DataT)
    (hobj : x.1 = y.1) (hdata : HEq (localT[x]) (localT[y])) : x = y := by
  rcases x with ⟨ox, lx⟩
  rcases y with ⟨oy, ly⟩
  change ox = oy at hobj
  subst oy
  let hd := productInvariantOrbitLocalData_injective Kp (P := P) hAway compatibility a
    torsionFiniteEtale huT ox U (eq_of_heq hdata)
  exact congrArg (fun l => (⟨ox, l⟩ : DataT)) hd

variable (x : WithAwayLevel (Dat := Dat) (P := P) (s := s₀) hAway compatibility U)
    (u : PolarizationNumerator x.tuple)

local notation "repS" => integralProductRepresentativeAt Kp s x.tuple u hAway compatibility x.level (a.comp b)
local notation "x'" => x.pullbackOver b hb
local notation "u'" => u.pullbackOver b hb
local notation "repT" => integralProductRepresentativeAt Kp t (x').tuple u' hAway compatibility (x').level a

omit [IsCMField K] in
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 2200 in
/-- The rationalized integral representative commutes with pointed base pullback
when the polarization numerator and dual witness are pulled back together. -/
theorem integralProductRepresentativeAt_pullback : pull[repS] = repT := by
  let := auxiliaryStarRing D C
  let B := x.tuple.abelian
  let B' := (baseChange b).obj B
  let bcP : Tate.PrimeAdic.Rational B' T₀ p ≃ₗ[ℚ_[p]]
      Tate.PrimeAdic.Rational B (Over.mk (a.comp b).hom) p :=
    Tate.PrimeAdic.rationalBaseChange b B T₀ p
  let bcA : Tate.RationalAway B' T₀ p ≃ₗ[ℚ] Tate.RationalAway B (Over.mk (a.comp b).hom) p :=
    Tate.rationalBaseChange b B T₀ (fun m => m.Coprime p)
  let res : DataS := repS
  let dst : DataT := repT
  let changed : DataT := pull[res]
  change changed = dst
  have hf := level_nonempty_adelicFrame D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality b
    compatibility h a.hom (a.comp b).finiteFibers torsionFiniteEtale huS res.1 lev res.2
  apply productData_eq_of_object_localData Kp t hAway compatibility U a changed dst
  · exact framedGenericPolarizedActionBaseChange_eq b hb x.tuple u s t inferInstance inferInstance
      dualityNaturality h a hf
  · let target := Set (Tate.PrimeAdic.Rational B' T₀ p) × TameOrbit U (Tate.RationalAway B' T₀ p)
    let move (d : target) := (bcP '' d.1, TameOrbit.postcomp bcA d.2)
    let unmove (d : Set (Tate.PrimeAdic.Rational B (Over.mk (a.comp b).hom) p) ×
        TameOrbit U (Tate.RationalAway B (Over.mk (a.comp b).hom) p)) : target :=
      (bcP.symm '' d.1, TameOrbit.postcomp bcA.symm d.2)
    have hp : (bcP.symm : _ → _) ∘ bcP = id := funext bcP.symm_apply_apply
    have ha : (bcA.symm : _ → _) ∘ bcA = id := funext bcA.symm_apply_apply
    have hi : Function.Injective move := Function.LeftInverse.injective (g := unmove) (by
      intro d
      apply Prod.ext
      · change bcP.symm '' (bcP '' d.1) = d.1
        rw [Set.image_image]
        change ((bcP.symm : _ → _) ∘ bcP) '' d.1 = d.1
        rw [hp, Set.image_id]
      · change TameOrbit.postcomp bcA.symm (TameOrbit.postcomp bcA d.2) = d.2
        rw [TameOrbit.postcomp_comp, ha, TameOrbit.postcomp_id])
    have hc : move (localT[changed] : target) = localS[res] :=
      productDataBaseChange_localData (P := P) Kp b hAway compatibility dualityNaturality
        huS huT U a dual res
    have hsrc := integralProductOrbit_localData Kp s x.tuple u hAway compatibility x.level (a.comp b)
    have hdst := integralProductOrbit_localData Kp t (x').tuple u' hAway compatibility (x').level a
    have hpres : move (localT[dst] : target) = localS[res] := by
      refine (congrArg move hdst).trans (Eq.trans ?_ hsrc.symm)
      apply Prod.ext
      · exact primeTateImage_baseChange (p := p) B T₀ b
      · change TameOrbit.postcomp bcA (TameOrbit.postcomp bcA.symm (x.level.orbit (a.comp b))) = _
        rw [TameOrbit.postcomp_comp,
          show (bcA : _ → _) ∘ bcA.symm = id from funext bcA.apply_symm_apply,
          TameOrbit.postcomp_id]
    exact heq_of_eq (hi (hc.trans hpres.symm))

end Point

variable (lieS : LieBaseChangeNaturalityStatement S)
    (addS : PositivePairAdditivity D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S))
    (addT : PositivePairAdditivity D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := T))

local notation "hCM" => (Category.assoc b s (cmConjugationBaseMap E K)).symm.trans
  (congrArg (fun z => z ≫ cmConjugationBaseMap E K) hst)
local notation "familyS" => compatibleGeometricFamilyTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  sCM compatibility h torsionFiniteEtale huS addS
local notation "familyT" => compatibleGeometricFamilyTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  tCM compatibility h torsionFiniteEtale huT addT

/-- The rational product-level pullback on connected generic bases, using
the pulled-back dual witness as the changed presentation. -/
abbrev integralGenericFamilyPullback :
    Kp.productLevelFunctor ⋙ familyS ⟶ Kp.productLevelFunctor ⋙ familyT :=
  Functor.whiskerLeft Kp.productLevelFunctor
    (geometricFamilyTowerPullback D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality
      dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
      b sCM tCM hCM lieS huS huT dual addS addT)

variable (dualData : ∀ Y : PositivePolarizedAction D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
      (S := S),
    PositivePullbackDualData D C P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability P.square P.universality b Y)

local notation "pullFamily[" d "]" => geometricFamilyTowerPullback D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  b sCM tCM hCM lieS huS huT d addS addT

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2200 in
/-- On connected classes the generic comparison commutes with the integral
pullback and the rational geometric-family pullback for any changed dual data. -/
theorem integralGenericClassMap_pullback_mk
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := s₀) hAway compatibility U) :
    integralGenericClassMap (P := P) Kp t hAway compatibility U addT ht
        (Quotient.mk _ (x.pullbackOver b hb)) =
      (pullFamily[dualData]).app lev
        (integralGenericClassMap (P := P) Kp s hAway compatibility U addS hs (Quotient.mk _ x)) := by
  let u := x.tuple.polarizationNumerator
  let x' := x.pullbackOver b hb
  let u' : PolarizationNumerator x'.tuple := u.pullbackOver b hb
  have htarget := integralGenericClassMap_mk Kp t hAway compatibility U addT ht x' u'
  have hsource := integralGenericClassMap_mk Kp s hAway compatibility U addS hs x u
  let source := integralProductFamily Kp s x.tuple u hAway compatibility x.level addS hs
  have hchoices : pullFamily[dualData] = pullFamily[dual] :=
    geometricFamilyTowerPullback_dualData D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality
      dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
      b sCM tCM hCM lieS huS huT dualData addS addT dual
  refine htarget.trans (Eq.trans ?_ ((congrArg (fun k : familyS ⟶ familyT => k.app lev source)
    hchoices.symm).trans ?_))
  · apply Subtype.ext
    funext a
    let := auxiliaryStarRing D C
    let aS := a.comp b
    let res := integralProductRepresentativeAt Kp s x.tuple u hAway compatibility x.level aS
    let dst := integralProductRepresentativeAt Kp t x'.tuple u' hAway compatibility x'.level a
    let hgood := integralProductRepresentativeAt_condition Kp s x.tuple u hAway compatibility x.level hs aS
    let hnum := x.tuple.toGenericPolarizedAction_numerical s u hs
    have hbc : productDataBaseChange (P := P) Kp b compatibility dualityNaturality
        huS huT U a dual res = dst :=
      integralProductRepresentativeAt_pullback Kp b s t hb hAway compatibility dualityNaturality U a x u
    obtain ⟨hg', hn', hpull⟩ :=
      classTowerBaseChangeAlong_classOf D C P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability P.square P.universality
        dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
        b sCM tCM hCM a.hom aS.finiteFibers a.finiteFibers lieS huS huT dual addS addT
        res hgood hnum
    refine Eq.trans ?_ hpull.symm
    let refT := D.harrisTaylorReflexStructure C tCM
    let hΦ := isCMSection_harrisCMSection E (algebraMap L K) τ₀
    let classOf := HarrisNumericalWeilLevel.classOf D C hΦ P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
      refT compatibility h a.hom a.finiteFibers
      torsionFiniteEtale huT addT L tCM (U := lev)
    let Data := HarrisLevelData D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility
      h a.hom a.finiteFibers torsionFiniteEtale huT lev
    let good (y : Data) := PositiveObjectCondition D C hΦ P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality refT y.1
    let num (y : Data) := HarrisNumericalWeilLevel.NumericalObjectCondition D C P.preservation
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
      P.universality L tCM y.1
    let toClass (y : {y : Data // good y ∧ num y}) := classOf y.1 y.2.1 y.2.2
    let l : {y : Data // good y ∧ num y} := ⟨dst,
      integralProductRepresentativeAt_condition Kp t x'.tuple u' hAway compatibility x'.level ht a,
      x'.tuple.toGenericPolarizedAction_numerical t u' ht⟩
    let r : {y : Data // good y ∧ num y} := ⟨_, hg', hn'⟩
    have he : l = r := Subtype.ext hbc.symm
    exact congrArg toClass he
  · exact congrArg (fun y => (pullFamily[dualData]).app lev y) hsource.symm

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
