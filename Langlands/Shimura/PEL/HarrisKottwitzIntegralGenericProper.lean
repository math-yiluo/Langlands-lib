import Langlands.Shimura.PEL.HarrisKottwitzIntegralModelAssembly
import Langlands.Shimura.PEL.HarrisTaylorCMDivisionPremiseStatements
import Langlands.Shimura.PEL.HarrisTaylorCMHarrisLevels
import Langlands.AlgebraicGeometry.NoetherianValuativeCriterion

/-! # Proper generic fibres of the integral Harris moduli schemes in the division case -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped NumberField

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Shimura.PEL HarrisPolarizedWeilLevel HarrisTaylorCMWeilLevel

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
    {h : RationalProfiniteIntegerAdeleComparison} (P : Prerequisites.{0})

local notation "test" => specTest D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "testMap" => specTestMap D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality

omit [IsCMField K] in
/-- The product level `Kp × U` of a sufficiently small tame level `U`, as a sufficiently small
CM level. -/
def PrimeLocalHyperspecialLevel.smallProductLevel (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    {U : TameLevel D p} (hU : TameLevelSufficientlySmall D p U) : SmallCMLevel D :=
  ⟨Kp.productLevelFunctor.obj U, cmPrimeToProperty_of_primeToSufficientlySmall D p
    (Fact.out : p.Prime).ne_zero Kp.dividingLevel hU⟩

/-- **Lifting along test morphisms for the rational product presheaf.** Let `φ : B' → B` be a
map of Noetherian rings and `β : Spec B' ⟶ Spec K`. If restriction of classes of the
disconnected rational class tower along the test morphism over `β ≫ c` (`c` the CM
conjugation of the base) is surjective at the product level `Kp × U`, then restriction of
classes of the rational product presheaf along the test morphism over `β` is surjective at
`U`. -/
theorem rationalProductPresheaf_map_specTestMap_surjective_of
    (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    {B' B : Type} [CommRing B'] [CommRing B] [IsNoetherianRing B'] [IsNoetherianRing B]
    (φ : B' →+* B) (β : Spec (CommRingCat.of B') ⟶ Spec (.of K)) (U : TameLevel D p)
    (hmid : Function.Surjective (((disconnectedClassTowerPresheaf D C P.preservation
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
      P.universality dualityNaturality P.polarizationBaseChange compatibility h
      torsionFiniteEtale).map (testMap φ (β ≫ cmConjugationBaseMap E K)).op).app
        (Kp.productLevelFunctor.obj U))) :
    Function.Surjective (((rationalProductPresheaf D C P dualityNaturality (h := h)
      compatibility Kp).map (testMap φ β).op).app U) := by
  let c := cmConjugationBaseMap E K
  let Fr := disconnectedClassTowerPresheaf D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  let T := cmConjugationBaseFunctor D C P
  let V := Kp.productLevelFunctor.obj U
  let iX : T.obj (test B' β) ≅ test B' (β ≫ c) :=
    ObjectProperty.isoMk _
      (Over.isoMk (Iso.refl _) (by simp [T, cmConjugationBaseFunctor, specTest, c]))
  let iY : T.obj (test B (Spec.map (CommRingCat.ofHom φ) ≫ β)) ≅
      test B (Spec.map (CommRingCat.ofHom φ) ≫ (β ≫ c)) :=
    ObjectProperty.isoMk _
      (Over.isoMk (Iso.refl _) (by simp [T, cmConjugationBaseFunctor, specTest, c]))
  have hsq : T.map (testMap φ β) ≫ iX.hom = iY.hom ≫ testMap φ (β ≫ c) := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    simp [iX, iY, T, cmConjugationBaseFunctor, specTestMap]
  have hf : T.map (testMap φ β) = iY.hom ≫ testMap φ (β ≫ c) ≫ iX.inv := by
    rw [← Category.assoc, ← hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hbij : ∀ {Z Z' : GenericBases D C P} (e : Z ≅ Z'),
      Function.Bijective ((Fr.map e.hom.op).app V) :=
    fun e => (isIso_iff_bijective _).mp inferInstance
  change Function.Surjective ((Fr.map (T.map (testMap φ β)).op).app V)
  rw [hf, op_comp, op_comp, Fr.map_comp, Fr.map_comp, NatTrans.comp_app, NatTrans.comp_app,
    types_comp, types_comp]
  exact (hbij iY).2.comp (hmid.comp (hbij iX.symm).2)

/-- **Lifting points of the generic fibre.** Let `R` represent the integral Harris moduli
functor at a tame level `U`, and let the datum have a hyperspecial level `Kp`. Let
`φ : B' → B` be a map of Noetherian rings and `β : Spec B' ⟶ Spec K`, and suppose that
restriction of rational classes along the test morphism over `β ≫ c` is surjective at the
product level `Kp × U`. Then every point `α : Spec B ⟶ R_K` of the generic fibre over
`Spec φ ≫ β` extends to a point `γ : Spec B' ⟶ R_K` over `β`. -/
theorem IntegralRepresentation.exists_lift_genericFibre
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) {U : TameLevel D p}
    (R : IntegralRepresentation Dat P hAway compatibility U)
    {B' B : Type} [CommRing B'] [CommRing B] [IsNoetherianRing B'] [IsNoetherianRing B]
    (φ : B' →+* B) (β : Spec (CommRingCat.of B') ⟶ Spec (.of K))
    (hmid : Function.Surjective (((disconnectedClassTowerPresheaf D C P.preservation
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
      P.universality dualAbelianBaseChangeNaturality.{0} P.polarizationBaseChange compatibility h
      torsionFiniteEtale).map (testMap φ (β ≫ cmConjugationBaseMap E K)).op).app
        (Kp.productLevelFunctor.obj U)))
    (α : Spec (CommRingCat.of B) ⟶ Limits.pullback R.structureMap (primeLocalGenericMap K p))
    (hαβ : α ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom φ) ≫ β) :
    ∃ γ : Spec (CommRingCat.of B') ⟶ Limits.pullback R.structureMap (primeLocalGenericMap K p),
      γ ≫ pullback.snd _ _ = β ∧ Spec.map (CommRingCat.ofHom φ) ≫ γ = α := by
  let g := primeLocalGenericMap K p
  let G := genericBaseFunctor D C P p
  let Φ := (genericFibreComparison D C P dualAbelianBaseChangeNaturality.{0} compatibility
    hAway Dat Kp).some
  let f := testMap φ β
  let a : G.obj (test B (Spec.map (CommRingCat.ofHom φ) ≫ β)) ⟶ R.scheme :=
    ObjectProperty.homMk (Over.homMk (α ≫ pullback.fst _ _) (by
      change (α ≫ pullback.fst _ _) ≫ R.structureMap = (Spec.map (CommRingCat.ofHom φ) ≫ β) ≫ g
      rw [Category.assoc, pullback.condition, ← Category.assoc, hαβ, Category.assoc]))
  have hsurj : Function.Surjective ((G.op ⋙ uliftYoneda.{1}.obj R.scheme).map f.op) :=
    surjective_map_of_iso (Functor.isoWhiskerLeft G.op R.represents ≪≫
        Functor.isoWhiskerRight Φ ((CategoryTheory.evaluation _ _).obj U)) f.op
      (rationalProductPresheaf_map_specTestMap_surjective_of P
        dualAbelianBaseChangeNaturality.{0} compatibility Kp φ β U hmid)
  obtain ⟨x', hx'⟩ := hsurj ⟨a⟩
  have hfac : G.map f ≫ x'.down = a := by
    simpa using congrArg ULift.down hx'
  let γ₀ : Spec (CommRingCat.of B') ⟶ R.scheme.obj.left := x'.down.hom.left
  have hγ₀ : γ₀ ≫ R.structureMap = β ≫ g := Over.w x'.down.hom
  have hγ₀' : Spec.map (CommRingCat.ofHom φ) ≫ γ₀ = α ≫ pullback.fst _ _ := by
    have := congrArg (fun k => k.hom.left) hfac
    simpa [a, G, f, genericBaseFunctor, specTestMap] using this
  refine ⟨pullback.lift γ₀ β hγ₀, pullback.lift_snd _ _ _, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    exact hγ₀'
  · rw [Category.assoc, pullback.lift_snd]
    exact hαβ.symm

/-- **Proper generic fibres.** Let `R` represent the integral Harris moduli functor at a
sufficiently small tame level `U`, with structure morphism separated, locally of finite type
and quasi-compact, and let the datum have a hyperspecial level `Kp`. If rational classes at
the small product level `Kp × U` extend over discrete valuation rings, then the generic fibre
of `R` is proper over `K`. -/
theorem IntegralRepresentation.isProper_genericFibre
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) {U : TameLevel D p}
    (hU : TameLevelSufficientlySmall D p U)
    (R : IntegralRepresentation Dat P hAway compatibility U)
    [IsSeparated R.structureMap] [LocallyOfFiniteType R.structureMap]
    [QuasiCompact R.structureMap]
    (hval : CMLevelDiscreteValuativeExistenceStatement D C P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
      P.universality dualAbelianBaseChangeNaturality.{0} P.polarizationBaseChange compatibility
      h torsionFiniteEtale (Kp.smallProductLevel hU)) :
    IsProper (pullback.snd R.structureMap (primeLocalGenericMap K p)) := by
  have : UniversallyClosed (pullback.snd R.structureMap (primeLocalGenericMap K p)) := by
    apply Langlands.AlgebraicGeometry.universallyClosed_of_forall_isDiscreteValuationRing_hasLift
    intro S hS
    have := hS
    obtain ⟨γ, h₁, h₂⟩ := R.exists_lift_genericFibre P hAway compatibility Kp
      (algebraMap S.R S.K) S.i₂ (hval S.R S.K (S.i₂ ≫ cmConjugationBaseMap E K)) S.i₁
      S.commSq.w
    exact ⟨⟨{ l := γ, fac_left := h₂, fac_right := h₁ }⟩⟩
  constructor

variable (D C h)

/-- **Proper generic fibres from discrete valuative existence.** Existence and finiteness of
the integral representing schemes at every prime, together with the division-case extension
of rational classes over discrete valuation rings (`DivisionCMDiscreteValuativeExistenceStatement`),
give `IntegralGenericProperStatement`. -/
theorem integralGenericProper_of_discreteValuativeExistence
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (hExist : ∀ (p : ℕ) [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
      (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p),
      IntegralRepresentabilityExistenceStatement Dat P hAway compatibility)
    (hval : DivisionCMDiscreteValuativeExistenceStatement D C P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
      P.universality dualAbelianBaseChangeNaturality.{0} P.polarizationBaseChange compatibility
      h torsionFiniteEtale) :
    IntegralGenericProperStatement D C P h compatibility := by
  intro hD p _ hAway Dat ⟨Kp⟩ U hU R
  obtain ⟨_, _, _⟩ := (hExist p Dat hAway U hU).2 R
  exact R.isProper_genericFibre P hAway compatibility Kp hU (hval hD _)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
