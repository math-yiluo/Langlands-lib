import Langlands.Shimura.PEL.HarrisKottwitzGenericFibreProof
import Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability
import Langlands.Shimura.PEL.HarrisTaylorCMArtinianClassLifting
import Langlands.AlgebraicGeometry.ArtinianLiftingSmooth
import Langlands.AlgebraicGeometry.Picard.DualAbelianBaseChangeNaturalityProof

/-! # Smooth generic fibres of the integral Harris moduli schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped NumberField

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u₁ v₁ w

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Shimura.PEL HarrisPolarizedWeilLevel HarrisTaylorCMWeilLevel

/-- Surjectivity of the map induced by a morphism is invariant under natural isomorphism of
functors to types. -/
theorem surjective_map_of_iso {C : Type u₁} [Category.{v₁} C] {F G : C ⥤ Type w} (e : F ≅ G)
    {X Y : C} (f : X ⟶ Y) (hf : Function.Surjective (G.map f)) :
    Function.Surjective (F.map f) := by
  intro y
  obtain ⟨x, hx⟩ := hf (e.hom.app Y y)
  refine ⟨e.inv.app X x, ?_⟩
  rw [← NatTrans.naturality_apply e.inv f x, hx, Iso.hom_inv_id_app_apply]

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

/-- **Artinian lifting for the rational product presheaf.** Let `φ : B' → B` be a surjection
of local Artinian rings whose kernel is killed by the maximal ideal of `B'` and
`β : Spec B' ⟶ Spec K`. At every tame level, restriction of classes of the rational Harris
presheaf at the product levels from `Spec B'` to `Spec B` is surjective. -/
theorem rationalProductPresheaf_map_specTestMap_surjective
    (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    {B' B : Type} [CommRing B'] [CommRing B] [IsLocalRing B'] [IsLocalRing B]
    [IsArtinianRing B'] [IsArtinianRing B] (φ : B' →+* B) (hφ : Function.Surjective φ)
    (hker : maximalIdeal B' * RingHom.ker φ = ⊥) (β : Spec (CommRingCat.of B') ⟶ Spec (.of K))
    (U : TameLevel D p) :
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
  have hmid := disconnectedClassTowerPullback_specTestMap_surjective D C P.preservation
    P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
    P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
    φ hφ hker (β ≫ c) V
  have hbij : ∀ {Z Z' : GenericBases D C P} (e : Z ≅ Z'),
      Function.Bijective ((Fr.map e.hom.op).app V) :=
    fun e => (isIso_iff_bijective _).mp inferInstance
  change Function.Surjective ((Fr.map (T.map (testMap φ β)).op).app V)
  rw [hf, op_comp, op_comp, Fr.map_comp, Fr.map_comp, NatTrans.comp_app, NatTrans.comp_app,
    types_comp, types_comp]
  exact (hbij iY).2.comp (hmid.comp (hbij iX.symm).2)

/-- **Smooth generic fibres.** Let `R` represent the integral Harris moduli functor at a tame
level `U`, with structure morphism locally of finite type, and suppose the datum has a
hyperspecial level `Kp`. Then the generic fibre of `R`, its base change along
`Spec K ⟶ Spec (𝒪_K ⊗ ℤ_(p))`, is smooth over `K`. -/
theorem IntegralRepresentation.smooth_genericFibre
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) {U : TameLevel D p}
    (R : IntegralRepresentation Dat P hAway compatibility U)
    [LocallyOfFiniteType R.structureMap] :
    Smooth (pullback.snd R.structureMap (primeLocalGenericMap K p)) := by
  let g := primeLocalGenericMap K p
  let G := genericBaseFunctor D C P p
  let Φ := (genericFibreComparison D C P dualAbelianBaseChangeNaturality.{0} compatibility
    hAway Dat Kp).some
  apply Langlands.AlgebraicGeometry.ArtinianLiftingSmooth.smooth_of_liftsArtinian
  intro B' B _ _ _ _ _ _ φ hφ hker α β hαβ _
  let f := testMap φ β
  let a : G.obj (test B (Spec.map (CommRingCat.ofHom φ) ≫ β)) ⟶ R.scheme :=
    ObjectProperty.homMk (Over.homMk (α ≫ pullback.fst _ _) (by
      change (α ≫ pullback.fst _ _) ≫ R.structureMap = (Spec.map (CommRingCat.ofHom φ) ≫ β) ≫ g
      rw [Category.assoc, pullback.condition, ← Category.assoc, hαβ, Category.assoc]))
  have hsurj : Function.Surjective ((G.op ⋙ uliftYoneda.{1}.obj R.scheme).map f.op) :=
    surjective_map_of_iso (Functor.isoWhiskerLeft G.op R.represents ≪≫
        Functor.isoWhiskerRight Φ ((CategoryTheory.evaluation _ _).obj U)) f.op
      (rationalProductPresheaf_map_specTestMap_surjective P dualAbelianBaseChangeNaturality.{0}
        compatibility Kp φ hφ hker β U)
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

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
