import Langlands.Shimura.PEL.HarrisCMOrdinaryGlobalAction
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFiniteActionChart

/-! # The finite prime-local action scheme over ordinary polarized moduli -/

noncomputable section

open NumberField CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.PrimeLocalIntegers

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open Langlands.Shimura.PEL
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel (locallyNoetherianTestMap)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    {P : Prerequisites.{0}} {g d m : ℕ} (a : Datum P S g d m)

local notation "Tests" X:max => ObjectProperty.FullSubcategory
  (fun T : Over X => IsLocallyNoetherian T.left)

section ChangeOfBase

variable {S' : Scheme.{0}} (b : S' ⟶ S) (T : Over S')

local notation "a₀" => a.pullback ((Over.map b).obj T).hom
local notation "a₁" => (a.pullback b).pullback T.hom
local notation "endComparison" => relativeEndBaseChangeEquiv a.abelian b T
local notation "action₀" => (Dat.integerOrder →+* CategoryTheory.End (a₀).abelian)
local notation "action₁" => (Dat.integerOrder →+* CategoryTheory.End (a₁).abelian)
local notation "compat₀" =>
  Dat.CompatibleIntegerOrderAction (((Over.map b).obj T).hom ≫ s) P
    (a₀).dualWitness (a₀).polarization
local notation "compat₁" =>
  Dat.CompatibleIntegerOrderAction (T.hom ≫ (b ≫ s)) P (a₁).dualWitness (a₁).polarization

private theorem compatible_pullback_iff (ρ : action₀) :
    compat₀ ρ ↔ compat₁ ((endComparison).toRingHom.comp ρ) := by
  let e := a.pullbackCompIso b T.hom
  change Dat.CompatibleIntegerOrderAction ((T.hom ≫ b) ≫ s) P
    (a₀).dualWitness (a₀).polarization ρ ↔ _
  rw [Category.assoc]
  exact Dat.compatibleIntegerOrderAction_iso _ P (a₁).dualWitness (a₁).polarization
    ((endComparison).toRingHom.comp ρ) (a₀).dualWitness (a₀).polarization ρ
    e.abelianIso (fun x => relativeEndBaseChangeEquiv_intertwines a.abelian b T (ρ x))
    e.polarization_eq

private def compatibleActionsBaseChangeEquiv : Subtype compat₀ ≃ Subtype compat₁ :=
  let e : action₀ ≃ action₁ :=
    { toFun := fun ρ => (endComparison).toRingHom.comp ρ
      invFun := fun ρ => (endComparison).symm.toRingHom.comp ρ
      left_inv := fun ρ => RingHom.ext fun x => (endComparison).symm_apply_apply (ρ x)
      right_inv := fun ρ => RingHom.ext fun x => (endComparison).apply_symm_apply (ρ x) }
  e.subtypeEquiv (compatible_pullback_iff Dat s a b T)

end ChangeOfBase

section Representatives

variable [IsLocallyNoetherian S] {S' : Scheme.{0}} [IsLocallyNoetherian S'] (b : S' ⟶ S)
    (H : GlobalRelativeEndomorphismRepresentation a.abelian)
    (H' : GlobalRelativeEndomorphismRepresentation (a.pullback b).abelian)

local instance : IsSeparated H.scheme.hom := H.separated
local instance : LocallyOfFiniteType H.scheme.hom := H.locallyOfFiniteType
local instance : IsSeparated H'.scheme.hom := H'.separated
local instance : LocallyOfFiniteType H'.scheme.hom := H'.locallyOfFiniteType

local notation "a'" => a.pullback b
local notation "eH" => Functor.isoWhiskerLeft (locallyNoetherianTestInclusion S).op H.comparison
local notation "eH'" => Functor.isoWhiskerLeft (locallyNoetherianTestInclusion S').op H'.comparison
local notation "X" => Dat.primeLocalRelativeActionLocus s P a.dualWitness a.polarization H.scheme eH
local notation "Y" => Dat.primeLocalRelativeActionLocus (b ≫ s) P (a').dualWitness
  (a').polarization H'.scheme eH'
local notation "Xb" => (Over.pullback b).obj X
local notation "classify₀" T => Dat.primeLocalRelativeActionLocusHomEquiv s P a.dualWitness
  a.polarization H.scheme eH ((locallyNoetherianTestMap b).obj T)
local notation "classify₁" T => Dat.primeLocalRelativeActionLocusHomEquiv (b ≫ s) P
  (a').dualWitness (a').polarization H'.scheme eH' T

/-- Pulling back the compatible action locus gives the locus for the pulled-back
ordinary datum, for any choices of relative endomorphism representatives. -/
def primeLocalRelativeActionLocusBaseChangeIso : Xb ≅ Y := by
  let : LocallyOfFiniteType (Xb).hom := MorphismProperty.pullback_snd (P := @LocallyOfFiniteType)
    (X).hom b inferInstance
  let X₀ : Tests S' := ⟨Xb, LocallyOfFiniteType.isLocallyNoetherian (Xb).hom⟩
  let X₁ : Tests S' := ⟨Y, inferInstance⟩
  let adj (T : Tests S') := ((Over.mapPullbackAdj b).homEquiv T.obj X).symm
  let compare (T : Tests S') : (T.obj ⟶ Xb) ≃ (T.obj ⟶ Y) :=
    (adj T).trans ((classify₀ T).trans
      ((compatibleActionsBaseChangeEquiv Dat s a b T.obj).trans (classify₁ T).symm))
  have hCompare (T : Tests S') (x : T.obj ⟶ Xb) :
      ((classify₁ T) (compare T x)).val =
        (relativeEndBaseChangeEquiv a.abelian b T.obj).toRingHom.comp
          ((classify₀ T) (adj T x)).val :=
    congrArg Subtype.val ((classify₁ T).apply_symm_apply
      ((compatibleActionsBaseChangeEquiv Dat s a b T.obj) ((classify₀ T) (adj T x))))
  have hNatural {T U : Tests S'} (f : T ⟶ U) (x : U.obj ⟶ Xb) :
      compare T (f.hom ≫ x) = f.hom ≫ compare U x := by
    apply (classify₁ T).injective
    apply Subtype.ext
    rw [hCompare]
    have hr := Dat.primeLocalRelativeActionLocusHomEquiv_comp (b ≫ s) P
      (a').dualWitness (a').polarization H'.scheme eH' T f (compare U x)
    change ((classify₁ T) (f.hom ≫ compare U x)).val = _ at hr
    rw [hr, hCompare]
    have hAdj : adj T (f.hom ≫ x) = ((locallyNoetherianTestMap b).map f).hom ≫ adj U x :=
      (Over.mapPullbackAdj b).homEquiv_naturality_left_symm f.hom x
    rw [hAdj, Dat.primeLocalRelativeActionLocusHomEquiv_comp]
    apply RingHom.ext
    intro z
    exact relativeEndBaseChangeEquiv_restrict a.abelian b f.hom
      (((classify₀ U) (adj U x)).val z)
  let ff := ObjectProperty.fullyFaithfulι (fun T : Over S' => IsLocallyNoetherian T.left)
  let pointEquiv (T : Tests S') : (T ⟶ X₀) ≃ (T ⟶ X₁) :=
    { toFun := fun f => ObjectProperty.homMk (compare T f.hom)
      invFun := fun f => ObjectProperty.homMk ((compare T).symm f.hom)
      left_inv := fun f => ff.map_injective ((compare T).symm_apply_apply f.hom)
      right_inv := fun f => ff.map_injective ((compare T).apply_symm_apply f.hom) }
  let e : uliftYoneda.{0}.obj X₀ ≅ uliftYoneda.{0}.obj X₁ :=
    NatIso.ofComponents (fun T => ((Equiv.ulift.trans (pointEquiv T.unop)).trans
      Equiv.ulift.symm).toIso) (by
        intro T U f
        refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
        apply ULift.ext
        apply ff.map_injective
        change compare U.unop (f.unop.hom ≫ x.down.hom) =
          f.unop.hom ≫ compare T.unop x.down.hom
        exact hNatural f.unop x.down.hom)
  exact (locallyNoetherianTestInclusion S').mapIso
    ((ULiftYoneda.fullyFaithful (Tests S')).preimageIso e)

end Representatives

variable [IsLocallyNoetherian S] (hd : 0 < d)

local notation "H" => a.cubicGraphEndomorphismRepresentation hd
local notation "eH" => Functor.isoWhiskerLeft (locallyNoetherianTestInclusion S).op (H).comparison
local instance : IsSeparated (H).scheme.hom := (H).separated
local instance : LocallyOfFiniteType (H).scheme.hom := (H).locallyOfFiniteType

/-- The scheme of compatible actions on an ordinary polarized datum over
the prime-local base. -/
def primeLocalOrdinaryActionLocus : Over S :=
  Dat.primeLocalRelativeActionLocus s P a.dualWitness a.polarization (H).scheme eH

/-- The ordinary action locus is finite over the base, as can be checked on
the affine charts of the cubic direct image. -/
theorem primeLocalOrdinaryActionLocus_isFinite :
    IsFinite (Dat.primeLocalOrdinaryActionLocus s a hd).hom := by
  let cover := a.affineCubicFrameCover hd
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) cover
  intro i
  change a.AffineCubicFrame at i
  let j := i.toBase
  let G := a.cubicGraphEndomorphismPieces hd i
  let H' : GlobalRelativeEndomorphismRepresentation (a.pullback j).abelian :=
    ⟨G.scheme, G.locallyOfFiniteType, G.separated, G.comparisonAllTests⟩
  let e := Dat.primeLocalRelativeActionLocusBaseChangeIso s a j (H) H'
  let Xi := Dat.primeLocalAffineActionLocus (j ≫ s) (a.pullback j) G
  have hfin : IsFinite Xi.hom := Dat.primeLocalAffineActionLocus_isFinite (j ≫ s)
    (a.pullback j) G (a.cubicGraphAffineChart hd i).isoCubic
  have hcomp : IsFinite (e.hom.left ≫ Xi.hom) :=
    (MorphismProperty.cancel_left_of_respectsIso (@IsFinite) e.hom.left Xi.hom).mpr hfin
  exact Eq.mp (congrArg (fun φ => IsFinite φ) (Over.w e.hom)) hcomp

#print axioms compatible_pullback_iff
#print axioms primeLocalRelativeActionLocusBaseChangeIso
#print axioms primeLocalOrdinaryActionLocus_isFinite

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
