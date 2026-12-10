import Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability
import Langlands.Shimura.PEL.HarrisKottwitzIntegralDivisionProper
import Langlands.Shimura.PEL.HarrisKottwitzIntegralGlobalDeterminant
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIntegerOrder

/-! # Changing the basis of the order in a prime-local Harris–Kottwitz datum

Replacing the basis of the order of a prime-local datum, together with its determinant
polynomial, does not change the integral moduli problem: the class-tower presheaves of the two
data are naturally isomorphic, and the representability, finite étale level map and properness
statements transfer along any natural isomorphism of class-tower presheaves. For the basis coming
from the integral basis of the Harris order, the integer order of the datum is the Harris order.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.Scheme.Modules Langlands.SchemeModule Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime]

namespace HarrisKottwitzPrimeLocalDatum

variable (Dat : HarrisKottwitzPrimeLocalDatum D C p) {r : ℕ}
    (b : Module.Basis (Fin r) (PrimeLocalIntegers p) Dat.order)
    (f : MvPolynomial (Fin r) (PrimeLocalRingOfIntegers K p))
    (hf : MvPolynomial.map (primeLocalRingOfIntegersToField K p) f =
      D.kottwitzReflexDeterminantBaseChange C (isCMSection_harrisCMSection E j τ₀)
        (fun k => (b k : A)) (D.harrisReflexToCM C).toRingHom)

/-- The datum with the same order and lattice as `Dat`, the basis `b` of the order and the
determinant polynomial `f` of `b`. -/
def withBasis : HarrisKottwitzPrimeLocalDatum D C p :=
  { Dat with rank := r, basis := b, determinant := f, determinant_map := hf }

/-- The datum with the new basis has the order of `Dat`. -/
@[simp] theorem withBasis_order : (Dat.withBasis b f hf).order = Dat.order := rfl

/-- The determinant condition of the datum with the new basis is that of `Dat`. -/
theorem determinantCondition_withBasis_iff {S : Scheme.{0}}
    (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))) (B : AbelianScheme S)
    (i : Dat.order →ₐ[PrimeLocalIntegers p] EndP p B) :
    (Dat.withBasis b f hf).DeterminantCondition s B i ↔ Dat.DeterminantCondition s B i :=
  (Dat.determinantCondition_iff_of_basis s B i b f hf).symm

end HarrisKottwitzPrimeLocalDatum

namespace HarrisKottwitzPrimeLocalTuple

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "V" => R ⊗[ℚ] A

variable {Dat : HarrisKottwitzPrimeLocalDatum D C p} {r : ℕ}
    (b : Module.Basis (Fin r) (PrimeLocalIntegers p) Dat.order)
    (f : MvPolynomial (Fin r) (PrimeLocalRingOfIntegers K p))
    (hf : MvPolynomial.map (primeLocalRingOfIntegersToField K p) f =
      D.kottwitzReflexDeterminantBaseChange C (isCMSection_harrisCMSection E j τ₀)
        (fun k => (b k : A)) (D.harrisReflexToCM C).toRingHom)
    {P : Prerequisites.{0}} {S : Scheme.{0}}
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}

/-! ## Tuples -/

/-- A tuple for `Dat` is a tuple for the datum with the new basis. -/
def toWithBasis (X : HarrisKottwitzPrimeLocalTuple Dat P s) :
    HarrisKottwitzPrimeLocalTuple (Dat.withBasis b f hf) P s where
  abelian := X.abelian
  projective := X.projective
  dimension := X.dimension
  dualWitness := X.dualWitness
  polarization := X.polarization
  isPolarization := X.isPolarization
  action := X.action
  rosati := X.rosati
  determinant :=
    (Dat.determinantCondition_withBasis_iff b f hf s X.abelian X.action).2 X.determinant

variable {b f hf} in
/-- A tuple for the datum with the new basis is a tuple for `Dat`. -/
def ofWithBasis (X : HarrisKottwitzPrimeLocalTuple (Dat.withBasis b f hf) P s) :
    HarrisKottwitzPrimeLocalTuple Dat P s where
  abelian := X.abelian
  projective := X.projective
  dimension := X.dimension
  dualWitness := X.dualWitness
  polarization := X.polarization
  isPolarization := X.isPolarization
  action := X.action
  rosati := X.rosati
  determinant :=
    (Dat.determinantCondition_withBasis_iff b f hf s X.abelian X.action).1 X.determinant

/-- Both tuples have the same rational action. -/
theorem rationalAction_toWithBasis (X : HarrisKottwitzPrimeLocalTuple Dat P s) :
    (toWithBasis b f hf X).rationalAction = X.rationalAction :=
  X.rationalAction_unique _ (toWithBasis b f hf X).rationalAction_order

variable {b f hf} in
/-- Both tuples have the same rational action. -/
theorem rationalAction_ofWithBasis (X : HarrisKottwitzPrimeLocalTuple (Dat.withBasis b f hf) P s) :
    (ofWithBasis X).rationalAction = X.rationalAction :=
  X.rationalAction_unique _ (ofWithBasis X).rationalAction_order

/-- Localized isomorphisms of tuples for `Dat` are those of the tuples for the new basis. -/
def PrimeToPIso.toWithBasis {X Y : HarrisKottwitzPrimeLocalTuple Dat P s}
    (e : PrimeToPIso X Y) : PrimeToPIso (toWithBasis b f hf X) (toWithBasis b f hf Y) :=
  ⟨e.iso, e.intertwines, e.scalar, e.polarization_eq⟩

variable {b f hf} in
/-- Localized isomorphisms of tuples for the new basis are those of the tuples for `Dat`. -/
def PrimeToPIso.ofWithBasis {X Y : HarrisKottwitzPrimeLocalTuple (Dat.withBasis b f hf) P s}
    (e : PrimeToPIso X Y) : PrimeToPIso (ofWithBasis X) (ofWithBasis Y) :=
  ⟨e.iso, e.intertwines, e.scalar, e.polarization_eq⟩

/-! ## Away levels -/

variable {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- The frames of `AwayFrame`, for the `A`-module structure on the away Tate module given by an
arbitrary rational action `ρ` in place of the rational action of the tuple. -/
abbrev AwayFrameFor [QuasiSeparatedSpace S] (X : HarrisKottwitzPrimeLocalTuple Dat P s)
    (ρ : A →ₐ[ℚ] End0 X.abelian) (a : HarrisGeometricPoint S) :=
  letI := scalarExtensionAlgebraModule A A R
  letI := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk a.hom) hAway ρ
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk a.hom).left, ⊤) hAway
  FormIso (A ⊗[ℚ] R) (D.harrisHodgePELFormBaseChange C R) (X.awayWeil hAway compatibility a)

/-- Existence of a frame with a given underlying map depends on the rational action only up to
equality. -/
theorem exists_awayFrameFor_of_eq [QuasiSeparatedSpace S]
    (X : HarrisKottwitzPrimeLocalTuple Dat P s) {ρ ρ' : A →ₐ[ℚ] End0 X.abelian} (hρ : ρ = ρ')
    (a : HarrisGeometricPoint S) (Q : (V → X.AwayTate a) → Prop)
    (hQ : ∃ η : X.AwayFrameFor hAway compatibility ρ a, Q (fun x => η.1 x)) :
    ∃ η : X.AwayFrameFor hAway compatibility ρ' a, Q (fun x => η.1 x) := by
  subst hρ
  exact hQ

variable [IsLocallyNoetherian S] {U W : TameLevel D p} {hAway compatibility}

/-- An away level of a tuple for `Dat` is one of the tuple for the new basis. -/
def AwayLevel.toWithBasis {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    (η : X.AwayLevel hAway compatibility U) :
    (toWithBasis b f hf X).AwayLevel hAway compatibility U where
  orbit a := η.orbit a
  represented a := exists_awayFrameFor_of_eq hAway compatibility X
    (rationalAction_toWithBasis b f hf X).symm a (fun g => η.orbit a = TameOrbit.mk U g)
    (η.represented a)
  transport γ := η.transport γ

variable {b f hf} in
/-- An away level of a tuple for the new basis is one of the tuple for `Dat`. -/
def AwayLevel.ofWithBasis {X : HarrisKottwitzPrimeLocalTuple (Dat.withBasis b f hf) P s}
    (η : X.AwayLevel hAway compatibility U) :
    (ofWithBasis X).AwayLevel hAway compatibility U where
  orbit a := η.orbit a
  represented a := exists_awayFrameFor_of_eq hAway compatibility X
    (rationalAction_ofWithBasis X).symm a (fun g => η.orbit a = TameOrbit.mk U g)
    (η.represented a)
  transport γ := η.transport γ

/-! ## Leveled tuples and their classes -/

namespace WithAwayLevel

/-- The leveled tuples of `Dat` and of the datum with the new basis correspond. -/
def withBasisEquiv (U : TameLevel D p) :
    WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U ≃
      WithAwayLevel (Dat := Dat.withBasis b f hf) (P := P) (s := s) hAway compatibility U where
  toFun x := ⟨toWithBasis b f hf x.tuple, x.level.toWithBasis b f hf⟩
  invFun x := ⟨ofWithBasis x.tuple, x.level.ofWithBasis⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence preserves isomorphism of leveled tuples. -/
theorem nonempty_iso_withBasisEquiv_iff
    (x y : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U) :
    Nonempty (Iso (withBasisEquiv b f hf U x) (withBasisEquiv b f hf U y)) ↔
      Nonempty (Iso x y) :=
  ⟨fun ⟨e⟩ => ⟨⟨e.tupleIso.ofWithBasis, e.orbit_eq⟩⟩,
    fun ⟨e⟩ => ⟨⟨e.tupleIso.toWithBasis b f hf, e.orbit_eq⟩⟩⟩

/-- The correspondence commutes with translation of levels. -/
theorem withBasisEquiv_translate (g : U ⟶ W)
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U) :
    withBasisEquiv b f hf W (x.translate g) = (withBasisEquiv b f hf U x).translate g :=
  rfl

set_option maxHeartbeats 400000 in
/-- The correspondence of leveled tuples commutes with base change. -/
theorem withBasisEquiv_pullbackOver {T : Scheme.{0}} [IsLocallyNoetherian T]
    {t : T ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))} (c : T ⟶ S) (hc : c ≫ s = t)
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U) :
    withBasisEquiv b f hf U (x.pullbackOver c hc) =
      (withBasisEquiv b f hf U x).pullbackOver c hc := by
  rcases x with ⟨⟨⟩, η⟩
  dsimp only [withBasisEquiv, Equiv.coe_fn_mk, pullbackOver, toWithBasis, AwayLevel.toWithBasis,
    HarrisKottwitzPrimeLocalTuple.pullbackOver, AwayLevel.pullbackOver]

/-- Isomorphism classes over a connected base correspond. -/
def classesWithBasisEquiv [ConnectedSpace S] (U : TameLevel D p) :
    Classes (Dat := Dat) (P := P) (s := s) (hAway := hAway) (compatibility := compatibility) U ≃
      Classes (Dat := Dat.withBasis b f hf) (P := P) (s := s) (hAway := hAway)
        (compatibility := compatibility) U :=
  Quotient.congr (withBasisEquiv b f hf U)
    (fun x y => (nonempty_iso_withBasisEquiv_iff b f hf x y).symm)

/-- The class of a leveled tuple goes to the class of its image. -/
theorem classesWithBasisEquiv_mk [ConnectedSpace S]
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U) :
    classesWithBasisEquiv b f hf U (Quotient.mk _ x) = Quotient.mk _ (withBasisEquiv b f hf U x) :=
  rfl

variable (hAway compatibility)

/-- The tame level functors over a connected base are isomorphic. -/
def connectedClassTowerWithBasisIso [ConnectedSpace S] :
    connectedClassTower (Dat := Dat) (P := P) (s := s) (hAway := hAway)
        (compatibility := compatibility) ≅
      connectedClassTower (Dat := Dat.withBasis b f hf) (P := P) (s := s) (hAway := hAway)
        (compatibility := compatibility) :=
  NatIso.ofComponents (fun U => (classesWithBasisEquiv b f hf U).toIso) (fun {U W} g => by
    ext q
    induction q using Quotient.inductionOn with
    | h x => rfl)

variable {hAway compatibility}

/-- The correspondence of classes commutes with the tame level maps. -/
theorem classesWithBasisEquiv_map [ConnectedSpace S] (g : U ⟶ W)
    (q : (connectedClassTower (Dat := Dat) (P := P) (s := s) (hAway := hAway)
      (compatibility := compatibility)).obj U) :
    classesWithBasisEquiv b f hf W ((connectedClassTower (Dat := Dat) (P := P) (s := s)
        (hAway := hAway) (compatibility := compatibility)).map g q) =
      (connectedClassTower (Dat := Dat.withBasis b f hf) (P := P) (s := s) (hAway := hAway)
        (compatibility := compatibility)).map g (classesWithBasisEquiv b f hf U q) := by
  induction q using Quotient.inductionOn with
  | h x => rfl

/-- The correspondence of classes commutes with pullback between connected bases. -/
theorem classesWithBasisEquiv_pullback {X Y : PrimeLocalBases K p}
    [ConnectedSpace X.obj.left] [ConnectedSpace Y.obj.left] (g : Y ⟶ X) (U : TameLevel D p)
    (q : (connectedClassTower (Dat := Dat) (P := P) (s := X.obj.hom) (hAway := hAway)
      (compatibility := compatibility)).obj U) :
    classesWithBasisEquiv b f hf U
        ((connectedClassTowerPullback Dat P hAway compatibility g).app U q) =
      (connectedClassTowerPullback (Dat.withBasis b f hf) P hAway compatibility g).app U
        (classesWithBasisEquiv b f hf U q) := by
  induction q using Quotient.inductionOn with
  | h x => exact congrArg (Quotient.mk _) (withBasisEquiv_pullbackOver b f hf g.hom.left (Over.w g.hom) x)

variable (hAway compatibility)

/-- The tame level functors over a locally Noetherian base are isomorphic. -/
def classTowerWithBasisIso :
    classTower (Dat := Dat) (P := P) (s := s) (hAway := hAway)
        (compatibility := compatibility) ≅
      classTower (Dat := Dat.withBasis b f hf) (P := P) (s := s) (hAway := hAway)
        (compatibility := compatibility) :=
  NatIso.ofComponents
    (fun U => (Equiv.piCongrRight fun c =>
      classesWithBasisEquiv (s := Langlands.AlgebraicGeometry.componentι S c ≫ s)
        b f hf U).toIso)
    (fun {U W} g => by
      ext v
      funext c
      exact classesWithBasisEquiv_map (s := Langlands.AlgebraicGeometry.componentι S c ≫ s)
        b f hf g (v c))

/-- The class-tower presheaves of `Dat` and of the datum with the new basis are isomorphic. -/
def classTowerPresheafWithBasisIso :
    classTowerPresheaf Dat P hAway compatibility ≅
      classTowerPresheaf (Dat.withBasis b f hf) P hAway compatibility :=
  NatIso.ofComponents
    (fun Y => classTowerWithBasisIso (s := Y.unop.obj.hom) b f hf hAway compatibility)
    (fun {Y Y'} g => by
      ext U v
      funext c
      exact classesWithBasisEquiv_pullback b f hf
        (PrimeLocalBases.componentHomTo g.unop c
          (Langlands.AlgebraicGeometry.componentMap g.unop.hom.left c) rfl) U
        (v (Langlands.AlgebraicGeometry.componentMap g.unop.hom.left c)))

end WithAwayLevel

/-! ## Transfer along an isomorphism of class-tower presheaves -/

section Transfer

variable {Dat₁ Dat₂ : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    (Θ : WithAwayLevel.classTowerPresheaf Dat₁ P hAway compatibility ≅
      WithAwayLevel.classTowerPresheaf Dat₂ P hAway compatibility)

/-- The isomorphism of moduli functors at a tame level. -/
def integralLevelFunctorIsoOf (U : TameLevel D p) :
    integralLevelFunctor Dat₁ P hAway compatibility U ≅
      integralLevelFunctor Dat₂ P hAway compatibility U :=
  NatIso.ofComponents (fun Y => (Θ.app Y).app U) (fun {Y Y'} g => by
    simp)

/-- The isomorphisms of moduli functors are natural in the tame level. -/
theorem integralLevelFunctorIsoOf_naturality {U W : TameLevel D p} (k : U ⟶ W) :
    (WithAwayLevel.classTowerPresheaf Dat₁ P hAway compatibility).flip.map k ≫
        (integralLevelFunctorIsoOf Θ W).hom =
      (integralLevelFunctorIsoOf Θ U).hom ≫
        (WithAwayLevel.classTowerPresheaf Dat₂ P hAway compatibility).flip.map k := by
  ext Y : 2
  exact (Θ.hom.app Y).naturality k

namespace IntegralRepresentation

variable {Θ} {U W : TameLevel D p}

variable (Θ) in
/-- A representation of the moduli functor of `Dat₁` is one of the moduli functor of `Dat₂`. -/
def transfer (Rep : IntegralRepresentation Dat₁ P hAway compatibility U) :
    IntegralRepresentation Dat₂ P hAway compatibility U where
  scheme := Rep.scheme
  represents := Rep.represents ≪≫ integralLevelFunctorIsoOf Θ U

/-- Transferred representations have the same level maps. -/
theorem levelMap_transfer (RU : IntegralRepresentation Dat₁ P hAway compatibility U)
    (k : U ⟶ W) (RW : IntegralRepresentation Dat₁ P hAway compatibility W) :
    (RU.transfer Θ).levelMap k (RW.transfer Θ) = RU.levelMap k RW := by
  unfold levelMap
  congr 1
  change RU.represents.hom ≫ (integralLevelFunctorIsoOf Θ U).hom ≫
      (WithAwayLevel.classTowerPresheaf Dat₂ P hAway compatibility).flip.map k ≫
        (integralLevelFunctorIsoOf Θ W).inv ≫ RW.represents.inv = _
  rw [← Category.assoc (integralLevelFunctorIsoOf Θ U).hom,
    ← integralLevelFunctorIsoOf_naturality, Category.assoc, Iso.hom_inv_id_assoc]

end IntegralRepresentation

include Θ

/-- Representability and smoothness transfer along an isomorphism of class-tower presheaves. -/
theorem integralRepresentabilityStatement_of_iso
    (h₂ : IntegralRepresentabilityStatement Dat₂ P hAway compatibility) :
    IntegralRepresentabilityStatement Dat₁ P hAway compatibility := by
  intro U hU
  obtain ⟨⟨Rep⟩, -⟩ := h₂ U hU
  exact ⟨⟨Rep.transfer Θ.symm⟩, fun Rep₁ => (h₂ U hU).2 (Rep₁.transfer Θ)⟩

/-- Finite étale level maps transfer along an isomorphism of class-tower presheaves. -/
theorem integralLevelMapFiniteEtaleStatement_of_iso
    (h₂ : IntegralLevelMapFiniteEtaleStatement Dat₂ P hAway compatibility) :
    IntegralLevelMapFiniteEtaleStatement Dat₁ P hAway compatibility := by
  intro U W k hU hW RU RW
  rw [← IntegralRepresentation.levelMap_transfer (Θ := Θ)]
  exact h₂ k hU hW (RU.transfer Θ) (RW.transfer Θ)

/-- Properness in the division case transfers along an isomorphism of class-tower presheaves. -/
theorem integralDivisionProperStatement_of_iso
    (h₂ : IntegralDivisionProperStatement Dat₂ P hAway compatibility) :
    IntegralDivisionProperStatement Dat₁ P hAway compatibility :=
  fun hD U hU Rep => h₂ hD U hU (Rep.transfer Θ)

end Transfer

/-! ## The three statements do not depend on the basis -/

/-- Representability and smoothness hold for the datum with the new basis exactly when they hold
for `Dat`. -/
theorem integralRepresentabilityStatement_withBasis_iff :
    IntegralRepresentabilityStatement (Dat.withBasis b f hf) P hAway compatibility ↔
      IntegralRepresentabilityStatement Dat P hAway compatibility :=
  ⟨integralRepresentabilityStatement_of_iso
      (WithAwayLevel.classTowerPresheafWithBasisIso b f hf hAway compatibility),
    integralRepresentabilityStatement_of_iso
      (WithAwayLevel.classTowerPresheafWithBasisIso b f hf hAway compatibility).symm⟩

/-- Finite étale level maps for the datum with the new basis are equivalent to those for
`Dat`. -/
theorem integralLevelMapFiniteEtaleStatement_withBasis_iff :
    IntegralLevelMapFiniteEtaleStatement (Dat.withBasis b f hf) P hAway compatibility ↔
      IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility :=
  ⟨integralLevelMapFiniteEtaleStatement_of_iso
      (WithAwayLevel.classTowerPresheafWithBasisIso b f hf hAway compatibility),
    integralLevelMapFiniteEtaleStatement_of_iso
      (WithAwayLevel.classTowerPresheafWithBasisIso b f hf hAway compatibility).symm⟩

/-- Properness in the division case for the datum with the new basis is equivalent to that for
`Dat`. -/
theorem integralDivisionProperStatement_withBasis_iff :
    IntegralDivisionProperStatement (Dat.withBasis b f hf) P hAway compatibility ↔
      IntegralDivisionProperStatement Dat P hAway compatibility :=
  ⟨integralDivisionProperStatement_of_iso
      (WithAwayLevel.classTowerPresheafWithBasisIso b f hf hAway compatibility),
    integralDivisionProperStatement_of_iso
      (WithAwayLevel.classTowerPresheafWithBasisIso b f hf hAway compatibility).symm⟩

end HarrisKottwitzPrimeLocalTuple

/-! ## The integral basis of the Harris order -/

namespace HarrisKottwitzPrimeLocalDatum

open Langlands.PrimeLocalIntegers

variable (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (hOrder : Dat.order.toSubmodule =
      Submodule.span (PrimeLocalIntegers p) (D.harrisHodgePELIntegralOrder C : Set A))

/-- For `p` not below `T`, the image of a `T`-integral form of the reflex determinant of the
integral basis of the Harris order under `integerToPrimeLocal` is a polynomial over
`PrimeLocalRingOfIntegers K p` (that is, `𝒪_K ⊗ ℤ_(p)`). Its image in `K` is the reflex
determinant of the basis of the prime-local order induced by the integral basis. -/
theorem integralBasisDeterminant_map {T : Finset (Global.FinitePlace K)}
    (hp : p ∉ primesBelow K T)
    (f : MvPolynomial (D.IntegralBasisIndex C) ((T : Set (Global.FinitePlace K)).integer K))
    (hf : MvPolynomial.map ((T : Set (Global.FinitePlace K)).integer K).toSubring.subtype f =
      D.integralBasisReflexDeterminant C) :
    MvPolynomial.map (primeLocalRingOfIntegersToField K p)
        (MvPolynomial.map (integerToPrimeLocal K T p hp) f) =
      D.kottwitzReflexDeterminantBaseChange C (isCMSection_harrisCMSection E j τ₀)
        (fun k => (Dat.integralBasisOrderBasis hOrder k : A)) (D.harrisReflexToCM C).toRingHom := by
  rw [MvPolynomial.map_map]
  have hcomp : (primeLocalRingOfIntegersToField K p).comp (integerToPrimeLocal K T p hp) =
      ((T : Set (Global.FinitePlace K)).integer K).toSubring.subtype :=
    RingHom.ext fun x => primeLocalRingOfIntegersToField_integerToPrimeLocal hp x
  rw [hcomp]
  exact hf.trans (congrArg (fun a => D.kottwitzReflexDeterminantBaseChange C
      (isCMSection_harrisCMSection E j τ₀) a (D.harrisReflexToCM C).toRingHom)
    (funext fun k => (Dat.coe_integralBasisOrderBasis hOrder k).symm))

/-- **The integer order for the integral basis.** For the basis of the prime-local order coming
from the integral basis of the Harris order, the integer order of the datum is the Harris order
itself. -/
theorem integerOrder_withBasis_integralBasis
    (f : MvPolynomial (D.IntegralBasisIndex C) (PrimeLocalRingOfIntegers K p))
    (hf : MvPolynomial.map (primeLocalRingOfIntegersToField K p) f =
      D.kottwitzReflexDeterminantBaseChange C (isCMSection_harrisCMSection E j τ₀)
        (fun k => (Dat.integralBasisOrderBasis hOrder k : A)) (D.harrisReflexToCM C).toRingHom) :
    (Dat.withBasis (Dat.integralBasisOrderBasis hOrder) f hf).integerOrder =
      D.harrisHodgePELIntegralOrder C := by
  have hM : Submodule.span ℤ (insert 1 (Set.range fun k =>
      (Dat.integralBasisOrderBasis hOrder k : A))) =
      Subalgebra.toSubmodule (D.harrisHodgePELIntegralOrder C) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x (rfl | ⟨k, rfl⟩)
      · exact (D.harrisHodgePELIntegralOrder C).one_mem
      · change (Dat.integralBasisOrderBasis hOrder k : A) ∈ D.harrisHodgePELIntegralOrder C
        rw [coe_integralBasisOrderBasis]
        exact (D.harrisHodgePELIntegralBasis C k).2
    · intro x hx
      have h := congrArg Subtype.val ((D.harrisHodgePELIntegralBasis C).sum_repr ⟨x, hx⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
      rw [← h]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Set.mem_insert_of_mem _ ⟨k, Dat.coe_integralBasisOrderBasis hOrder k⟩
  have hstab (y : A) : y ∈ PEL.latticeStabilizer
      (Subalgebra.toSubmodule (D.harrisHodgePELIntegralOrder C)) ↔
        y ∈ D.harrisHodgePELIntegralOrder C :=
    ⟨fun hy => by simpa using hy 1 (D.harrisHodgePELIntegralOrder C).one_mem,
      fun hy x hx => (D.harrisHodgePELIntegralOrder C).mul_mem hy hx⟩
  ext a
  change a ∈ PEL.involutionStableCore
      (D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution
      (PEL.latticeStabilizer (Submodule.span ℤ (insert 1 (Set.range fun k =>
        (Dat.integralBasisOrderBasis hOrder k : A))))) ↔ _
  rw [hM, PEL.mem_involutionStableCore, hstab, hstab]
  exact ⟨fun h => h.1, fun h => ⟨h, (D.involution_mem_harrisHodgePELIntegralOrder C a).2 h⟩⟩

end HarrisKottwitzPrimeLocalDatum

end Langlands.Shimura.CentralSimpleUnitaryData
