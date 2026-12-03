import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalTuple
import Langlands.Shimura.PEL.HarrisTaylorCMPolarizedGeometricFamilies
import Langlands.Shimura.PEL.OrbitTransport
import Langlands.Shimura.Unitary.PointsSplit
import Langlands.AbelianScheme.Tate.WeilAlongHom0
import Langlands.AbelianScheme.Tate.HarrisWeilLevels
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentSchemes

/-! # Prime-to-`p` level structures on the integral Harris tuples -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry (componentι)
open Langlands.Scheme.Modules Langlands.SchemeModule Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n) (p : ℕ)

/-- The away Harris group in the frame-operator convention. -/
abbrev TameGroup := (D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p)ᵐᵒᵖ

/-- Compact-open levels and their transporter arrows for the same frame group. -/
abbrev TameLevel := CompactOpenLevel (TameGroup D p)

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "V" => R ⊗[ℚ] A

variable {D p}

/-- A right translate is precomposition with right multiplication on the regular module. -/
@[instance_reducible]
def precomposition (M : Type) : MulAction (TameGroup D p)ᵐᵒᵖ (V → M) where
  smul g η := fun x => η (x * (g.unop.unop.val.1 : V))
  one_smul η := by
    funext x
    change η (x * 1) = η x
    rw [mul_one]
  mul_smul g h η := by
    funext x
    change η (x * ((g.unop.unop.val.1 : V) * (h.unop.unop.val.1 : V))) =
      η ((x * (g.unop.unop.val.1 : V)) * (h.unop.unop.val.1 : V))
    rw [mul_assoc]

/-- Orbits of functions, used to record the underlying maps of the actual compatible frames. -/
abbrev TameOrbit (U : TameLevel D p) (M : Type) :=
  letI := precomposition (D := D) (p := p) M
  RightOrbit (V → M) U.subgroup

namespace TameOrbit

variable {M N Q : Type} {U W Z : TameLevel D p}

/-- Orbit of a representative. -/
def mk (U : TameLevel D p) (η : V → M) : TameOrbit U M := by
  letI := precomposition (D := D) (p := p) M
  exact RightOrbit.mk U.subgroup η

/-- Postcomposition on the Tate side commutes with the level action on the source. -/
def postcomp (k : M → N) (q : TameOrbit U M) : TameOrbit U N := by
  letI := precomposition (D := D) (p := p) M
  letI := precomposition (D := D) (p := p) N
  exact RightOrbit.map U.subgroup (fun η => k ∘ η) (fun _ _ => rfl) q

@[simp] theorem postcomp_mk (k : M → N) (η : V → M) :
    postcomp k (mk U η) = mk U (k ∘ η) := rfl

@[simp] theorem postcomp_id (q : TameOrbit U M) : postcomp id q = q := by
  let := precomposition (D := D) (p := p) M
  exact RightOrbit.map_id U.subgroup q

theorem postcomp_comp (k : M → N) (l : N → Q) (q : TameOrbit U M) :
    postcomp l (postcomp k q) = postcomp (l ∘ k) q := by
  let := precomposition (D := D) (p := p) M
  let := precomposition (D := D) (p := p) N
  let := precomposition (D := D) (p := p) Q
  exact RightOrbit.map_comp U.subgroup (fun η => k ∘ η) (fun η => l ∘ η)
    (fun _ _ => rfl) (fun _ _ => rfl) q

/-- Translation and passage to the target level are defined using the transporter. -/
def translate (f : U ⟶ W) (q : TameOrbit U M) : TameOrbit W M := by
  letI := precomposition (D := D) (p := p) M
  exact RightOrbit.translate f.element f.respects q

@[simp] theorem translate_mk (f : U ⟶ W) (η : V → M) :
    translate f (mk U η) = mk W (fun x => η (x * (f.element.unop.val.1 : V))) := rfl

@[simp] theorem translate_id (q : TameOrbit U M) : translate (𝟙 U) q = q := by
  let := precomposition (D := D) (p := p) M
  exact RightOrbit.translate_one q

theorem translate_comp (f : U ⟶ W) (g : W ⟶ Z) (q : TameOrbit U M) :
    translate g (translate f q) = translate (f ≫ g) q := by
  let := precomposition (D := D) (p := p) M
  exact RightOrbit.translate_comp f.element g.element f.respects g.respects q

theorem postcomp_translate (k : M → N) (f : U ⟶ W) (q : TameOrbit U M) :
    postcomp k (translate f q) = translate f (postcomp k q) := by
  let := precomposition (D := D) (p := p) M
  let := precomposition (D := D) (p := p) N
  exact RightOrbit.map_translate (fun η => k ∘ η) (fun _ _ => rfl) f.element f.respects q

end TameOrbit

variable {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {S : Scheme.{0}} {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    (X : HarrisKottwitzPrimeLocalTuple Dat P s) {U W Z : TameLevel D p}

/-- The actual prime-to-`p` Tate module at a geometric point, tensored with `ℚ`. -/
abbrev AwayTate (a : HarrisGeometricPoint S) := Tate.RationalAway X.abelian (Over.mk a.hom) p

/-- Every integer prime to `p` acts invertibly on a prime-local test scheme. -/
theorem awayIndex_isUnit (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    (k : Index (fun m => m.Coprime p)) : IsUnit (k.val : Γ(S, ⊤)) := by
  simpa only [map_natCast] using
    (PrimeLocalIntegers.isUnit_natCast p k.property.2).map (HarrisKottwitzPrimeLocalDatum.baseScalars s)

/-- The finite étale path acts on the actual rational away Tate system. -/
def awayPath {a a' : HarrisGeometricPoint S}
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers) :
    X.AwayTate a ≃ₗ[ℚ] X.AwayTate a' :=
  Tate.rationalTransport torsionFiniteEtale X.abelian (fun m => m.Coprime p)
    (awayIndex_isUnit s) γ

variable {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- The away Weil pairing defined by the actual localized polarization. -/
abbrev awayWeil [QuasiSeparatedSpace S] (a : HarrisGeometricPoint S) :=
  awayAdelicWeilAlongHom0BilinearMap P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
    X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
    (Over.mk a.hom) (homPToHom0 p _ _ X.polarization) hAway

/-- Tensor-linear frames of the away Tate module carrying the source form to the actual
Weil pairing via a trivialization of the Tate twist. -/
abbrev AwayFrame [QuasiSeparatedSpace S] (a : HarrisGeometricPoint S) :=
  letI := scalarExtensionAlgebraModule A A R
  letI := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk a.hom) hAway X.rationalAction
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk a.hom).left, ⊤) hAway
  FormIso (A ⊗[ℚ] R) (D.harrisHodgePELFormBaseChange C R) (X.awayWeil hAway compatibility a)

variable [IsLocallyNoetherian S]

/-- A prime-to-`p` level structure is a right orbit of compatible frames at each geometric
point, with equality after transport along every finite étale path. -/
structure AwayLevel (U : TameLevel D p) where
  orbit (a : HarrisGeometricPoint S) : TameOrbit U (X.AwayTate a)
  represented (a : HarrisGeometricPoint S) :
    ∃ η : X.AwayFrame hAway compatibility a, orbit a = TameOrbit.mk U (fun x => η.1 x)
  transport {a a' : HarrisGeometricPoint S}
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers) :
    TameOrbit.postcomp (X.awayPath γ) (orbit a) = orbit a'

variable {X hAway compatibility}

@[ext] theorem AwayLevel.ext_orbit {η ξ : X.AwayLevel hAway compatibility U}
    (h : ∀ a, η.orbit a = ξ.orbit a) : η = ξ := by
  cases η
  cases ξ
  congr
  exact funext h

/-- Translation of an orbit uses the actual scalar-extension similitude of the trace form. -/
def AwayLevel.translate (f : U ⟶ W) (η : X.AwayLevel hAway compatibility U) :
    X.AwayLevel hAway compatibility W where
  orbit a := TameOrbit.translate f (η.orbit a)
  represented a := by
    obtain ⟨e, he⟩ := η.represented a
    let := scalarExtensionAlgebraModule A A R
    let := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk a.hom) hAway X.rationalAction
    let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
    let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk a.hom).left, ⊤) hAway
    let g := D.harrisPrimeToScalarExtensionContinuousEquiv (D.harrisHodgePELUnit C)
      (D.harrisHodgePELUnit_skew C) p f.element
    refine ⟨FormIso.precomp e (ScalarExtensionSimilitudePoints.toSimilitudes g), ?_⟩
    rw [he, TameOrbit.translate_mk]
    rfl
  transport γ := by rw [TameOrbit.postcomp_translate, η.transport γ]

/-- A leveled integral Harris tuple, with the level attached to its own Tate modules. -/
structure WithAwayLevel (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0}) (U : TameLevel D p) where
  tuple : HarrisKottwitzPrimeLocalTuple Dat P s
  level : tuple.AwayLevel hAway compatibility U

namespace PrimeToPIso

variable {Y Z' : HarrisKottwitzPrimeLocalTuple Dat P s}

/-- The map of actual away rational Tate modules induced by the localized isomorphism. -/
def awayMap (e : PrimeToPIso X Y) (a : HarrisGeometricPoint S) :
    X.AwayTate a →ₗ[ℚ] Y.AwayTate a :=
  Tate.rationalHomMap (Over.mk a.hom) (fun m => m.Coprime p) (homPToHom0 p _ _ e.iso.hom)

@[simp] theorem awayMap_refl (a : HarrisGeometricPoint S) :
    (PrimeToPIso.refl X).awayMap a = LinearMap.id := by
  unfold awayMap
  change Tate.rationalHomMap (Over.mk a.hom) (fun m => m.Coprime p)
    (homPToHom0 p _ _ (idP p X.abelian)) = _
  rw [homPToHom0_idP]
  exact Tate.rationalHomMap_identity _ _

theorem awayMap_trans (e : PrimeToPIso X Y) (f : PrimeToPIso Y Z') (a : HarrisGeometricPoint S) :
    (e.trans f).awayMap a = (f.awayMap a).comp (e.awayMap a) := by
  unfold awayMap
  change Tate.rationalHomMap (Over.mk a.hom) (fun m => m.Coprime p)
    (homPToHom0 p _ _ (compP p _ _ _ e.iso.hom f.iso.hom)) = _
  rw [homPToHom0_compP]
  exact Tate.rationalHomMap_comp (Over.mk a.hom) (fun m => m.Coprime p)
    (homPToHom0 p X.abelian Y.abelian e.iso.hom) (homPToHom0 p Y.abelian Z'.abelian f.iso.hom)

end PrimeToPIso

namespace WithAwayLevel

variable {x y z : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U}

/-- Over a fixed base, a prime-to-`p` isomorphism carrying the source orbit onto the
target orbit at every point. -/
structure Iso (x y : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U) where
  tupleIso : PrimeToPIso x.tuple y.tuple
  orbit_eq (a : HarrisGeometricPoint S) :
    TameOrbit.postcomp (tupleIso.awayMap a) (x.level.orbit a) = y.level.orbit a

/-- Identity of the leveled tuple. -/
def Iso.refl (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U) : Iso x x where
  tupleIso := PrimeToPIso.refl x.tuple
  orbit_eq a := by rw [PrimeToPIso.awayMap_refl]; exact TameOrbit.postcomp_id _

/-- Composition of leveled isomorphisms. -/
def Iso.trans (e : Iso x y) (f : Iso y z) : Iso x z where
  tupleIso := e.tupleIso.trans f.tupleIso
  orbit_eq a := by
    rw [PrimeToPIso.awayMap_trans]
    change TameOrbit.postcomp (f.tupleIso.awayMap a ∘ e.tupleIso.awayMap a) _ = _
    rw [← TameOrbit.postcomp_comp, e.orbit_eq a, f.orbit_eq a]

/-- Inverse of a leveled isomorphism. -/
def Iso.symm (e : Iso x y) : Iso y x where
  tupleIso := e.tupleIso.symm
  orbit_eq a := by
    have hcomp : (e.tupleIso.symm.awayMap a).comp (e.tupleIso.awayMap a) = LinearMap.id := by
      rw [← PrimeToPIso.awayMap_trans]
      unfold PrimeToPIso.awayMap
      change Tate.rationalHomMap (Over.mk a.hom) (fun m => m.Coprime p)
        (homPToHom0 p _ _ (e.tupleIso.iso.hom ≫ e.tupleIso.iso.inv)) = _
      rw [CategoryTheory.Iso.hom_inv_id]
      exact PrimeToPIso.awayMap_refl a
    rw [← e.orbit_eq a, TameOrbit.postcomp_comp]
    change TameOrbit.postcomp ((e.tupleIso.symm.awayMap a).comp (e.tupleIso.awayMap a)) _ = _
    rw [hcomp]
    exact TameOrbit.postcomp_id _

/-- Translate a tuple with level while leaving the abelian scheme, polarization and action fixed. -/
def translate (f : U ⟶ W) (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U) :
    WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W :=
  ⟨x.tuple, x.level.translate f⟩

/-- The isomorphism of tuples acts on the translated orbits by the same Tate map. -/
def Iso.translate (f : U ⟶ W) (e : Iso x y) : Iso (x.translate f) (y.translate f) where
  tupleIso := e.tupleIso
  orbit_eq a := by
    change TameOrbit.postcomp (e.tupleIso.awayMap a) (TameOrbit.translate f (x.level.orbit a)) =
      TameOrbit.translate f (y.level.orbit a)
    rw [TameOrbit.postcomp_translate, e.orbit_eq a]

section Connected

/-- The equivalence relation of prime-to-`p` isomorphism preserving the level on a
connected base. -/
def setoid [ConnectedSpace S] (U : TameLevel D p) :
    Setoid (WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U) where
  r x y := Nonempty (Iso x y)
  iseqv := ⟨fun x => ⟨Iso.refl x⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

variable [ConnectedSpace S]

/-- Isomorphism classes of the actual quadruples over a connected base. -/
abbrev Classes (U : TameLevel D p) :=
  Quotient (setoid (Dat := Dat) (P := P) (s := s) (hAway := hAway)
    (compatibility := compatibility) U)

/-- The tame level functor over a connected integral base scheme. -/
def connectedClassTower : TameLevel D p ⥤ Type 1 where
  obj U := Classes (Dat := Dat) (P := P) (s := s) (hAway := hAway)
    (compatibility := compatibility) U
  map f := TypeCat.ofHom (Quotient.map (translate f) (fun _ _ ⟨e⟩ => ⟨e.translate f⟩))
  map_id U := by
    ext q
    induction q using Quotient.inductionOn with
    | h x =>
      apply congrArg (Quotient.mk _)
      rcases x with ⟨X, η⟩
      change WithAwayLevel.mk X (η.translate (𝟙 U)) = WithAwayLevel.mk X η
      congr 1
      exact AwayLevel.ext_orbit (fun a => TameOrbit.translate_id (η.orbit a))
  map_comp f g := by
    ext q
    induction q using Quotient.inductionOn with
    | h x =>
      apply congrArg (Quotient.mk _)
      rcases x with ⟨X, η⟩
      change WithAwayLevel.mk X (η.translate (f ≫ g)) =
        WithAwayLevel.mk X ((η.translate f).translate g)
      congr 1
      exact AwayLevel.ext_orbit (fun a => (TameOrbit.translate_comp f g (η.orbit a)).symm)

end Connected

local notation "connectedTower" c => connectedClassTower (Dat := Dat) (P := P)
  (s := componentι S c ≫ s) (hAway := hAway) (compatibility := compatibility)

/-- The tame level functor over a locally Noetherian base is the product of the
towers on its actual open connected component schemes. -/
def classTower : TameLevel D p ⥤ Type 1 where
  obj U := ∀ c : _root_.ConnectedComponents S, (connectedTower c).obj U
  map f := TypeCat.ofHom (fun v c => (connectedTower c).map f (v c))
  map_id U := by
    ext v c
    exact ConcreteCategory.congr_hom ((connectedTower c).map_id U) (v c)
  map_comp f g := by
    ext v c
    exact ConcreteCategory.congr_hom ((connectedTower c).map_comp f g) (v c)

end WithAwayLevel

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
