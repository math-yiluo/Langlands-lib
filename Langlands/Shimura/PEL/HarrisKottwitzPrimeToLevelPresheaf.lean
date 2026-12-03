import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalBaseChange
import Langlands.Shimura.PEL.HarrisKottwitzPrimeToLevel
import Langlands.AbelianScheme.Tate.AdelicBaseChange
import Langlands.AbelianScheme.Tate.BaseChangeCoherence
import Langlands.AbelianScheme.Tate.PathBaseChange
import Langlands.AbelianScheme.Tate.WeilAlongHomBaseChange

/-! # The prime-to-`p` integral Harris moduli presheaf -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule

variable {S T : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T]
    {B : AbelianScheme S} (P : Prerequisites.{0}) (W : DualWitness B) (b : T ⟶ S)
    (W' : DualWitness ((baseChange b).obj B)) (t : Over T)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

local notation "pair" => rationalWeilAlongHom0BilinearMap P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
  W.inverseBundle W.evaluation compatibility ((Over.map b).obj t)
local notation "pair'" => rationalWeilAlongHom0BilinearMap P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W'.hasDual W'.geometry
  W'.inverseBundle W'.evaluation compatibility t

/-- The actual Weil pairing respects localized pullback, using the canonical identification
of the Tate modules. The twist has the same test scheme on both sides. -/
theorem DualWitness.rationalWeilAlongHomP_baseChange (p : ℕ) [Fact p.Prime]
    (L : HomP p B (W.dual P)) (Q : ℕ → Prop)
    (x y : Tate.Rational ((baseChange b).obj B) t Q) :
    pair' (homPToHom0 p _ _ (W.pullbackPMap P p b W' L)) Q x y =
      pair (homPToHom0 p _ _ L) Q (Tate.rationalBaseChange b B t Q x)
        (Tate.rationalBaseChange b B t Q y) := by
  induction L using TensorProduct.inductionOn with
  | add f g hf hg =>
    simp only [map_add, rationalWeilAlongHom0BilinearMap_add, hf, hg]
  | tmul r f =>
    have hf := rationalWeilAlongHomBilinearMap_baseChange b B P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.universality
      W.hasDual W.geometry W.inverseBundle W.evaluation W'.hasDual W'.geometry W'.inverseBundle
      W'.evaluation t compatibility f Q x y
    simp only [DualWitness.pullbackPMap_tmul, homPToHom0_tmul,
      rationalWeilAlongHom0BilinearMap_apply, Tate.rationalHomMap_tmul,
      LinearMap.smul_apply, map_smul]
    exact congrArg (fun v => PrimeLocalIntegers.toRat p r • v) hf

end Langlands.AbelianScheme.PolarizedFiniteLevel

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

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
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "orders" => (fun m : ℕ => Nat.Coprime m p)

variable {S T B : Scheme.{0}} [IsLocallyNoetherian S] [IsLocallyNoetherian T]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {t : T ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {u : B ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p}
    (X : HarrisKottwitzPrimeLocalTuple Dat P s) (b : T ⟶ S)
    (hb : b ≫ s = t) (a : HarrisGeometricPoint T)

/-- The actual Tate comparison from the pulled-back scheme to the value at the image point. -/
abbrev awayTateComparison : (X.pullbackOver b hb).AwayTate a ≃ₗ[ℚ] X.AwayTate (a.comp b) :=
  Tate.rationalBaseChange b X.abelian (Over.mk a.hom) orders

/-- The same comparison is linear for the extended action of the order on the Tate module. -/
def awayTensorComparison (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p) :
    let := Tate.primeToFiniteAdeleAlgebraModule (X.pullbackOver b hb).abelian (Over.mk a.hom)
      hAway (X.pullbackOver b hb).rationalAction
    let := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk (a.comp b).hom)
      hAway X.rationalAction
    (X.pullbackOver b hb).AwayTate a ≃ₗ[A ⊗[ℚ] R] X.AwayTate (a.comp b) := by
  let X' := X.pullbackOver b hb
  let := Tate.primeToFiniteAdeleAlgebraModule X'.abelian (Over.mk a.hom) hAway X'.rationalAction
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk (a.comp b).hom)
    hAway X.rationalAction
  let f := X.awayTateComparison b hb a
  refine { f.toEquiv with map_add' := f.map_add, map_smul' := ?_ }
  intro d x
  rw [show (d • x : X'.AwayTate a) =
      Tate.primeToFiniteAdeleAlgebraAction X'.abelian (Over.mk a.hom) hAway X'.rationalAction d x
      from rfl, X.rationalAction_pullbackOver b hb]
  exact Tate.rationalBaseChange_primeToFiniteAdeleAlgebraAction b (Over.mk a.hom)
    X.abelian X.rationalAction hAway d x

/-- The pairing defining the compatible frames commutes with the Tate comparison. -/
theorem awayWeil_pullback (x y : (X.pullbackOver b hb).AwayTate a) :
    (X.pullbackOver b hb).awayWeil hAway compatibility a x y =
      X.awayWeil hAway compatibility (a.comp b)
        (X.awayTateComparison b hb a x) (X.awayTateComparison b hb a y) := by
  simp only [awayWeil, awayAdelicWeilAlongHom0BilinearMap_apply]
  exact X.dualWitness.rationalWeilAlongHomP_baseChange P b
    (X.dualWitness.pullback P b) (Over.mk a.hom) compatibility p X.polarization orders x y

variable {X b hb a}

/-- Pull a compatible frame back by the inverse of the actual Tate comparison. -/
def AwayFrame.pullbackOver (η : X.AwayFrame hAway compatibility (a.comp b)) :
    (X.pullbackOver b hb).AwayFrame hAway compatibility a := by
  let X' := X.pullbackOver b hb
  let := scalarExtensionAlgebraModule A A R
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk (a.comp b).hom)
    hAway X.rationalAction
  let := Tate.primeToFiniteAdeleAlgebraModule X'.abelian (Over.mk a.hom) hAway X'.rationalAction
  let := GroupScheme.Tate.primeToFiniteAdeleModule X'.abelian.toGrp (Over.mk a.hom) hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk a.hom).left, ⊤) hAway
  let f := X.awayTateComparison b hb a
  refine ⟨η.1.trans (X.awayTensorComparison b hb a hAway).symm, ?_⟩
  obtain ⟨e, he⟩ := η.2
  refine ⟨e, ?_⟩
  intro x y
  change X'.awayWeil hAway compatibility a (f.symm (η.1 x)) (f.symm (η.1 y)) = _
  rw [awayWeil_pullback, f.apply_symm_apply, f.apply_symm_apply]
  exact he x y

/-- The action of a path on a pulled-back Tate module is conjugate to that of its image. -/
theorem awayPath_pullback {a' : HarrisGeometricPoint T}
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers) :
    (X.pullbackOver b hb).awayPath γ ∘ (X.awayTateComparison b hb a).symm =
      (X.awayTateComparison b hb a').symm ∘
        X.awayPath (pathPushforward b (a.comp b).finiteFibers (a'.comp b).finiteFibers γ) := by
  funext x
  apply (X.awayTateComparison b hb a').injective
  simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
  have he := Tate.rationalBaseChange_transport b (a.comp b).finiteFibers (a'.comp b).finiteFibers
    torsionFiniteEtale X.abelian orders (awayIndex_isUnit s) (awayIndex_isUnit t) γ
    ((X.awayTateComparison b hb a).symm x)
  change _ = X.awayPath (pathPushforward b (a.comp b).finiteFibers (a'.comp b).finiteFibers γ)
    (X.awayTateComparison b hb a ((X.awayTateComparison b hb a).symm x)) at he
  rwa [LinearEquiv.apply_symm_apply] at he

/-- Pull a level back at each point via the image point and actual Tate comparison. -/
def AwayLevel.pullbackOver (b : T ⟶ S) (hb : b ≫ s = t)
    (η : X.AwayLevel hAway compatibility U) :
    (X.pullbackOver b hb).AwayLevel hAway compatibility U where
  orbit a := TameOrbit.postcomp (X.awayTateComparison b hb a).symm (η.orbit (a.comp b))
  represented a := by
    obtain ⟨e, he⟩ := η.represented (a.comp b)
    refine ⟨e.pullbackOver (hb := hb), ?_⟩
    rw [he, TameOrbit.postcomp_mk]
    rfl
  transport {a a'} γ := by
    rw [TameOrbit.postcomp_comp, awayPath_pullback, ← TameOrbit.postcomp_comp, η.transport]

/-- Restricting along the identity on the common geometric test spectrum transports the orbit
between equal structure morphisms. -/
theorem AwayLevel.orbit_testRestrict (η : X.AwayLevel hAway compatibility U)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] {v w : Spec (CommRingCat.of Ω) ⟶ S}
    (e : v = w) (f : Over.mk w ⟶ Over.mk v) (hf : f.left = 𝟙 _) :
    TameOrbit.postcomp (Tate.rationalTestRestrict X.abelian orders f) (η.orbit ⟨Ω, v⟩) =
      η.orbit ⟨Ω, w⟩ := by
  subst w
  have he : f = 𝟙 (Over.mk v) := Over.OverMorphism.ext hf
  have hr : Tate.rationalTestRestrict X.abelian orders (𝟙 (Over.mk v)) = LinearMap.id :=
    GroupScheme.Tate.rationalTestRestrict_id X.abelian.toGrp orders
  rw [he, hr]
  exact TameOrbit.postcomp_id _

/-- The rational Tate comparison is natural in localized abelian-scheme isomorphisms. -/
theorem PrimeToPIso.awayMap_pullback {Y : HarrisKottwitzPrimeLocalTuple Dat P s}
    (e : PrimeToPIso X Y) :
    (e.pullbackOver b hb).awayMap a ∘ (X.awayTateComparison b hb a).symm =
      (Y.awayTateComparison b hb a).symm ∘ e.awayMap (a.comp b) := by
  funext x
  apply (Y.awayTateComparison b hb a).injective
  simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
  have he := Tate.rationalBaseChange_homMap b (Over.mk a.hom) orders
    (homPToHom0 p X.abelian Y.abelian e.iso.hom) ((X.awayTateComparison b hb a).symm x)
  rw [← homPToHom0_baseChangeHomP] at he
  change _ = e.awayMap (a.comp b) (X.awayTateComparison b hb a
    ((X.awayTateComparison b hb a).symm x)) at he
  rwa [LinearEquiv.apply_symm_apply] at he

namespace WithAwayLevel

variable {x y : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U}

/-- Actual base change of the four entries of a leveled tuple. -/
def pullbackOver (b : T ⟶ S) (hb : b ≫ s = t)
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U) :
    WithAwayLevel (Dat := Dat) (P := P) (s := t) hAway compatibility U :=
  ⟨x.tuple.pullbackOver b hb, x.level.pullbackOver b hb⟩

/-- A localized isomorphism preserving level still does so after base change. -/
def Iso.pullbackOver (e : Iso x y) (b : T ⟶ S) (hb : b ≫ s = t) :
    Iso (x.pullbackOver b hb) (y.pullbackOver b hb) where
  tupleIso := e.tupleIso.pullbackOver b hb
  orbit_eq a := by
    change TameOrbit.postcomp ((e.tupleIso.pullbackOver b hb).awayMap a)
      (TameOrbit.postcomp (x.tuple.awayTateComparison b hb a).symm (x.level.orbit (a.comp b))) =
        TameOrbit.postcomp (y.tuple.awayTateComparison b hb a).symm (y.level.orbit (a.comp b))
    rw [TameOrbit.postcomp_comp, e.tupleIso.awayMap_pullback, ← TameOrbit.postcomp_comp, e.orbit_eq]

/-- Translating the source frame and pulling back the Tate module commute. -/
theorem pullbackOver_translate (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U)
    (f : U ⟶ W) (b : T ⟶ S) (hb : b ≫ s = t) :
    (x.translate f).pullbackOver b hb = (x.pullbackOver b hb).translate f := by
  rcases x with ⟨X, η⟩
  change WithAwayLevel.mk (X.pullbackOver b hb) ((η.translate f).pullbackOver b hb) =
    WithAwayLevel.mk (X.pullbackOver b hb) ((η.pullbackOver b hb).translate f)
  congr 1
  apply AwayLevel.ext_orbit
  intro a
  exact TameOrbit.postcomp_translate (X.awayTateComparison b hb a).symm f (η.orbit (a.comp b))

/-- The identity comparison for the integral tuple also preserves its away level. -/
def pullbackIdIso (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U) :
    Iso (x.pullbackOver (𝟙 S) (Category.id_comp s)) x where
  tupleIso := HarrisKottwitzPrimeLocalTuple.pullbackIdIso x.tuple
  orbit_eq a := by
    let X := x.tuple
    let h₁ := Category.id_comp s
    let f := X.awayTateComparison (𝟙 S) h₁ a
    let r := (Over.mapId S).inv.app (Over.mk a.hom)
    let k : X.AwayTate (a.comp (𝟙 S)) →ₗ[ℚ] X.AwayTate a :=
      Tate.rationalTestRestrict X.abelian orders r
    let e := HarrisKottwitzPrimeLocalTuple.pullbackIdIso X
    change TameOrbit.postcomp (e.awayMap a)
      (TameOrbit.postcomp f.symm (x.level.orbit (a.comp (𝟙 S)))) = x.level.orbit a
    have he : e.awayMap a ∘ f.symm = (k : X.AwayTate (a.comp (𝟙 S)) → X.AwayTate a) := by
      funext v
      have hh := GroupScheme.Tate.rationalBaseChange_id X.abelian.toGrp (Over.mk a.hom) orders
        (f.symm v)
      change k (f (f.symm v)) = Tate.rationalMap (Over.mk a.hom) orders
        (AbelianScheme.baseChangeIdIso X.abelian).hom (f.symm v) at hh
      change Tate.rationalHomMap (Over.mk a.hom) orders
        (homPToHom0 p _ _ (homToHomP p (AbelianScheme.baseChangeIdIso X.abelian).hom))
        (f.symm v) = k v
      rw [homPToHom0_homToHomP, homToHom0_apply, Tate.rationalHomMap_tmul, one_smul]
      rw [f.apply_symm_apply] at hh
      exact hh.symm
    rw [TameOrbit.postcomp_comp, he]
    exact x.level.orbit_testRestrict (Category.comp_id a.hom) r rfl

/-- The comparison from direct to successive pullback preserves the away orbit. -/
def pullbackCompIso [IsLocallyNoetherian B]
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U)
    (b : T ⟶ S) (c : B ⟶ T) (hb : b ≫ s = t) (hc : c ≫ t = u) :
    Iso (x.pullbackOver (c ≫ b)
      ((Category.assoc c b s).trans ((congrArg (fun q => c ≫ q) hb).trans hc)))
      ((x.pullbackOver b hb).pullbackOver c hc) where
  tupleIso := HarrisKottwitzPrimeLocalTuple.pullbackCompIso x.tuple b c hb hc
  orbit_eq a := by
    let X := x.tuple
    let hd := (Category.assoc c b s).trans ((congrArg (fun q => c ≫ q) hb).trans hc)
    let f := X.awayTateComparison (c ≫ b) hd a
    let g := X.awayTateComparison b hb (a.comp c)
    let j := (X.pullbackOver b hb).awayTateComparison c hc a
    let r := (Over.mapComp c b).inv.app (Over.mk a.hom)
    let k : X.AwayTate (a.comp (c ≫ b)) →ₗ[ℚ] X.AwayTate ((a.comp c).comp b) :=
      Tate.rationalTestRestrict X.abelian orders r
    let e := HarrisKottwitzPrimeLocalTuple.pullbackCompIso X b c hb hc
    change TameOrbit.postcomp (e.awayMap a)
      (TameOrbit.postcomp f.symm (x.level.orbit (a.comp (c ≫ b)))) =
        TameOrbit.postcomp j.symm
          (TameOrbit.postcomp g.symm (x.level.orbit ((a.comp c).comp b)))
    have he : e.awayMap a ∘ f.symm = j.symm ∘ g.symm ∘ k := by
      funext v
      apply j.injective
      apply g.injective
      simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
      let Ebc := AbelianScheme.baseChangeCompIso b c X.abelian
      let v' := f.symm v
      let v'' := Tate.rationalMap (Over.mk a.hom) orders Ebc.hom v'
      have hi := GroupScheme.Tate.rationalBaseChange_base_comp X.abelian.toGrp b c
        (Over.mk a.hom) orders v''
      change g (j v'') = k (f (Tate.rationalMap (Over.mk a.hom) orders Ebc.inv v'')) at hi
      have hc' : Tate.rationalMap (Over.mk a.hom) orders Ebc.inv v'' = v' := by
        change ((Tate.rationalMap (Over.mk a.hom) orders Ebc.inv).comp
          (Tate.rationalMap (Over.mk a.hom) orders Ebc.hom)) v' = _
        rw [← Tate.rationalMap_comp, Ebc.hom_inv_id, Tate.rationalMap_id]
        rfl
      rw [hc'] at hi
      change g (j (Tate.rationalHomMap (Over.mk a.hom) orders
        (homPToHom0 p _ _ (homToHomP p Ebc.hom)) v')) = k v
      rw [homPToHom0_homToHomP, homToHom0_apply, Tate.rationalHomMap_tmul, one_smul]
      exact hi.trans (congrArg k (f.apply_symm_apply v))
    rw [TameOrbit.postcomp_comp, he, ← TameOrbit.postcomp_comp (g.symm ∘ k) j.symm]
    rw [← TameOrbit.postcomp_comp k g.symm]
    have horbit : TameOrbit.postcomp k (x.level.orbit (a.comp (c ≫ b))) =
        x.level.orbit ((a.comp c).comp b) :=
      x.level.orbit_testRestrict (Category.assoc a.hom c b).symm r rfl
    rw [horbit]

end WithAwayLevel

/-- The category of locally Noetherian schemes over the prime-local base. -/
abbrev PrimeLocalBases (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :=
  ObjectProperty.FullSubcategory
    (fun Y : Over (Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))) =>
      IsLocallyNoetherian Y.left)

instance (Y : PrimeLocalBases K p) : IsLocallyNoetherian Y.obj.left :=
  Y.property

open Langlands.AlgebraicGeometry
  (componentι componentScheme componentMap componentMap_id componentMap_comp componentHomTo_ι_assoc)

namespace PrimeLocalBases

/-- The actual open component scheme with its restricted prime-local structure map. -/
abbrev component (X : PrimeLocalBases K p) (c : _root_.ConnectedComponents X.obj.left) :
    PrimeLocalBases K p :=
  ⟨Over.mk (componentι X.obj.left c ≫ X.obj.hom),
    inferInstanceAs (IsLocallyNoetherian (componentScheme X.obj.left c))⟩

instance componentLocallyNoetherian (X : PrimeLocalBases K p)
    (c : _root_.ConnectedComponents X.obj.left) :
    IsLocallyNoetherian (component X c).obj.left :=
  (component X c).property

instance componentConnected (X : PrimeLocalBases K p)
    (c : _root_.ConnectedComponents X.obj.left) :
    ConnectedSpace (component X c).obj.left :=
  Langlands.AlgebraicGeometry.componentSchemeConnected X.obj.left c

/-- Include the actual open component over the prime-local base. -/
def componentInclusion (X : PrimeLocalBases K p) (c : _root_.ConnectedComponents X.obj.left) :
    component X c ⟶ X :=
  ObjectProperty.homMk (Over.homMk (componentι X.obj.left c) rfl)

theorem componentMap_componentInclusion (X : PrimeLocalBases K p)
    (c : _root_.ConnectedComponents X.obj.left)
    (d : _root_.ConnectedComponents (component X c).obj.left) :
    componentMap (componentInclusion X c).hom.left d = c := by
  obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe d
  rw [Langlands.AlgebraicGeometry.componentMap_mk]
  exact x.2

/-- Restrict the given base morphism to a source component and its image component. -/
def componentHomTo {X Y : PrimeLocalBases K p} (f : Y ⟶ X)
    (c : _root_.ConnectedComponents Y.obj.left) (d : _root_.ConnectedComponents X.obj.left)
    (e : componentMap f.hom.left c = d) : component Y c ⟶ component X d :=
  ObjectProperty.homMk
    (Over.homMk (Langlands.AlgebraicGeometry.componentHomTo f.hom.left c d e) (by
      change Langlands.AlgebraicGeometry.componentHomTo f.hom.left c d e ≫
        (componentι X.obj.left d ≫ X.obj.hom) = componentι Y.obj.left c ≫ Y.obj.hom
      rw [componentHomTo_ι_assoc, Over.w]))

@[simp] theorem componentHomTo_id (X : PrimeLocalBases K p)
    (c : _root_.ConnectedComponents X.obj.left) :
    componentHomTo (𝟙 X) c c (componentMap_id X.obj.left c) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact Langlands.AlgebraicGeometry.componentHomTo_id c

theorem componentHomTo_comp {X Y Z : PrimeLocalBases K p} (f : Y ⟶ X) (g : Z ⟶ Y)
    (c : _root_.ConnectedComponents Z.obj.left) (d : _root_.ConnectedComponents Y.obj.left)
    (e : _root_.ConnectedComponents X.obj.left)
    (hcd : componentMap g.hom.left c = d) (hde : componentMap f.hom.left d = e) :
    componentHomTo g c d hcd ≫ componentHomTo f d e hde =
      componentHomTo (g ≫ f) c e
        ((componentMap_comp g.hom.left f.hom.left c).trans
          ((congrArg (componentMap f.hom.left) hcd).trans hde)) := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact Langlands.AlgebraicGeometry.componentHomTo_comp g.hom.left f.hom.left c d e hcd hde

theorem componentHomTo_componentInclusion (X : PrimeLocalBases K p)
    (c : _root_.ConnectedComponents X.obj.left)
    (d : _root_.ConnectedComponents (component X c).obj.left) :
    componentHomTo (componentInclusion X c) d c (componentMap_componentInclusion X c d) =
      componentInclusion (component X c) d := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  symm
  exact Langlands.AlgebraicGeometry.componentHomTo_unique
    (componentInclusion X c).hom.left d c (componentMap_componentInclusion X c d)
    (componentInclusion (component X c) d).hom.left rfl

end PrimeLocalBases

namespace WithAwayLevel

variable (Dat P hAway compatibility)

local notation "connectedTower" baseArg:arg => connectedClassTower (Dat := Dat) (P := P)
  (s := (baseArg : PrimeLocalBases K p).obj.hom) (hAway := hAway) (compatibility := compatibility)
local notation "tower" baseArg:arg => classTower (Dat := Dat) (P := P)
  (s := (baseArg : PrimeLocalBases K p).obj.hom) (hAway := hAway) (compatibility := compatibility)

/-- Pullback on a connected factor is natural in the tame level. -/
def connectedClassTowerPullback {X Y : PrimeLocalBases K p}
    [ConnectedSpace X.obj.left] [ConnectedSpace Y.obj.left] (f : Y ⟶ X) :
    connectedTower X ⟶ connectedTower Y where
  app U := TypeCat.ofHom (Quotient.map (pullbackOver f.hom.left (Over.w f.hom))
    (fun _ _ ⟨e⟩ => ⟨e.pullbackOver f.hom.left (Over.w f.hom)⟩))
  naturality U W k := by
    ext q
    induction q using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (pullbackOver_translate x k f.hom.left (Over.w f.hom))

local notation "connectedPull" => connectedClassTowerPullback Dat P hAway compatibility

@[simp] theorem connectedClassTowerPullback_id (X : PrimeLocalBases K p)
    [ConnectedSpace X.obj.left] :
    connectedPull (𝟙 X) = 𝟙 (connectedTower X) := by
  ext U q
  induction q using Quotient.inductionOn with
  | h x => exact Quotient.sound ⟨pullbackIdIso x⟩

theorem connectedClassTowerPullback_comp {X Y Z : PrimeLocalBases K p}
    [ConnectedSpace X.obj.left] [ConnectedSpace Y.obj.left] [ConnectedSpace Z.obj.left]
    (f : Y ⟶ X) (g : Z ⟶ Y) :
    connectedPull f ≫ connectedPull g = connectedPull (g ≫ f) := by
  ext U q
  induction q using Quotient.inductionOn with
  | h x => exact Quotient.sound ⟨(pullbackCompIso x f.hom.left g.hom.left
      (Over.w f.hom) (Over.w g.hom)).symm⟩

open PrimeLocalBases (component componentHomTo componentHomTo_id componentHomTo_comp)

/-- Pull back a family by selecting the image of each source component and using the
actual restricted scheme morphism on that factor. -/
def classTowerPullback {X Y : PrimeLocalBases K p} (f : Y ⟶ X) :
    tower X ⟶ tower Y where
  app U := TypeCat.ofHom (fun v c =>
    (connectedPull (componentHomTo f c (componentMap f.hom.left c) rfl)).app U
      (v (componentMap f.hom.left c)))
  naturality U W k := by
    ext v
    funext c
    exact (connectedPull (componentHomTo f c (componentMap f.hom.left c) rfl)).naturality_apply
      k (v (componentMap f.hom.left c))

local notation "pull" => classTowerPullback Dat P hAway compatibility

/-- The pullback formula at a specified image component. -/
theorem classTowerPullback_app_eq {X Y : PrimeLocalBases K p} (f : Y ⟶ X)
    (U : TameLevel D p) (v : (tower X).obj U)
    (c : _root_.ConnectedComponents Y.obj.left) (d : _root_.ConnectedComponents X.obj.left)
    (e : componentMap f.hom.left c = d) :
    (pull f).app U v c = (connectedPull (componentHomTo f c d e)).app U (v d) := by
  subst d
  rfl

/-- Pullback along a component inclusion projects to its factor, transported
along the inclusion of that connected scheme's sole component. -/
theorem classTowerPullback_componentInclusion (X : PrimeLocalBases K p)
    (U : TameLevel D p) (v : (tower X).obj U)
    (c : _root_.ConnectedComponents X.obj.left)
    (d : _root_.ConnectedComponents (component X c).obj.left) :
    letI := PrimeLocalBases.componentConnected (component X c) d
    (pull (PrimeLocalBases.componentInclusion X c)).app U v d =
      (connectedPull (PrimeLocalBases.componentInclusion (component X c) d)).app U (v c) := by
  dsimp only
  rw [classTowerPullback_app_eq Dat P hAway compatibility _ U v d c
    (PrimeLocalBases.componentMap_componentInclusion X c d),
    PrimeLocalBases.componentHomTo_componentInclusion]

@[simp] theorem classTowerPullback_id (X : PrimeLocalBases K p) :
    pull (𝟙 X) = 𝟙 (tower X) := by
  ext U v
  funext c
  change (pull (𝟙 X)).app U v c = v c
  rw [classTowerPullback_app_eq Dat P hAway compatibility (𝟙 X) U v c c
    (componentMap_id X.obj.left c)]
  rw [componentHomTo_id, connectedClassTowerPullback_id]
  rfl

theorem classTowerPullback_comp {X Y Z : PrimeLocalBases K p} (f : Y ⟶ X) (g : Z ⟶ Y) :
    pull f ≫ pull g = pull (g ≫ f) := by
  ext U v
  funext c
  let d := componentMap g.hom.left c
  let e := componentMap f.hom.left d
  have hcomp : componentMap (g ≫ f).hom.left c = e :=
    componentMap_comp g.hom.left f.hom.left c
  have k := connectedClassTowerPullback_comp Dat P hAway compatibility
    (componentHomTo f d e rfl) (componentHomTo g c d rfl)
  rw [componentHomTo_comp] at k
  calc
    (pull f ≫ pull g).app U v c =
        (connectedPull (componentHomTo f d e rfl) ≫
          connectedPull (componentHomTo g c d rfl)).app U (v e) := rfl
    _ = (connectedPull (componentHomTo (g ≫ f) c e hcomp)).app U (v e) :=
      congrArg (fun t : connectedTower (component X e) ⟶ connectedTower (component Z c) =>
        t.app U (v e)) k
    _ = (pull (g ≫ f)).app U v c :=
      (classTowerPullback_app_eq Dat P hAway compatibility (g ≫ f) U v c e hcomp).symm

/-- The integral PEL presheaf of componentwise quadruple classes with all tame level maps. -/
def classTowerPresheaf : (PrimeLocalBases K p)ᵒᵖ ⥤ (TameLevel D p ⥤ Type 1) where
  obj Y := tower Y.unop
  map f := pull f.unop
  map_id Y := classTowerPullback_id Dat P hAway compatibility Y.unop
  map_comp f g := (classTowerPullback_comp Dat P hAway compatibility f.unop g.unop).symm

end WithAwayLevel

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
