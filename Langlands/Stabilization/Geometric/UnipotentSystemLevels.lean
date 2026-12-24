import Langlands.Stabilization.Geometric.UnipotentSystemSources
import Langlands.Stabilization.Geometric.UnipotentToralImages
import Langlands.Stabilization.Geometric.UnipotentRationalLabels
import Langlands.Stabilization.Geometric.UnipotentProductRows
import Langlands.Stabilization.Geometric.UnipotentStableTensors

/-! # Enlargements in a simultaneous coefficient system -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientSystem.Resolved

open CoefficientCase

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {V S : Finset (Place F)} {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V}
    {C : CoefficientSystem.{u,v,w,r} F} (X : C.Resolved)

/-- Identify cases with Hecke systems, requiring the two trace expansions
only at sets containing a finite place. -/
structure HeckeRealization where
  H : ∀ {B}, B ∈ X.cases → HeckeSystem.{u,v,w,r} F B.V
  eq : ∀ {B} (hb : B ∈ X.cases), (H hb).toCase = B
  trace : ∀ {B} (hb : B ∈ X.cases) (q : FinitePlace F), Sum.inr q ∈ B.V →
    Nonempty ((H hb).C.AdmissibleTraceData (H hb).J)

namespace HeckeRealization

variable {X} (M : X.HeckeRealization)

def normalization (ha : A ∈ X.cases) (h : A.G.toMultipleGroup.IsQuasiSplit) :
    A.D.RegularNormalization := by
  have hn : (M.H ha).toCase.G.toMultipleGroup.IsQuasiSplit →
      (M.H ha).toCase.D.RegularNormalization := (M.H ha).normalization
  rw [M.eq ha] at hn
  exact hn h

def basis (ha : A ∈ X.cases) (h : A.G.toMultipleGroup.IsQuasiSplit) :
    A.D.RegularStableBasis := by
  have hb : (M.H ha).toCase.G.toMultipleGroup.IsQuasiSplit →
      (M.H ha).toCase.D.RegularStableBasis := (M.H ha).basis
  rw [M.eq ha] at hb
  exact hb h

include M in
theorem hasTrace {Y : A.Enlargement S} (hY : Y.atLevel ∈ X.cases)
    (q : FinitePlace F) (hq : Sum.inr q ∈ S) : Y.HasHeckeTrace :=
  ⟨M.H hY,M.eq hY,M.trace hY q hq⟩

end HeckeRealization

/-- Ordinary orbit and basis conditions on one enlargement. -/
structure ProductBasis (Y : A.Enlargement S) : Prop where
  member : Y.atLevel ∈ X.cases
  projects : ∀ μ k, Y.I.product μ k ∈ Y.D.Γell → μ ∈ A.D.Γell
  ordinary : Y.OrdinaryProducts
  independent : LinearIndependent ℂ Y.P.orbital
  span : Y.SpansOrbital
  regular : A.G.toMultipleGroup.IsQuasiSplit → Nonempty Y.RegularProducts

namespace ProductBasis

variable {X} {Y : A.Enlargement S} (P : X.ProductBasis Y)

include P in
theorem elliptic : Y.EllipticInputs := ⟨X.elliptic P.member,P.projects⟩

include P in
theorem laws (hr : TransferRowsStatement.{u}) (a : A.ζ.Part S) : Y.ProductLaws a :=
  P.ordinary.productLaws P.independent P.span hr a

include P in
theorem tensor (M : X.HeckeRealization) (ha : A ∈ X.cases) (hr : TransferRowsStatement.{u})
    (h : A.G.toMultipleGroup.IsQuasiSplit) : Y.StableTensor :=
  (P.regular h).some.stableTensor (M.normalization ha h) (M.normalization P.member h)
    P.ordinary P.independent hr

end ProductBasis

/-- Choices at the original set of places. -/
structure LeviData (A : CoefficientCase.{u,v,w,r} F) where
  L : OrbitalLevis A
  W : L.WeylOrders
  member : ∀ i, (L.levi i).M ∈ X.cases
  restriction : ∀ i, (L.levi i).RestrictionLaws
  support : ∀ i, (L.levi i).SemisimpleSupport
  quasiSplit : A.G.toMultipleGroup.IsQuasiSplit →
    ∀ i, (L.levi i).M.G.toMultipleGroup.IsQuasiSplit
  stable : A.G.toMultipleGroup.IsQuasiSplit →
    ∀ i f, f ∈ A.D.stablyNull → ∃ g ∈ (L.levi i).M.D.stablyNull, (L.levi i).constantTerm f g

variable {X}

/-- At the new set, take the weighted integrals and the ordinary
unipotent expansion indexed by the rational labels at the old set. -/
structure EnlargementData (L : X.LeviData A) (S : Finset (Place F)) where
  Y : L.L.Level S
  s : ∀ i, (Y.sub i).I.Stable → ℂ
  full : X.ProductBasis Y.full
  sub : ∀ i, X.ProductBasis (Y.sub i)
  expansion : ∀ (p : A.ζ.Part A.V), A.ζ.IsUnipotentPart A.V p →
    ∀ Q : Y.IdentityParts p, ∃ T : (⟨L.L,L.W,Y,Q,s⟩ : StableLevel A p S).TestData,
      Nonempty T.B.RationalIndexing

namespace EnlargementData

variable {L : X.LeviData A} (E : EnlargementData L S)
    (M : X.HeckeRealization) (ha : A ∈ X.cases)
    (hi : UnipotentInductionStatement.{u,v,w,r}) (hr : TransferRowsStatement.{u})
    (hJ : JordanLocalizationStatement.{u}) (hp : A.ζ.IsUnipotentPart A.V p)
    (q : FinitePlace F) (hq : Sum.inr q ∈ S)

def placeLevel : PlaceLevel L.L p S where
  identity := hp
  W := L.W
  X := E.Y
  s := E.s
  restriction := L.restriction
  support := L.support
  finite := by
    let Q := ((hi (A := A)).2.2 E.Y E.full.elliptic (fun i => (E.sub i).elliptic)
      L.support p hp).1.some
    obtain ⟨T,⟨R⟩⟩ := E.expansion p hp Q
    exact UnipotentRawExpansion.RationalIndexing.finite T.B R hJ
  elliptic := ⟨E.full.elliptic,fun i => (E.sub i).elliptic⟩
  products := ⟨fun a _ => E.full.laws hr a,fun i a _ => (E.sub i).laws hr a⟩
  tensor := fun h => ⟨E.full.tensor M ha hr h,
    fun i => (E.sub i).tensor M (L.member i) hr (L.quasiSplit h i)⟩
  stable := L.stable
  traces := ⟨M.hasTrace E.full.member q hq,fun i => M.hasTrace (E.sub i).member q hq⟩

theorem ordinary :
    Nonempty ((E.placeLevel M ha hi hr hJ hp q hq).level hi).TestData := by
  let R := (E.placeLevel M ha hi hr hJ hp q hq).level hi
  obtain ⟨T,_⟩ := E.expansion p hp R.Q
  exact ⟨T⟩

theorem atLevel : X.AtLevel ((E.placeLevel M ha hi hr hJ hp q hq).level hi) :=
  ⟨E.full.member,fun i => (E.sub i).member⟩

end EnlargementData

variable (X)

structure AtIdentity (V : Finset (Place F)) (A : CoefficientCase.{u,v,w,r} F)
    (p : A.ζ.Part A.V) : Prop where
  member : A ∈ X.cases
  places : A.V = V
  identity : A.ζ.IsUnipotentPart A.V p

/-- Local choices for each original case in the system. The exceptions
are specified separately for ambient groups, Levis and transfers. -/
structure PlaceData (V : Finset (Place F)) where
  hecke : X.HeckeRealization
  matching : ∀ {B}, B ∈ X.cases → B.V = V → B.C.proper.Matches
  toral : ∀ {B}, B ∈ X.cases → B.V = V → ∀ e, (B.C.proper.aux e).ToralImages
  levi : ∀ {B}, B ∈ X.cases → B.V = V → X.LeviData B
  exceptions : ∀ {B} (hb : B ∈ X.cases) (hv : B.V = V), PlaceExceptions (levi hb hv).L
  enlarge : ∀ {B} (hb : B ∈ X.cases) (hv : B.V = V) (q : FinitePlace F),
    q ∉ (exceptions hb hv).bad → EnlargementData (levi hb hv) (insert (Sum.inr q) V)

namespace PlaceData

variable {X} (D : X.PlaceData V) (hi : UnipotentInductionStatement.{u,v,w,r})
    (hr : TransferRowsStatement.{u}) (hJ : JordanLocalizationStatement.{u})

def aux (b : X.AtIdentity V A p) : A.IdentityAuxiliaries p :=
  (X.lowerFamilies b.member).identityAuxiliaries hi b.identity
    (fun e => (D.toral b.member b.places e).preservesIdentity)

def family : PlaceFamily.{u,v,w,r} F V where
  member := X.AtIdentity V
  places b := b.places
  L b := (D.levi b.member b.places).L
  H b := D.aux hi b
  down b e := ⟨X.auxiliary_mem b.member e,b.places,(D.aux hi b).unipotent e⟩
  exceptions b := D.exceptions b.member b.places
  atPlace b q h := (D.enlarge b.member b.places q h).placeLevel D.hecke b.member
    hi hr hJ b.identity q (Finset.mem_insert_self _ _)

variable (b : X.AtIdentity V A p) (q : FinitePlace F)
    (h : q ∉ (D.exceptions b.member b.places).bad)

theorem ordinary : Nonempty ((D.family hi hr hJ).level hi b q h).TestData :=
  (D.enlarge b.member b.places q h).ordinary D.hecke b.member hi hr hJ b.identity q
    (Finset.mem_insert_self _ _)

theorem atLevel : X.AtLevel ((D.family hi hr hJ).level hi b q h) :=
  (D.enlarge b.member b.places q h).atLevel D.hecke b.member hi hr hJ b.identity q
    (Finset.mem_insert_self _ _)

variable (k : ∀ e, q ∉ ((D.family hi hr hJ).exceptions ((D.family hi hr hJ).down b e)).bad)

theorem testLaws : (D.aux hi b).TestLaws ((D.family hi hr hJ).level hi b q h)
    (fun e => (D.family hi hr hJ).level hi ((D.family hi hr hJ).down b e) q (k e)) :=
  (D.family hi hr hJ).testLaws hi b q h k (D.matching b.member b.places)
    (fun e => (D.toral b.member b.places e).preservesIdentity)
    (fun e => D.hecke.normalization (X.auxiliary_mem b.member e) (A.C.proper.aux e).quasiSplit)
    (fun e => D.hecke.basis (X.auxiliary_mem b.member e) (A.C.proper.aux e).quasiSplit)

def sources : (D.aux hi b).Sources ((D.family hi hr hJ).level hi b q h)
    (fun e => (D.family hi hr hJ).level hi ((D.family hi hr hJ).down b e) q (k e)) where
  base := X.sources _ hi (D.atLevel hi hr hJ b q h)
  aux e := X.sources _ hi (D.atLevel hi hr hJ ((D.family hi hr hJ).down b e) q (k e))

theorem label_mem (hs : ∀ x, ((D.family hi hr hJ).level hi b q h).Q.StableSource x) (x) :
    (((D.sources hi hr hJ b q h k).base.label hs x).B ∈ X.cases) :=
  X.label_mem _ hi (D.atLevel hi hr hJ b q h) hs x

theorem flagLabel_mem (hs : ∀ x, ((D.family hi hr hJ).level hi b q h).Q.StableSource x)
    (hk : ∀ e x, ((D.family hi hr hJ).level hi ((D.family hi hr hJ).down b e) q (k e)).Q.StableSource x)
    (y) : ((D.sources hi hr hJ b q h k).flagLabel hs hk y).B ∈ X.cases := by
  rcases y with ⟨e,x⟩ | x
  · exact X.label_mem _ hi (D.atLevel hi hr hJ ((D.family hi hr hJ).down b e) q (k e))
      (hk e) x.val
  · exact D.label_mem hi hr hJ b q h k hs x.val.val

end PlaceData
end Langlands.Stabilization.Geometric.CoefficientSystem.Resolved
