import Langlands.Endoscopy.Parameter.GlobalGL
import Langlands.Endoscopy.Real.LocalFormProduct
import Langlands.Endoscopy.WhittakerTwist
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
import Mathlib.Algebra.BigOperators.Finprod

/-! # Restricted twisted trace comparison for a generic composite datum -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.RestrictedTrace

open NumberField IsDedekindDomain Parameter Parameter.GlobalGL

universe k u i j r s

/-- The two comparisons have different tests on the competing local data. -/
inductive Series
  | arthur
  | mok

/-- Standard dual groups at fixed degree, with both factors nonempty in the last case. -/
inductive Shape
  | orthogonal
  | symplectic
  | unitary
  | product (first second : ℕ+)

def Shape.Simple : Shape → Prop
  | .product _ _ => False
  | _ => True

/-- All multiplicities are allowed, including zero for every generator. -/
def Generated {C : CuspidalData.{u}} (seed t : FormalSum C.Class) : Prop :=
  ∀ b ∈ t, b ∈ seed

/-- The map from the component group to the parameter R-group. -/
structure ComponentMap where
  S : Type u
  [sGroup : CommGroup S]
  [sFinite : Finite S]
  R : Type u
  [rGroup : CommGroup R]
  [rFinite : Finite R]
  project : S →* R
  onto : Function.Surjective project

attribute [instance] ComponentMap.sGroup ComponentMap.rGroup ComponentMap.sFinite ComponentMap.rFinite

/-- Global and local quotients, localization and the Borel lift acting on the torus. -/
structure RDiagram (Place : Type k) where
  globalMap : ComponentMap.{u}
  localMap : Place → ComponentMap.{u}
  specialize : ∀ v, globalMap.S →* (localMap v).S
  T : Type u
  [torus : CommGroup T]
  act : globalMap.R →* MulAut T

/-- Regularity on the torus modulo the fixed centre, as in Arthur §4.2. -/
def RDiagram.Regular {Place : Type k} (D : RDiagram Place) (w : D.globalMap.R) : Prop :=
  {t : D.T | D.act w t = t}.Finite

def RDiagram.KernelTest {Place : Type k} (D : RDiagram Place) (v : Place) : Prop :=
  ∀ x : D.globalMap.S, (D.localMap v).project (D.specialize v x) = 1 →
    ¬ D.Regular (D.globalMap.project x)

/-- The local parameter fibre over a datum, including unbounded images.
`represents` compares the standard image to the direct sum of the localized blocks. -/
structure Fibre (L : Type u) where
  Param : Type u
  represents : Param → L → Prop
  bounded : Param → Prop
  centralizer : Param → Type u

def Fibre.Square {L : Type u} (H : Fibre L) (t : L) : Prop :=
  ∃ q, H.represents q t ∧ H.bounded q ∧ Finite (H.centralizer q)

def Fibre.Plus {L : Type u} (H : Fibre L) (t : L) : Prop := ∃ q, H.represents q t

/-- Data at fixed standard degree. `Lift` indexes pairs of a global elliptic datum
and a parameter in it, retaining the lift even for repeated summands. -/
structure Setting where
  K : Type k
  [fieldK : Field K]
  [numberK : NumberField K]
  E : Type k
  [fieldE : Field E]
  [numberE : NumberField E]
  [overK : Algebra K E]
  σ : E ≃ₐ[K] E
  square : σ * σ = 1
  series : Series
  N : ℕ
  C : CuspidalData.{u}
  W : Type u
  [weil : Group W]
  [space : TopologicalSpace W]
  component : InfinitePlace K → Components C .archimedean W
  Datum : Type u
  shape : Datum → Shape
  Local : InfinitePlace K → Type u
  localShape : ∀ v, Local v → Shape
  atPlace : ∀ v, Datum → Local v
  fibre : ∀ v, Local v → Fibre (FormalSum (LocalLabel .archimedean W))
  Lift : Type u
  datum : Lift → Datum
  standard : Lift → FormalSum C.Class
  selected : Lift → Prop
  stableDiscNonzero : Lift → Prop
  centralizer : Lift → Type u
  [centGroup : ∀ p, Group (centralizer p)]
  diagram : Lift → RDiagram.{k,u} (InfinitePlace K)
  chosen : Lift
  left : FormalSum C.Class
  right : FormalSum C.Class
  V : Finset (InfinitePlace K)

attribute [instance] Setting.fieldK Setting.numberK Setting.fieldE Setting.numberE Setting.overK
  Setting.weil Setting.space Setting.centGroup

namespace Setting

variable (P : Setting)

abbrev seed := P.standard P.chosen
abbrev group := P.datum P.chosen

def InFamily (p : P.Lift) : Prop :=
  Generated P.seed (P.standard p) ∧ degree (P.standard p) = P.N

def atInfinity (p : P.Lift) (v : InfinitePlace P.K) :=
  localize (P.component v) (P.standard p)

/-- Arthur's provisional subset (5.1.5), or Mok's sharp set (Remark 6.1.2). -/
def SimpleMember (p : P.Lift) : Prop :=
  P.InFamily p ∧ (P.standard p).card = 1 ∧ (P.shape (P.datum p)).Simple ∧
  match P.series with
  | .arthur => P.selected p
  | .mok => P.stableDiscNonzero p

/-- The comparison in (b) is of dual groups for Arthur and of data for Mok. -/
def Competes (p : P.Lift) (v : InfinitePlace P.K) (H : P.Local v) : Prop :=
  (P.localShape v H).Simple ∧
  match P.series with
  | .arthur => P.localShape v H ≠ P.shape (P.datum p)
  | .mok => H ≠ P.atPlace v (P.datum p)

def Excludes (p : P.Lift) (v : InfinitePlace P.K) : Prop :=
  ∀ H, P.Competes p v H → ¬ (P.fibre v H).Plus (P.atInfinity p v)

/-- The family tests in Arthur 5.4.1 and Mok 6.4.1, at the fixed degree. -/
structure ArchTests : Prop where
  nonempty : P.V.Nonempty
  nonsplit : P.series = .mok → ∀ v ∈ P.V, ∀ w : InfinitePlace P.E,
    w.comap (algebraMap P.K P.E) = v → w.IsComplex
  a : ∀ p, P.SimpleMember p → ∀ v ∈ P.V,
    (P.fibre v (P.atPlace v (P.datum p))).Square (P.atInfinity p v)
  b : ∀ p, P.InFamily p → Elliptic P.C (P.standard p) → (P.standard p).card ≠ 1 →
    ∃ v ∈ P.V, P.Excludes p v
  c : ∀ p, P.InFamily p → Finite (Subgroup.center (P.centralizer p)) →
    ¬ Elliptic P.C (P.standard p) → ∃ v ∈ P.V, (P.diagram p).KernelTest v

/-- Generic square-integrable lift for a product, with both strict decreases visible. -/
structure Membership : Prop where
  totallyReal : IsTotallyReal P.K
  degreeField : 1 < Module.finrank ℚ P.K
  extension : match P.series with
    | .arthur => Module.finrank P.K P.E = 1 ∧ P.σ = 1
    | .mok => Module.finrank P.K P.E = 2 ∧ P.σ ≠ 1 ∧ IsTotallyComplex P.E
  member : P.InFamily P.chosen
  generic : Generic P.seed
  square : Elliptic P.C P.seed
  composite : P.seed.card ≠ 1
  bound : ∀ b ∈ P.seed, b.degree < P.N
  decomposition : P.seed = P.left + P.right
  factors : ∃ m n : ℕ+, P.shape P.group = .product m n ∧
    degree P.left = m.val ∧ degree P.right = n.val ∧ m.val + n.val = P.N
  productRanks : ∀ H m n, P.shape H = .product m n → m.val < P.N ∧ n.val < P.N
  smallerLeft : degree P.left < P.N
  smallerRight : degree P.right < P.N
  realDiscrete : ∀ v, (P.fibre v (P.atPlace v P.group)).Square (P.atInfinity P.chosen v)
  provisional : P.series = .arthur → ∀ p, P.SimpleMember p → P.stableDiscNonzero p
  coverSimple : P.series = .arthur → ∀ t, Generated P.seed t → degree t = P.N →
    t.card = 1 → ∃ p, P.SimpleMember p ∧ P.standard p = t

end Setting

/-- Complex test spaces, including stable orbital-integral quotients. -/
structure Tests where
  X : Type u
  [add : AddCommGroup X]
  [module : Module ℂ X]
  [space : TopologicalSpace X]

attribute [instance] Tests.add Tests.module Tests.space

/-- The normalized twisted operator on the generic global GL realization.
The rational restriction fixes the signed inverse-transpose convention. -/
structure Twisted (P : Setting.{k,u}) (X : Tests.{u}) where
  G : Type u
  [group : Group G]
  rational : GeneralLinear P.N P.E →* G
  θ : G ≃* G
  pinned : ∀ g, θ (rational g) = rational (glTwist P.σ P.N P.square g)
  U : Subgroup G
  χ : U →* ℂˣ
  fixed : ∀ n : U, ∃ m : U, θ n = m.val ∧ χ m = χ n
  V : Tests.{u}
  π : Representation ℂ G V.X
  Ω : Whittaker.functionals U χ π
  W : WhittakerTwist θ π Ω
  traceWith : (V.X ≃ₗ[ℂ] V.X) → (X.X →ₗ[ℂ] ℂ)

attribute [instance] Twisted.group

/-- Artin convention of AGIKMS F.7 on the matching pairs. -/
structure Transfer (X Y : Tests.{u}) where
  Match : Type u
  epsilon : Match → ℂˣ
  Inew : Match → ℂˣ
  II : Match → ℂˣ
  III : Match → ℂˣ
  IV : Match → ℂˣ
  assemble : (Match → ℂˣ) → (X.X →ₗ[ℂ] Y.X)

def Transfer.artin {X Y : Tests.{u}} (T : Transfer X Y) : X.X →ₗ[ℂ] Y.X :=
  T.assemble fun a => T.epsilon a * (T.Inew a * T.III a)⁻¹ * T.II a * T.IV a

/-- A stable character and the discrete stable distribution on a factor. -/
structure Factor (P : Setting.{k,u}) (t : FormalSum P.C.Class) where
  tests : Tests.{u}
  character : tests.X →ₗ[ℂ] ℂ
  discrete : tests.X →ₗ[ℂ] ℂ
  weight : ℂ

/-- A competing term of the twisted stabilization. -/
structure Other (X : Tests.{u}) where
  tests : Tests.{u}
  transfer : Transfer X tests
  discrete : tests.X →ₗ[ℂ] ℂ
  coefficient : ℂ

/-- All distributions concern the chosen lift and its standard parameter.
The stable character and twisted character have separate definitions. -/
structure ComparisonData (P : Setting.{k,u}) where
  X : Tests.{u}
  Y : Tests.{u}
  rep : Twisted P X
  transfer : Transfer X Y
  stable : Y.X →ₗ[ℂ] ℂ
  left : Factor P P.left
  right : Factor P P.right
  exterior : left.tests.X →ₗ[ℂ] right.tests.X →ₗ[ℂ] Y.X
  invariantDisc : X.X →ₗ[ℂ] ℂ
  stableDisc : Y.X →ₗ[ℂ] ℂ
  other : {H : P.Datum // H ≠ P.group} → Other X
  spectralWeight : ℂ
  iota : ℂ

namespace ComparisonData

variable {P : Setting.{k,u}} (D : ComparisonData P)

def twisted : D.X.X →ₗ[ℂ] ℂ := D.rep.traceWith D.rep.W.op

def ProductLaw (B : D.Y.X →ₗ[ℂ] ℂ) : Prop :=
  ∀ l r, B (D.exterior l r) = D.left.character l * D.right.character r

/-- It suffices for the pure products to determine continuous linear forms. -/
structure StableModel : Prop where
  continuous : Continuous D.stable
  product : D.ProductLaw D.stable
  discContinuous : Continuous D.stableDisc
  determines : ∀ B C : D.Y.X →ₗ[ℂ] ℂ, Continuous B → Continuous C →
    (∀ l r, B (D.exterior l r) = C (D.exterior l r)) → B = C

/-- Stabilization and the separate spectral calculation, before any place is cancelled. -/
structure Expansion : Prop where
  stabilized : ∀ f, HasSum (fun H => (D.other H).coefficient *
    (D.other H).discrete ((D.other H).transfer.artin f))
    (D.invariantDisc f - D.iota * D.stableDisc (D.transfer.artin f))
  spectral : ∀ f, D.invariantDisc f = D.spectralWeight * D.twisted f
  nonzero : D.spectralWeight ≠ 0
  weights : D.spectralWeight = D.iota * (D.left.weight * D.right.weight)
  product : ∀ l r, D.stableDisc (D.exterior l r) = D.left.discrete l * D.right.discrete r

/-- Only factors of strictly smaller standard degree enter these inputs. -/
structure SmallerDegree : Prop where
  left : degree P.left < P.N → ∀ l, D.left.discrete l = D.left.weight * D.left.character l
  right : degree P.right < P.N → ∀ r, D.right.discrete r = D.right.weight * D.right.character r
  vanishing : ∀ (H : {H : P.Datum // H ≠ P.group}) m n, P.shape H.val = .product m n →
    m.val < P.N → n.val < P.N → (D.other H).discrete = 0

/-- Restrict the twisted tests only by vanishing of competing simple transfers. -/
def Isolates (f : D.X.X) : Prop :=
  ∀ H : {H : P.Datum // H ≠ P.group}, (P.shape H.val).Simple → (D.other H).transfer.artin f = 0

/-- The stable form is identified by the product property, without surjectivity
of transfer. The pullback assertion is restricted to isolating tests. -/
structure Comparison : Prop where
  separator : ∃ v ∈ P.V, P.Excludes P.chosen v
  product : D.ProductLaw D.stable
  continuous : Continuous D.stable
  unique : ∀ B : D.Y.X →ₗ[ℂ] ℂ, Continuous B → D.ProductLaw B → B = D.stable
  pullback : ∀ f, D.Isolates f → D.twisted f = D.stable (D.transfer.artin f)

end ComparisonData

/-- Conditional composite part of Arthur 5.4.2 / Mok 6.4.2 on isolating tests. -/
def RestrictedComparisonStatement : Prop :=
  ∀ (P : Setting.{k,u}) (D : ComparisonData P), P.Membership → P.ArchTests →
    D.StableModel → D.Expansion → D.SmallerDegree → D.Comparison

section Extraction

variable {P : Setting.{k,u}} {A : Type i} {S : Type j}

/-- Index every real place and retain a finite list of distinct finite places. -/
structure Places (P : Setting.{k,u}) (A : Type i) (S : Type j) where
  real : Option A ≃ InfinitePlace P.K
  retained : S ↪ HeightOneSpectrum (𝓞 P.K)
  unramified : HeightOneSpectrum (𝓞 P.K) → Prop

abbrev Places.Away (L : Places P A S) :=
  {v : HeightOneSpectrum (𝓞 P.K) // v ∉ Set.range L.retained}

/-- Pure real tests over the distinguished and auxiliary places. -/
structure RealTuple (F : LocalFormFamily.{r,s} A S) where
  x : F.distinguished.Test
  y : ∀ a, (F.auxiliary a).Test

abbrev FiniteTuple (F : LocalFormFamily.{r,s} A S) := ∀ t, (F.finite t).Test

variable {F : LocalFormFamily.{r,s} A S}

def RealTuple.twisted [Fintype A] (b : RealTuple F) : ℂ :=
  F.distinguished.twisted b.x * ∏ a, (F.auxiliary a).twisted (b.y a)

def RealTuple.stable [Fintype A] (b : RealTuple F) : ℂ :=
  F.distinguished.stable b.x * ∏ a, (F.auxiliary a).stable (b.y a)

/-- Tensor realization with one fixed spherical test at each omitted place.
The two volume factors compare global integration with the local product measures. -/
structure PureTests (D : ComparisonData P) (F : LocalFormFamily.{r,s} A S) where
  places : Places P A S
  away : places.Away → LocalFormPair.{s}
  unit : ∀ v, (away v).Test
  makeTwisted : RealTuple F → FiniteTuple F → ∀ h : (∀ v, (away v).Test),
    {v | h v ≠ unit v}.Finite → D.X.X
  makeStable : RealTuple F → FiniteTuple F → ∀ h : (∀ v, (away v).Test),
    {v | h v ≠ unit v}.Finite → D.Y.X
  tensorOp : D.rep.V.X ≃ₗ[ℂ] D.rep.V.X
  twistedVolume : ℝ
  stableVolume : ℝ

namespace PureTests

variable {D : ComparisonData P} (T : PureTests D F)

def twistedTest (b : RealTuple F) (z : FiniteTuple F) : D.X.X :=
  T.makeTwisted b z T.unit (by simp)

def stableTest (b : RealTuple F) (z : FiniteTuple F) : D.Y.X :=
  T.makeStable b z T.unit (by simp)

/-- No comparison at any of the retained places is assumed here. -/
structure Normalized : Prop where
  covers : ∀ v : T.places.Away, T.places.unramified v.val
  unitTwisted : ∀ v, (T.away v).twisted (T.unit v) = 1
  unitStable : ∀ v, (T.away v).stable (T.unit v) = 1
  measures : T.twistedVolume = 1 ∧ T.stableVolume = 1
  operator : D.rep.W.op = T.tensorOp

variable [Fintype A] [Fintype S]

/-- Two independent evaluations and compatibility of geometric transfer with tensors. -/
structure Factorization : Prop where
  transfer : ∀ b z, D.transfer.artin (T.twistedTest b z) = T.stableTest b z
  twisted : ∀ b z, D.rep.traceWith T.tensorOp (T.twistedTest b z) =
    (T.twistedVolume : ℂ) * b.twisted * (∏ t, (F.finite t).twisted (z t)) *
      ∏ᶠ v, (T.away v).twisted (T.unit v)
  stable : ∀ b z, D.stable (T.stableTest b z) =
    (T.stableVolume : ℂ) * b.stable * (∏ t, (F.finite t).stable (z t)) *
      ∏ᶠ v, (T.away v).stable (T.unit v)

/-- The separating-test input, with a nonzero twisted value only at infinity. -/
def Separation : Prop :=
  ∀ v ∈ P.V, P.Excludes P.chosen v →
    ∃ b : RealTuple F, b.twisted ≠ 0 ∧ ∀ z, D.Isolates (T.twistedTest b z)

end PureTests

/-- A consequence of real proportionality which forgets the multiplier. -/
def CrossRelation (L : LocalFormPair.{r}) : Prop :=
  ∀ x y : L.Test, L.twisted x * L.stable y = L.twisted y * L.stable x

/-- Extend from a separating real tuple to every tuple of available tests. -/
def ProductExtractionStatement : Prop :=
  ∀ {P : Setting.{k,u}} {A : Type i} {S : Type j} [Fintype A] [Fintype S]
    (D : ComparisonData P) (F : LocalFormFamily.{r,s} A S) (T : PureTests D F),
    D.Comparison → T.Normalized → T.Factorization → T.Separation →
    CrossRelation F.distinguished → (∀ a, CrossRelation (F.auxiliary a)) → F.ProductIdentity

end Extraction

-- Two real places and one retained finite place, with independent tests at all three.
example (compare : RestrictedComparisonStatement.{k,u})
    (extract : ProductExtractionStatement.{k,u,0,0,r,s})
    (P : Setting.{k,u}) (D : ComparisonData P)
    (d a : LocalFormPair.{r}) (q : LocalFormPair.{s})
    (T : PureTests D (degreeTwoFamily d a q))
    (hm : P.Membership) (hv : P.ArchTests) (hs : D.StableModel)
    (he : D.Expansion) (hi : D.SmallerDegree) (hn : T.Normalized)
    (hf : T.Factorization) (ht : T.Separation) (hd : CrossRelation d) (ha : CrossRelation a)
    (x : d.Test) (y : a.Test) (z : q.Test) :
    d.twisted x * a.twisted y * q.twisted z = d.stable x * a.stable y * q.stable z := by
  have hc := compare P D hm hv hs he hi
  have h := extract D (degreeTwoFamily d a q) T hc hn hf ht hd (fun _ => ha)
  simpa [degreeTwoFamily] using! h x (fun _ => y) (fun _ => z)

end Langlands.Endoscopy.Real.RestrictedTrace
