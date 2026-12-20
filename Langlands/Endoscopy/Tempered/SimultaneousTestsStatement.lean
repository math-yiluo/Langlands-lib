import Langlands.Endoscopy.Tempered.RestrictedComparisonStatement
import Langlands.Endoscopy.Tempered.LeviProductTransferStatement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.BigOperators

/-! # Pure tests for the two restricted global distributions -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
universe x c g v f h s a w y k r d b e
namespace Simultaneous
open MeasureTheory TraceFormula

attribute [local instance] quotientMeasurable quotientBorel


/-- Global normalizer and semisimple lifts. `X` may be a subset of the components. -/
structure Lifts (X : Type x) where
  C : Type c
  component : X ↪ C
  N : Type c
  S : Type c
  fromN : N → C
  fromS : S → C
  u : X → N
  s : X → S
  operatorClass : ∀ i, fromN (u i) = component i
  stableClass : ∀ i, fromS (s i) = component i

variable {X : Type x} {L : Lifts.{x,c} X}

/-- Localization on the two lifts and the component group. -/
structure Localization (L : Lifts.{x,c} X) where
  C : Type c
  N : Type c
  S : Type c
  component : L.C → C
  normalizer : L.N → N
  semisimple : L.S → S
  fromN : N → C
  fromS : S → C
  operatorSquare : ∀ n, fromN (normalizer n) = component (L.fromN n)
  stableSquare : ∀ s, fromS (semisimple s) = component (L.fromS s)

/-- The allowed test space with its realization, Haar measure and required outer symmetries. -/
structure Space (F : Type f) where
  G : Type g
  [group : Group G]
  [topology : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [hausdorff : T2Space G]
  [locallyCompact : LocallyCompactSpace G]
  [measurable : MeasurableSpace G]
  [borel : BorelSpace G]
  μ : Measure G
  [haar : μ.IsHaarMeasure]
  outer : Set (MulAut G)
  eval : F → G → ℂ
  continuous : ∀ f, Continuous (eval f)
  compact : ∀ f, HasCompactSupport (eval f)
  invariant : ∀ f ω, ω ∈ outer → ∀ y, eval f (ω y) = eval f y

attribute [instance] Space.group Space.topology Space.topGroup Space.hausdorff
  Space.locallyCompact Space.measurable Space.borel Space.haar

variable {F : Type f}

/-- A volume-one basic function, including the choice of compact subgroup. -/
def Space.Basic (H : Space F) (f : F) : Prop :=
  ∃ K : Subgroup H.G, IsCompact (K : Set H.G) ∧ IsOpen (K : Set H.G) ∧
    H.μ K = 1 ∧ H.eval f = (K : Set H.G).indicator (fun _ => 1)

/-- One weighted orbital sum with compatible centralizer and quotient measures. -/
structure Orbits (H : Space F) where
  n : ℕ
  point : Fin n → H.G
  weight : Fin n → ℂ
  measure : ∀ i, LeviOrbitMeasure H.μ (MonoidHom.id H.G) (point i)
  integrable : ∀ f i, Integrable (twistedOrbitFunction (MonoidHom.id H.G) (point i)
    (H.eval f)) (measure i).quotient

def Orbits.value {H : Space F} (O : Orbits H) (f : F) : ℂ :=
  ∑ i, O.weight i * orbitalIntegral (O.point i) (O.measure i).quotient (H.eval f)

/-- At a semisimple lift, the two orbital families and an independent stable form. -/
structure Transfer (H : Space.{g,f} F) where
  Y : Type h
  target : Space.{g,h} Y
  Regular : Type g
  transfer : Regular → Orbits H
  stable : Regular → Orbits target
  distribution : Measure target.G → (target.G → ℂ) → ℂ
  descends : ∀ p q, (∀ γ, (stable γ).value p = (stable γ).value q) →
    distribution target.μ (target.eval p) = distribution target.μ (target.eval q)

namespace Transfer
variable {H : Space F} (T : Transfer H)

def Matches (f : F) (p : T.Y) : Prop := ∀ γ, (T.transfer γ).value f = (T.stable γ).value p

def value (p : T.Y) : ℂ := T.distribution T.target.μ (T.target.eval p)

end Transfer

/-- On the sum of packet occurrences, `R` includes the normalized
self-intertwiner and the extended packet weights. A finite trace space for
`R ∘ action f` and the matrix coefficient integrals on it are supplied. -/
structure Model (H : Space.{g,f} F) where
  V : Type v
  [add : AddCommGroup V]
  [module : Module ℂ V]
  π : Representation ℂ H.G V
  R : Module.End ℂ V
  commutes : ∀ y, R.comp (π y) = (π y).comp R
  action : F → Module.End ℂ V
  size : F → ℕ
  basis : ∀ f, Fin (size f) → V
  dual : ∀ f, Fin (size f) → V →ₗ[ℂ] ℂ
  coordinates : ∀ f i j, dual f i (basis f j) = if i = j then 1 else 0
  image : ∀ f z, R (action f z) = ∑ i, dual f i (R (action f z)) • basis f i
  integrable : ∀ f i z, Integrable (fun y => H.eval f y * dual f i (R (π y z))) H.μ
  integrated : ∀ f i z, dual f i (R (action f z)) =
    ∫ y, H.eval f y * dual f i (R (π y z)) ∂H.μ

attribute [instance] Model.add Model.module

structure Block where
  n : ℕ
  matrix : Matrix (Fin n) (Fin n) ℂ

def Model.block {H : Space F} (M : Model H) (f : F) : Block where
  n := M.size f
  matrix := Matrix.of fun i j => ∫ y, H.eval f y * M.dual f i (M.R (M.π y (M.basis f j))) ∂H.μ

/-- Matrix of the external tensor product on the finite trace spaces. -/
def tensor {I : Type*} [Fintype I] (B : I → Block) :
    Matrix (∀ i, Fin (B i).n) (∀ i, Fin (B i).n) ℂ :=
  Matrix.of fun k l => ∏ i, (B i).matrix (k i) (l i)

/-- Local data at one place, for all the components of the same globalization. -/
structure Place (L : Lifts.{x,c} X) (F : Type f) where
  loc : Localization.{x,c} L
  space : Space.{g,f} F
  operator : loc.N → Model.{g,v,f} space
  endoscopy : loc.S → Transfer.{g,f,h} space

namespace Place
variable (P : Place L F)

def block (i : X) (f : F) : Block := (P.operator (P.loc.normalizer (L.u i))).block f

abbrev target (i : X) := P.endoscopy (P.loc.semisimple (L.s i))

def pair (i : X) : LocalPair F where
  target := (P.target i).Y
  matchesTest := (P.target i).Matches
  op f := (P.block i f).matrix.trace
  stable := (P.target i).value

/-- Local transfer on the actual allowed source and target spaces. -/
def HasTransfer : Prop := ∀ i f, ∃ p, (P.target i).Matches f p

/-- Local comparison, only at places where it is independently available. -/
def Compares : Prop := ∀ i f p, (P.target i).Matches f p →
  (P.target i).value p = (P.block i f).matrix.trace

end Place

/-- Split the places into the distinguished place, retained finite places `S`,
archimedean places `A` and remaining finite places `W`. -/
structure Family (L : Lifts.{x,c} X) (F : Type f) where
  distinguished : Place.{x,c,g,v,f,h} L F
  S : Type s
  [finite : Fintype S]
  auxTest : S → Type y
  aux : ∀ v, Place.{x,c,g,v,y,k} L (auxTest v)
  A : Type a
  [archFinite : Fintype A]
  archTest : A → Type r
  arch : ∀ v, Place.{x,c,g,v,r,d} L (archTest v)
  W : Type w
  awayTest : W → Type b
  away : ∀ v, Place.{x,c,g,v,b,e} L (awayTest v)
  basic : ∀ v, awayTest v
  partner : ∀ v i, ((away v).target i).Y

attribute [instance] Family.finite Family.archFinite

namespace Family
variable (D : Family L F)

/-- Existence and comparison are required on different sets of tests. Only
one matching pair is prescribed at each omitted finite place and component. -/
structure Inputs : Prop where
  transfer : D.distinguished.HasTransfer
  transferAux : ∀ v, (D.aux v).HasTransfer
  transferArch : ∀ v, (D.arch v).HasTransfer
  compareArch : ∀ v, (D.arch v).Compares
  basic : ∀ v, (D.away v).space.Basic (D.basic v)
  partner : ∀ v i, ((D.away v).target i).target.Basic (D.partner v i)
  fundamental : ∀ v i, ((D.away v).target i).Matches (D.basic v) (D.partner v i)
  unitOp : ∀ v i, ((D.away v).block i (D.basic v)).matrix.trace = 1
  unitStable : ∀ v i, ((D.away v).target i).value (D.partner v i) = 1

structure Source where
  f : F
  p : ∀ v, D.auxTest v
  t : ∀ v, D.archTest v
  away : ∀ v, D.awayTest v

structure Target (i : X) where
  g : (D.distinguished.target i).Y
  q : ∀ v, ((D.aux v).target i).Y
  h : ∀ v, ((D.arch v).target i).Y
  away : ∀ v, ((D.away v).target i).Y

/-- All transfers use the same source tuple, including at infinity. -/
structure Matches (i : X) (m : D.Source) (n : D.Target i) : Prop where
  distinguished : (D.distinguished.target i).Matches m.f n.g
  aux : ∀ v, ((D.aux v).target i).Matches (m.p v) (n.q v)
  arch : ∀ v, ((D.arch v).target i).Matches (m.t v) (n.h v)
  away : ∀ v, ((D.away v).target i).Matches (m.away v) (n.away v)

/-- An exceptional set is part of the presentation of a pure adelic test. -/
structure Test where
  src : D.Source
  tgt : ∀ i, D.Target i
  matchAt : ∀ i, D.Matches i src (tgt i)
  extra : Finset D.W
  offSource : ∀ v, v ∉ extra → src.away v = D.basic v
  offTarget : ∀ v, v ∉ extra → ∀ i, (tgt i).away v = D.partner v i

/-- The finite tensor matrix at level `T` uses just the source. -/
def blocks (i : X) (m : D.Source) (T : Finset D.W) : ((Option D.S ⊕ D.A) ⊕ ↥T) → Block
  | .inl (.inl none) => D.distinguished.block i m.f
  | .inl (.inl (some v)) => (D.aux v).block i (m.p v)
  | .inl (.inr v) => (D.arch v).block i (m.t v)
  | .inr v => (D.away v.val).block i (m.away v.val)

def operator (i : X) (m : D.Source) (T : Finset D.W) : ℂ :=
  (tensor (D.blocks i m T)).trace

/-- The stable tensor functional at level `T` uses just the endoscopic tuple. -/
def values (i : X) (n : D.Target i) (T : Finset D.W) : ((Option D.S ⊕ D.A) ⊕ ↥T) → ℂ
  | .inl (.inl none) => (D.distinguished.target i).value n.g
  | .inl (.inl (some v)) => ((D.aux v).target i).value (n.q v)
  | .inl (.inr v) => ((D.arch v).target i).value (n.h v)
  | .inr v => ((D.away v.val).target i).value (n.away v.val)

def endoscopic (i : X) (n : D.Target i) (T : Finset D.W) : ℂ :=
  ∏ v, D.values i n T v

def atInfinity (i : X) (t : ∀ v, D.archTest v) : ℂ :=
  ∏ v, ((D.arch v).block i (t v)).matrix.trace

def comparison : RestrictedComparison X F where
  distinguished := D.distinguished.pair
  S := D.S
  tests := D.auxTest
  auxiliary v := (D.aux v).pair
  archTests := ∀ v, D.archTest v
  arch := D.atInfinity
  Z := D.Test
  operatorTerm i z := D.operator i z.src z.extra
  endoscopicTerm i z := D.endoscopic i (z.tgt i) z.extra

/-- Compute the two products independently, even on variations at the extra places. -/
def Products : Prop :=
  (∀ i m T, D.operator i m T = (D.distinguished.pair i).op m.f *
    (∏ v, ((D.aux v).pair i).op (m.p v)) * D.atInfinity i m.t *
    ∏ v ∈ T, ((D.away v).pair i).op (m.away v)) ∧
  (∀ i n T, D.endoscopic i n T = (D.distinguished.pair i).stable n.g *
    (∏ v, ((D.aux v).pair i).stable (n.q v)) *
    (∏ v, ((D.arch v).pair i).stable (n.h v)) *
    ∏ v ∈ T, ((D.away v).pair i).stable (n.away v))

/-- Changing presentations or replacing the transfers on a fixed source. -/
def Compatible : Prop :=
  (∀ (z : D.Test) i T, z.extra ⊆ T →
    D.operator i z.src T = D.operator i z.src z.extra ∧
    D.endoscopic i (z.tgt i) T = D.endoscopic i (z.tgt i) z.extra) ∧
  ∀ z z' : D.Test, z.src = z'.src → ∀ i,
    D.comparison.operatorTerm i z = D.comparison.operatorTerm i z' ∧
    D.comparison.endoscopicTerm i z = D.comparison.endoscopicTerm i z'

/-- Realize the specified tests themselves, including the chosen finite transfers. -/
def Realizes : Prop :=
  ∀ (f : F) (g : ∀ i, (D.distinguished.target i).Y),
    (∀ i, (D.distinguished.target i).Matches f (g i)) →
    ∀ (p : ∀ v, D.auxTest v) (q : ∀ v i, ((D.aux v).target i).Y),
    (∀ v i, ((D.aux v).target i).Matches (p v) (q v i)) →
    ∀ t : ∀ v, D.archTest v, ∃ z : D.Test,
      z.src.f = f ∧ z.src.p = p ∧ z.src.t = t ∧ z.extra = ∅ ∧
      ∀ i, (z.tgt i).g = g i ∧ (z.tgt i).q = fun v => q v i

/-- After isolating one component, any subset of the retained places with
local comparison and detection can be given a common nonzero factor. -/
def Removable : Prop :=
  ∀ (i : X) (B : Finset D.S),
    (∀ v ∈ B, ∃ p, ((D.aux v).pair i).op p ≠ 0) →
    (∀ v ∈ B, ∀ p q, ((D.aux v).target i).Matches p q →
      ((D.aux v).pair i).stable q = ((D.aux v).pair i).op p) →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (f : F) g, (D.distinguished.target i).Matches f g →
      ∀ (p : ∀ v, D.auxTest v) (q : ∀ v, ((D.aux v).target i).Y),
      (∀ v ∉ B, ((D.aux v).target i).Matches (p v) (q v)) →
      ∀ t : ∀ v, D.archTest v, ∃ z : D.Test,
        D.comparison.operatorTerm i z = (D.distinguished.pair i).op f *
          (∏ v ∈ Bᶜ, ((D.aux v).pair i).op (p v)) * D.atInfinity i t * c ∧
        D.comparison.endoscopicTerm i z = (D.distinguished.pair i).stable g *
          (∏ v ∈ Bᶜ, ((D.aux v).pair i).stable (q v)) * D.atInfinity i t * c

end Family
end Simultaneous

open Simultaneous

/-- Pure test construction for any actual range of the restricted comparison. -/
def SimultaneousTestsStatement : Prop :=
  ∀ {X : Type x} {L : Lifts.{x,c} X} {F : Type f}
    (D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} L F),
    D.Inputs → D.Products ∧ D.Compatible ∧ D.Realizes ∧ D.Removable ∧
      D.comparison.Factors ∧ D.comparison.Transfers

/-- Check that the constructed comparison supplies exactly the two pure-test
hypotheses in the extraction of the weak scalar. -/
example (h : SimultaneousTestsStatement.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e})
    (extract : RestrictedComparisonStatement.{x,f,h,s,y,k,max a r,max x f h s y k a r d w b e})
    {X : Type x} [Fintype X] {L : Lifts.{x,c} X} {F : Type f}
    (D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} L F)
    (H : D.Inputs) (sum : D.comparison.Summed) (ind : LinearIndependent ℂ D.atInfinity)
    (i : X) (aux : ∀ v, ∃ p, ((D.aux v).pair i).op p ≠ 0)
    (det : ∃ f, (D.distinguished.pair i).op f ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f p, (D.distinguished.target i).Matches f p →
      (D.distinguished.pair i).stable p = c * (D.distinguished.pair i).op f := by
  obtain ⟨_, _, _, _, hf, ht⟩ := h D H
  exact extract D.comparison sum hf ht ind i aux det

end Langlands.Endoscopy.Tempered
