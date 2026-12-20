import Langlands.Endoscopy.Tempered.WeakAssembly
import Langlands.Endoscopy.Real.ArthurFinitePlace
import Langlands.Endoscopy.Real.CMQuadraticParity
import Langlands.Endoscopy.Real.FiniteLocalCancellation
import Langlands.Endoscopy.GlobalPacket.Unitary

/-! # Finite places for the two simple globalization constructions -/

noncomputable section
open scoped Classical NumberField
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization
open Langlands.Global Langlands.Automorphic NumberField Parameter Parameter.GlobalGL
  Parameter.LocalKind Real.RestrictedTrace Real.Unitary

universe i k u w t
variable {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
  {D : LocalData I W} {P : Setting.{k,u}}

open Real.ArthurPlace

/-- Local data for each ordinary block, with an optional exceptional index
at which a single diagonal entry may ramify. -/
structure OrdinaryAt {C : CuspidalData.{u}} (A : D.Simple C)
    {K : Type k} [Field K] [NumberField K] (v : Prime K) where
  Wv : Type t
  [group : Group Wv]
  [topology : TopologicalSpace Wv]
  ab : Wv →* (v.adicCompletion K)ˣ
  onto : Function.Surjective ab
  f : Components C nonarchimedean Wv
  entries : ∀ b : Block (LocalLabel nonarchimedean Wv),
    Fin b.m → Langlands.HarmonicAnalysis.Quasicharacter (v.adicCompletion K)
  diagonal : ∀ i, ∀ b ∈ localize f {A.entry i}, DiagonalBlock ab b (entries b)
  single : ∀ i, Sparse (expand entries (localize f {A.entry i}))
  exception : Option I
  outside : ∀ i, some i ≠ exception →
    ∀ χ ∈ expand entries (localize f {A.entry i}), ¬ Ramified χ

attribute [instance] OrdinaryAt.group OrdinaryAt.topology

/-- Both places are used at a split prime. `f` is the standard image
and `bare` removes the character of the ambient standard embedding. -/
structure UnitaryAt {C : CuspidalData.{u}} (A : D.Simple C)
    {E : Type k} [Field E] [NumberField E] (v : Prime E) (χ : HeckeCharacter E) where
  Wv : Type t
  [group : Group Wv]
  [topology : TopologicalSpace Wv]
  inertia : Subgroup Wv
  ab : Wv →* (v.adicCompletion E)ˣ
  onto : Function.Surjective ab
  f : Components C nonarchimedean Wv
  bare : Components C nonarchimedean Wv
  twist : ∀ i, ∃ r s : LRep nonarchimedean Wv (D.rank i),
    lClassOf r = f (D.rank i) (A.mu i) ∧ lClassOf s = bare (D.rank i) (A.mu i) ∧
    ∀ g, (r.val g).val = (χ.finiteComponent v (ab (weilProj nonarchimedean Wv g)) : ℂ) •
      (s.val g).val
  spherical : ∀ i, Real.UnramifiedFiniteImage (C := C) {A.entry i} inertia bare

attribute [instance] UnitaryAt.group UnitaryAt.topology

/-- Simple unitary embeddings, their parities and the field constraints. -/
structure CMData (P : Setting.{k,u}) (A : D.Simple P.C) (u₀ : Prime P.K) where
  complex : IsTotallyComplex P.E
  free : ∀ v : Prime P.K, v ≠ u₀ → Unramified P.K P.E v
  ambient : GlobalPacket.Unitary.Datum P.K P.E
  involution : ambient.conj = P.σ
  sign : ambient.parity D.N = if D.target then -1 else 1
  simple : I → GlobalPacket.Unitary.Datum P.K P.E
  same : ∀ i, (simple i).conj = P.σ
  parity : ∀ i, (simple i).parity (D.rank i) = if D.sign i then -1 else 1
  places : ∀ v : Prime P.K, v ≠ u₀ → ∀ w : Prime P.E, w.asIdeal.LiesOver v.asIdeal →
    UnitaryAt.{i,k,u,w,t} A w ambient.χ

/-- The number fields, actual cuspidal classes and local data supplied
before forming the sum. The prescribed local fields are taken in completion
coordinates. `w₀` is the unique prime above the distinguished place. -/
structure Places (P : Setting.{k,u}) (A : D.Simple P.C) [CompactSpace (AdeleQuotient P.E)] where
  real : IsTotallyReal P.K
  series : P.series = D.series
  degree : P.N = D.N
  u₀ : Prime P.K
  w₀ : Prime P.E
  above : w₀.asIdeal.LiesOver u₀.asIdeal
  unique : ∀ w : Prime P.E, w.asIdeal.LiesOver u₀.asIdeal → w = w₀
  ab : W →* (w₀.adicCompletion P.E)ˣ
  onto : Function.Surjective ab
  realize : ∀ n : ℕ+, P.C.Class n ↪ CuspidalOperatorRealization.IsoClass P.E (n.val - 1)
  fixed : ∀ i, ∃ μ : GlobalPacket.FixedClass P.σ.toRingEquiv (D.rank i),
    realize (D.rank i) (A.mu i) = μ.val
  omega : I → HeckeCharacter P.E
  central : ∀ i, ∃ r : CuspidalOperatorRealization P.E ((D.rank i).val - 1),
    r.isoClass = realize (D.rank i) (A.mu i) ∧ r.HasCentralCharacter (omega i)
  det : ∀ i g, (omega i).finiteComponent w₀ (ab g) =
    Matrix.GeneralLinearGroup.det (lWeil (D.rep i).val g)
  ordinary : D.series = .arthur → Module.finrank P.K P.E = 1 ∧ P.σ = 1
  quadratic : D.series = .arthur → ∀ i, omega i ^ 2 = 1
  alternating : D.series = .arthur → ∀ i, D.sign i = true → omega i = 1
  diagonal : D.series = .arthur → ∀ v : Prime P.K, v ≠ u₀ → OrdinaryAt.{i,k,u,w,t} A v
  unitary : D.series = .mok → CMData.{i,k,u,w,t} P A u₀

namespace Places
variable {A : D.Simple P.C} [CompactSpace (AdeleQuotient P.E)] (H : Places.{i,k,u,w,t} P A)

def determinant : HeckeCharacter P.E := ∏ i, H.omega i ^ D.mult i

/-- The finite-place conclusions for the assembled parameter. -/
structure FiniteTests : Prop where
  atU : ∀ g, H.determinant.finiteComponent H.w₀ (H.ab g) =
    ∏ i, Matrix.GeneralLinearGroup.det (lWeil (D.rep i).val g) ^ D.mult i
  ordinary : D.series = .arthur → H.determinant ^ 2 = 1
  symplectic : D.series = .arthur → D.target = true → H.determinant = 1
  arthur : ∀ h : D.series = .arthur, ∀ v : Prime P.K, ∀ hv : v ≠ H.u₀,
    let B := H.diagonal h v hv
    (∀ b ∈ localize B.f A.param, DiagonalBlock B.ab b (B.entries b)) ∧
    Sparse (expand B.entries (localize B.f (once (C := P.C) A.param)))
  mok : ∀ h : D.series = .mok, ∀ v : Prime P.K, ∀ hv : v ≠ H.u₀,
    Unramified P.K P.E v ∧ ∀ w : Prime P.E, ∀ hw : w.asIdeal.LiesOver v.asIdeal,
      let B := (H.unitary h).places v hv w hw
      Real.UnramifiedFiniteImage (C := P.C) A.param B.inertia B.bare

end Places

/-- Assembling the finite tests, allowing ramified ordinary blocks
and retaining all the primes above each unitary place. -/
def WeakPlacesStatement : Prop :=
  ∀ {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
    (D : LocalData I W) (P : Setting.{k,u}) [CompactSpace (AdeleQuotient P.E)]
    (A : D.Simple P.C) (H : Places.{i,k,u,w,t} P A), H.FiniteTests

end Langlands.Endoscopy.Tempered.WeakGlobalization
