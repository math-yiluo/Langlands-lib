import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Endoscopy.Packet.ComponentInclusion
import Langlands.Endoscopy.Packet.InductionStatement
import Langlands.Representation.Induction.BinaryProductTensor
import Langlands.LinearAlgebra.FiniteRankTraceExact

/-! # Local intertwining relations on a common table of packets -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis
open scoped Classical

universe u v w i g r o a

/-- Coordinates for the specified parabolic and its Levi, including the smooth
normalizing character. `project` is inflation's group map. -/
structure ParabolicModel (G M : Type g) [Group G] [TopologicalSpace G]
    [Group M] [TopologicalSpace M] where
  P : Subgroup G
  closed : IsClosed (P : Set G)
  project : P →* M
  lift : M →* P
  section_eq : ∀ m, project (lift m) = m
  contProject : Continuous project
  contLift : Continuous lift
  half : Langlands.Induction.SmoothCharacter ℂ P

namespace ParabolicModel
variable {G M : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] (A : ParabolicModel G M)
    {V : Type r} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V)

abbrev ind := Langlands.Induction.normalizedSmoothInduced A.P A.half (π.comp A.project)

/-- A representative for the Weyl action in Levi coordinates. -/
structure Lift where
  rep : G
  act : M ≃ₜ* M
  acts : ∀ m, (A.lift (act m) : G) = rep * A.lift m * rep⁻¹

variable {A}

/-- The normalized map to the Weyl translate, and the single extension map
on the inducing space, including its pairing normalization. -/
structure Operator (w : A.Lift) where
  normalized : (A.ind π).IntertwiningMap (A.ind (π.comp w.act.symm.toMonoidHom))
  extension : Representation.Equiv (π.comp w.act.symm.toMonoidHom) π

variable {π}

def Operator.selfMap {w : A.Lift} (T : Operator π w) :
    (A.ind π).IntertwiningMap (A.ind π) :=
  let e : Representation.IntertwiningMap ((π.comp w.act.symm.toMonoidHom).comp A.project)
      (π.comp A.project) :=
    { toLinearMap := T.extension.toLinearEquiv.toLinearMap
      isIntertwining' p := T.extension.toIntertwiningMap.isIntertwining' (A.project p) }
  (Langlands.Induction.smoothInducedMap A.P (twistIntertwining A.half.toMonoidHom e)).comp T.normalized

end ParabolicModel

/-- Realize a finite list of representations as actual direct summands.
There is no inequivalence requirement. -/
structure Summands {G : Type g} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) {J : Type*} [Fintype J] {U : J → Type*}
    [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)] (τ : ∀ j, Representation ℂ G (U j)) where
  inc : ∀ j, (τ j).IntertwiningMap ρ
  proj : ∀ j, ρ.IntertwiningMap (τ j)
  retract : ∀ j y, proj j (inc j y) = y
  orthogonal : ∀ j k, j ≠ k → ∀ y, proj j (inc k y) = 0
  total : ∀ y, ∑ j, inc j (proj j y) = y

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- The block at index zero is the innermost GL factor. The last equivalence
places every occurrence of every good block in the target. -/
structure Presentation (x : Key K) where
  residual : Key K
  same : x.G.SameFamily residual.G
  t : ℕ
  gl : Fin t → B.C.Block
  selfDual : ∀ j, B.C.dualConj (gl j) = gl j
  balance : x.G.degree = residual.G.degree + 2 * (List.ofFn (fun j => B.C.dim (gl j))).sum
  boundary : residual.G = Index.splitEven 0 → ∀ h : 0 < t, B.C.dim (gl ⟨0,h⟩) ≠ 1
  empty : t = 0 → residual = x
  blocks : (B.P x).blocks = (B.P residual).blocks + Finset.univ.val.map gl +
    Finset.univ.val.map (B.C.dualConj ∘ gl)
  places : (B.P residual).I ⊕ ({j // B.C.goodType (B.P x).group (gl j)} × Bool) ≃ (B.P x).I
  keeps : ∀ k, (B.P x).block (places (.inl k)) = (B.P residual).block k
  inserts : ∀ j b, (B.P x).block (places (.inr (j,b))) = gl j.val

namespace Presentation
variable {B} {x : Key K} (p : B.Presentation x)

/-- The identity parabolic is included for every input. -/
def whole (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) : B.Presentation x where
  residual := x
  same := by cases x.G <;> simp [Index.SameFamily]
  t := 0
  gl := Fin.elim0
  selfDual := fun j => Fin.elim0 j
  balance := by simp
  boundary := by simp
  empty := fun _ => rfl
  blocks := by simp
  places := Equiv.sumEmpty _ _
  keeps := fun _ => rfl
  inserts := fun j => Fin.elim0 j.val

abbrev keep : (B.P p.residual).I ↪ (B.P x).I :=
  Function.Embedding.inl.trans p.places.toEmbedding

/-- Signed permutations preserve GL block classes. -/
structure Weyl where
  flip : Fin p.t → ZMod 2
  perm : Equiv.Perm (Fin p.t)
  preserves : ∀ j, p.gl (perm j) = p.gl j

/-- Representatives for the generators on pp. 29–30, before quotienting. -/
structure Word extends p.Weyl where
  s₀ : A (B.P p.residual).I

/-- The residual representative padded by zero, plus one generator per
flipped good block. Bad blocks and permutations contribute zero. -/
def component (u : p.Word) : A (B.P x).I :=
  BlockProjection.pad p.keep u.s₀ +
    ∑ j : {j // B.C.goodType (B.P x).group (p.gl j)},
      u.flip j.val • e (p.places (.inr (j,false)))

abbrev Class := (B.packet p.residual).Support
abbrev Counts := InductionData.{_,_,_,_,_,_,o} (B.packet p.residual) (B.packet x)

end Presentation

/-- The fixed GL representations attached to each block class. -/
structure GeneralLinear where
  group : ℕ → LocalGroup.{g}
  rep : ∀ b, LocalGroup.Irr.{g,r} (group (B.C.dim b))

namespace GeneralLinear
variable {B} (L : B.GeneralLinear) {x : Key K} (p : B.Presentation x)

abbrev Levi := (∀ j, (L.group (B.C.dim (p.gl j))).X) × (B.group p.residual).X

abbrev inducing (c : p.Class) :=
  Langlands.Induction.BinaryTensor.external
    (FiniteTensor.external fun j =>
      ((L.group (B.C.dim (p.gl j))).model (L.rep (p.gl j))).representation)
    ((B.group p.residual).model c.val).representation

end GeneralLinear

namespace Transfers
variable {B}

/-- Analytic inputs indexed by all presentations and all representatives.
There is no packet decomposition or intertwining relation among the fields. -/
structure Operators (D : Transfers.{u,v,w,i,g,r,o,a} B) where
  linear : B.GeneralLinear
  model : ∀ {x} (p : B.Presentation x), ParabolicModel (B.group x).X (linear.Levi p)
  lift : ∀ {x} (p : B.Presentation x), p.Weyl → (model p).Lift
  adm : ∀ {x} (p : B.Presentation x) (c : p.Class),
    IsAdmissible ((model p).ind (linear.inducing p c))
  normalized : ∀ {x} (p : B.Presentation x) (w : p.Weyl) (c : p.Class),
    ((model p).ind (linear.inducing p c)).IntertwiningMap
      ((model p).ind ((linear.inducing p c).comp (lift p w).act.symm.toMonoidHom))
  extension : ∀ {x} (p : B.Presentation x) (w : p.Weyl)
    (_ : (B.P p.residual).family.Full) (c : p.Class),
    Representation.Equiv ((linear.inducing p c).comp (lift p w).act.symm.toMonoidHom)
      (linear.inducing p c)

namespace Operators
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators)
    {x : Key K} (p : B.Presentation x)

abbrev ind (c : p.Class) := (R.model p).ind (R.linear.inducing p c)

def op (u : p.Word) (c : p.Class) :
    ParabolicModel.Operator (R.linear.inducing p c) (R.lift p u.toWeyl) where
  normalized := R.normalized p u.toWeyl c
  extension := R.extension p u.toWeyl
    ((B.P p.residual).family.centralRelations.mkQ u.s₀) c

abbrev selfMap (u : p.Word) (c : p.Class) := (R.op p u c).selfMap

/-- Normalized sum over residual **occurrences**, with the extension already
in `selfMap`. Distinct copies of a class use the very same operator. -/
def value (u : p.Word) (f : B.S.Test (B.P x).group) : ℂ :=
  (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
    ∑ j : (B.packet p.residual).Occ,
      let c := (B.packet p.residual).toSupport j
      BaseChange.twistedDistribution (B.group x).haar (R.ind p c) (R.adm p c)
        (R.selfMap p u c).toLinearMap f

/-- The two maps realize each marked irreducible summand in the
actual induction from the given class. -/
abbrev Splitting (N : p.Counts) :=
  ∀ c : p.Class, Summands (R.ind p c) (fun b : N.Summand c.val =>
    ((B.group x).model (N.label c.val b)).representation)

/-- The occurrence correspondence includes restriction of the pairing. -/
def Realizes (N : p.Counts) : Prop :=
  Nonempty (R.Splitting p N) ∧
    ∀ (j : N.Occ) s, B.sign x (N.matchOcc j) (BlockProjection.pad p.keep s) =
      B.sign p.residual j.1 s

def Compatible (x : Key K) : Prop :=
  ∀ p : B.Presentation x, ∃ N, R.Realizes p N

/-- The packet expression gives the distribution on all tests. On the
specified component the endoscopic comparison uses the fixed embedding
and every matching pair of factor tests. -/
def ALIR (x : Key K) : Prop :=
  R.Compatible x ∧ ∀ (p : B.Presentation x) (u : p.Word) (f : B.S.Test (B.P x).group),
    let s := p.component u + (B.P x).sArthur
    B.S.distribution (B.P x) (B.packet x) s f = R.value p u f ∧
      (B.S.Support (B.P x) s f →
        ∀ h, (D.E x s).Matches f h → (D.E x s).value h = R.value p u f)

/-- The scalar equation on every copy of a marked summand. -/
def Acts (N : p.Counts) : Prop :=
  ∀ (u : p.Word) (j : N.Occ),
    let c := (B.packet p.residual).toSupport j.1
    ∀ ι : ((B.group x).model (N.label c.val j.2)).representation.IntertwiningMap (R.ind p c),
      ∀ y, R.selfMap p u c (ι y) = B.sign x (N.matchOcc j) (p.component u) • ι y

def Scalar (x : Key K) : Prop :=
  ∀ p : B.Presentation x, ∃ N, R.Realizes p N ∧ R.Acts p N

def InductionFree (x : Key K) : Prop :=
  ∀ p : B.Presentation x, ∃ N, R.Realizes p N ∧ N.MultiplicityFree

def Disjoint (x : Key K) : Prop :=
  ∀ p : B.Presentation x, ∃ N, R.Realizes p N ∧ N.Disjoint

end Operators
end Transfers
end PacketTable
end Langlands.Endoscopy.Classification
