import Langlands.Endoscopy.CoTempered.MixedSign
import Langlands.Endoscopy.CoTempered.MixedSigned
import Langlands.Endoscopy.CoTempered.StarRealization
import Langlands.Endoscopy.Classification.LocalPlane
import Langlands.Endoscopy.TwistedAubert.GLTerminal
import Langlands.Endoscopy.LClassNormalization
import Langlands.Endoscopy.GLNormalization
import Langlands.LocalFactor.CommonClosureIntermediateWeil
import Langlands.Endoscopy.WhittakerTwist
import Langlands.Endoscopy.TwistedGL.LanglandsProjection

/-! # The GL row of a packet key on `GL_N(E)` -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter _root_.Topology
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u t v w i g r o a l g₀ u₀ v₀ w₀

namespace MixedOperators

section Seam
variable {G : Type g₀} [Group G] {U : Type u₀} [AddCommGroup U] [Module ℂ U]
  {V : Type v₀} [AddCommGroup V] [Module ℂ V] {W : Type w₀} [AddCommGroup W] [Module ℂ W]
  {δ : Representation ℂ G U} {I : Representation ℂ G V} {π : Representation ℂ G W}

/-- The induction side of the comparison: holomorphic families on the middle term and
on the diagonal submodule whose values at `0` induce `A` on the quotient and equal `S`,
related near `0` by the scalar factors `a` and `b`. -/
structure Normalized (E : MixedTransition.Extension δ I π) (θ : G ≃* G) (a b : ℂ → ℂ)
    (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W) where
  middle : ℂ → Module.End ℂ V
  diagonal : ℂ → Module.End ℂ U
  reg : MixedTransition.Regular middle
  regSub : MixedTransition.Regular diagonal
  normalized : ∀ g x, middle 0 (I g x) = I (θ g) (middle 0 x)
  onQuot : ∀ x, E.q (middle 0 x) = A (E.q x)
  onDiag : diagonal 0 = S.toLinearMap
  natural : ∀ x, ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z • middle z (E.j x) = b z • E.j (diagonal z x)

/-- The two sides assemble to the comparison of the diagonal transition. -/
def assemble {E : MixedTransition.Extension δ I π} {θ : G ≃* G} {r β : ℂ} {a b : ℂ → ℂ}
    {S : U ≃ₗ[ℂ] U} {A : W ≃ₗ[ℂ] W} (s : Signed E θ r β S A) (n : Normalized E θ a b S A) :
    MixedTransition.Comparison E θ r β a b where
  S := S
  A := A
  signed := s.signed
  twists := s.twists
  twistsSub := s.twistsSub
  sub := s.sub
  quot := s.quot
  middle := n.middle
  diagonal := n.diagonal
  reg := n.reg
  regSub := n.regSub
  normalized := n.normalized
  onQuot := n.onQuot
  onDiag := n.onDiag
  natural := n.natural

end Seam

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- A smooth representation of `GL_N(E)` with an operator is the GL row of the key `x`:
a topological group isomorphism carrying the pinned twist of `σ` to the row twist, and
a module isomorphism carrying the action and the operator to the row action and extension. -/
structure Row (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1) {N : ℕ}
    (V : MixedSign.Space.{u,l} F E N) (op : V ≃ₗ[ℂ] V)
    {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,w,i,g,r,o} K} {x : Key K}
    (R : PacketTable.PrincipalData.{t,v,w,i,g,r,o,a} B x) where
  group : letI := (fieldData F E).topology
    Langlands.GeneralLinear N E.field ≃ₜ* R.glGroup.X
  twist : ∀ g, group (glTwist σ N hσ g) = R.twist (group g)
  model : V ≃ₗ[ℂ] R.glGroup.model R.rep
  equivariant : letI := (fieldData F E).topology
    ∀ g v, model (V.representation g v) =
    (R.glGroup.model R.rep).representation (group g) (model v)
  extension : ∀ v, model (op v) = R.extension (model v)

/-- The A-parameter of the key `x` is the direct sum of the family `X`: through a
transport of Weil groups lying over `base`, a representative of `x.ψ` has at every
point the sum of the traces of the members of `X`. -/
structure Parameter {n : ℕ} {d : Fin n → ℕ}
    (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    (base : V ≃ₜ* localWeilGroup F) (x : Key K) where
  move : x.G.Weil ≃ₜ* ↥(weilSubgroup F E)
  agrees : ∀ w, (move w).val = base (ground x.G w)
  rep : ARep nonarchimedean x.G.Weil x.G.degree
  rep_class : aClassOf rep = x.ψ.val
  trace : ∀ w b c, Matrix.trace (rep.val ((w, b), c)).val =
    ∑ j, Matrix.trace ((X j).val ((move w, b), c)).val

/-- The block `A` has the shape `φ₀ ⊠ S₂` of AGIKMS Proposition 4.5.2: `φ₀` is a nonzero
irreducible representation of `W_E × SL₂(ℂ)`, trivial on the Arthur factor, and the trace
of `A` is the product of the traces of `φ₀` and of the standard representation of the
Arthur factor. -/
structure Shape {N : ℕ} (A : ARep nonarchimedean (weilSubgroup F E) N) where
  e : ℕ
  pos : 0 < e
  base : ARep nonarchimedean (weilSubgroup F E) e
  tempered : TemperedA base
  irreducible : ∀ U : Submodule ℂ (Fin e → ℂ),
    (∀ g, ∀ v ∈ U, Matrix.mulVec (base.val g).val v ∈ U) → U = ⊥ ∨ U = ⊤
  trace : ∀ w b c, Matrix.trace (A.val ((w, b), c)).val =
    Matrix.trace (base.val ((w, b), c)).val *
      Matrix.trace ((Index.planeRep (weilSubgroup F E) true).val ((w, b), c)).val

/-- The standard module `I(π, s)` of `GL_N(E)`: the normalized parabolic induction of the
blocks `π` of shape `S`, the block `i` twisted by `|det|^{s i}`. -/
abbrev standardModule {N : ℕ} (S : GeneralLinear.BlockShape N)
    (π : NormalizedIntertwining.Blocks.{u,l} (fieldData F E) S) (s : Fin S.length → ℝ) :
    MixedSign.Space.{u, max u l} F E N :=
  NormalizedIntertwining.induced (fieldData F E) S π (fun i => (s i : ℂ))

/-- Arthur's normalization of the operator `action` on `rep` for the twist `σ`
(AGIKMS §1.4, Arthur's extension): `rep` is the Langlands quotient of a standard module `I(π, s)`, an induction
of irreducible tempered blocks with strictly decreasing real exponents, and `action` is
induced through the Langlands projection by the operator on `I(π, s)` intertwining the
pinned twist which fixes a nonzero Whittaker functional for the generic character of `ψW`. -/
structure ArthurNormalized (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (ψW : AdditiveCharacter F E) {N : ℕ} (rep : MixedSign.Space.{u, max u l} F E N)
    (action : rep ≃ₗ[ℂ] rep) where
  shape : GeneralLinear.BlockShape N
  blocks : NormalizedIntertwining.Blocks.{u,l} (fieldData F E) shape
  exponents : Fin shape.length → ℝ
  irreducible : letI := (fieldData F E).topology
    ∀ i, (blocks i).representation.IsIrreducible
  tempered : letI := (fieldData F E).topology
    ∀ i, (fieldData F E).IsTempered (blocks i).representation
  decreasing : StrictAnti exponents
  proj : letI := (fieldData F E).topology
    (standardModule shape blocks exponents).representation.IntertwiningMap rep.representation
  standard : TwistedGL.IsStandardProjection proj
  functional : letI := (fieldData F E).topology
    Whittaker.functionals (GeneralLinear.upperUnipotent N E.field)
      (Whittaker.entrywiseCharacter ψW.complex N) (standardModule shape blocks exponents).representation
  op : letI := (fieldData F E).topology
    WhittakerTwist (glTwist σ N hσ) (standardModule shape blocks exponents).representation functional
  induces : ∀ f, action (proj f) = proj (op.op f)

/-- The L-parameter of `rep` is the direct sum of the members of `Y`: the L-parameter
associated with `⊕ Y j`, moved to the Weil group of `E`, corresponds to `rep` under the
Artin normalization of the full correspondence `c`. -/
def HasParameter (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p)))
    {n : ℕ} {d : Fin n → ℕ} (Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    (rep : MixedSign.Space.{u, max u l} F E (∑ j, d j)) (pos : 0 < ∑ j, d j) : Prop :=
  ∃ φ : LRep nonarchimedean (localWeilGroup (E.asPadicField (p := p))) (∑ j, d j),
    (∀ w b, Matrix.trace (φ.val (w, b)).val =
      ∑ j, Matrix.trace ((associatedArtinRep (Y j)).val (standaloneWeilEquiv F E w, b)).val) ∧
    letI : TopologicalSpace (E.asPadicField (p := p)).Carrier :=
      (E.asPadicField (p := p)).canonicalTopologicalData.topology
    letI : TopologicalSpace (GeneralLinear (∑ j, d j) (E.asPadicField (p := p)).Carrier) :=
      (E.asPadicField (p := p)).canonicalGeneralLinearTopology _
    haveI := (E.asPadicField (p := p)).canonicalGeneralLinearTopologicalGroup (∑ j, d j)
    ∃ A : Correspondence.AutomorphicObject.{u, max u l} (E.asPadicField (p := p)) ⟨_, pos⟩,
      GLNormalization.onLClasses (E.asPadicField (p := p))
        (GLNormalization.artinMap (E.asPadicField (p := p)) c) ⟨_, pos⟩ (lClassOf φ) =
          Correspondence.automorphicClassOf (E.asPadicField (p := p)) A ∧
      Nonempty (A.obj.representation.Equiv rep.representation)

/-- The representation `rep` of `GL_N(E)`, `N = ∑ j, d j`, with the operator `action` is the
representation attached to the family `Y` with Arthur's action: `rep` is irreducible of
finite length, its L-parameter is `⊕ Y j` under `c`, and `action` intertwines the pinned
twist `σ` with Arthur's normalization for `ψW`. -/
structure ArthurRow (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (ψW : AdditiveCharacter F E)
    (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p)))
    {n : ℕ} {d : Fin n → ℕ} (Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) where
  rep : MixedSign.Space.{u, max u l} F E (∑ j, d j)
  action : rep ≃ₗ[ℂ] rep
  twists : letI := (fieldData F E).topology
    ∀ g v, action (rep.representation g v) =
      rep.representation (glTwist σ (∑ j, d j) hσ g) (action v)
  finite : letI := (fieldData F E).topology
    rep.HasFiniteLength
  irreducible : letI := (fieldData F E).topology
    rep.representation.IsIrreducible
  pos : 0 < ∑ j, d j
  parameter : HasParameter c Y rep pos
  normalized : ArthurNormalized σ hσ ψW rep action

/-- The actual Aubert complex of a finite-length representation with an operator
intertwining the pinned twist `σ`. -/
def sourceComplex (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1) {N : ℕ}
    (hc : letI := (fieldData F E).topology; Continuous σ)
    (rep : MixedSign.Space.{u, max u l} F E N)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) = rep.representation (glTwist σ N hσ g) (action v)) :
    TwistedAubert.GLComplex.{u,l} (fieldData F E) N :=
  letI := (fieldData F E).topology
  letI := (fieldData F E).valuativeRel
  letI := (fieldData F E).localField
  TwistedAubert.GLComplex.pinned.{u,u,l} (fieldData F E) σ hσ N hc rep finite action
    (fun g v => twists g v)

/-- The complex `Z` has the terminal sign `β` on `(tgt, A)`: for a shape `B` supporting
`Z`, an intertwining map `t` from the terminal object of degree `B.length - 1` to `tgt`
detects the sign `β` of `Z` against `A`. -/
def TerminalSign {N : ℕ} (Z : TwistedAubert.GLComplex.{u,l} (fieldData F E) N)
    (tgt : MixedSign.Space.{u, max u l} F E N) (A : tgt ≃ₗ[ℂ] tgt) (β : ℂ) : Prop :=
  letI := (fieldData F E).topology
  ∃ (B : GeneralLinear.BlockShape N)
    (t : (Z.last (B.length - 1)).val.representation.IntertwiningMap tgt.representation),
    Z.Supported B ∧
      Z.traceDiagram.Detects (B.length - 1) (t.comp (Z.projection (B.length - 1)))
        A.toLinearMap β

end MixedOperators

/-- AGIKMS Proposition 4.5.2, inductive step, and Corollary 4.5.3 on `GL_N(E)`. Let `X`
have the block `X k = φ₀ ⊠ S₂` with `φ₀` irreducible, all other blocks tempered, and common
parity. Let `src` be the representation `π_ψ` of `ψ = ⊕ X j` with Arthur's action and `tgt`
the representation `π_ψ̂` of the swapped family with Arthur's action. If the actual Aubert
complex of `(π_ψ, θ_A)` with the pinned twist `σ` has its terminal sign `β` on
`(π_ψ̂, θ_A)`, then there are operators of the diagonal transition with twist `σ`,
quotient scalar `β` and quotient `(π_ψ̂, θ_A)`. -/
def MixedOperatorsGLStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E),
    CommonClosureSpectral.IsSelfDual F E ψ μ →
    ∀ {n : ℕ} {d : Fin n → ℕ}
      (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin n) {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    (∀ j, j ≠ k → TemperedA (X j)) →
    MixedOperators.Shape (X k) → (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (src : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c X)
      (tgt : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j))) (β : ℂ),
    MixedOperators.TerminalSign
      (MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action src.twists)
      tgt.rep tgt.action β →
    ∃ O : MixedSign.Operators.{u, max u l} lift ψ μ X k β,
      O.σ = σ ∧ ∃ e : O.quot ≃ₗ[ℂ] tgt.rep,
        (letI := (fieldData F E).topology
          ∀ g v, e (O.quot.representation g v) = tgt.rep.representation g (e v)) ∧
        ∀ v, e (O.compare.A v) = tgt.action (e v)

end Langlands.Endoscopy.CoTempered
