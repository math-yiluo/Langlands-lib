# The scalar of a factor comparison is the terminal GL sign

Source: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504, Lemma 4.4.4 (1) and its proof (§4.4).

## The argument in the source

Lemma 4.4.4 (1) compares the packet of `ψ` with the packet of its Aubert dual `ψ̂`.
Let `f̃` be a test function on the twisted group `GL_N(E) ⋊ θ` and `f_G` a test
function on `G°` with matching orbital integrals. Twisted Aubert duality commutes
with the twisted endoscopic character identity, and the twisted Aubert dual of
`π̃_ψ` is `β(ψ) π̃_ψ̂`. Expanding `Θ_{D(π̃_ψ)}(f̃)` in two ways gives

`β(ψ) ∑_{π̂} ⟨s_ψ̂, π̂⟩ Θ_π̂(f_G) = ∑_π ⟨s_ψ, π⟩ β(π) Θ_π̂(f_G)`.

The left side is `β(ψ)` times the stable side of ECR1 for `ψ̂`. Comparing the two
sides identifies the scalar `β(ψ)` of the packet comparison with the GL sign.

## Declarations

All declarations are in the namespace
`Langlands.Endoscopy.CoTempered.MixedFactorSign`. Let `D` be a family of transfers for
a packet table `B`, let `a` and `b` be keys, and let `ea : B.P a = P` and
`eb : B.P b = Q` name their parameters.

* `SignedIdentity D ea eb F Θ`, for a factor comparison
  `F : MixedPairing.Factor` from the packet of `a` to the packet of `b` and a twisted
  distribution `Θ` on the coset of `b`, says the following. For every principal
  matching pair `(f, t)` at `b`, `Θ f` equals
  `MixedPairing.transformed (B.packet a) F.dual F.sign t`. This is the signed Aubert
  identity of the source: the right side is the transformed packet sum
  `∑_π ⟨s_ψ, π⟩ β(π) Θ_π̂`.
* `Nonvanishing D b`: some principal matching pair `(f, t)` at `b` has
  `B.S.connectedValue (B.P b) (B.packet b) t ≠ 0`.
* `beta_eq`: let `Y : GLTransport D a b H` detect `β`, let its distribution
  `Y.cuts` satisfy `SignedIdentity D ea eb F`, and assume `D.ECR1 b` and
  `Nonvanishing D b`. Then `F.beta = β`.

The rest of the file builds the transport from the actual Aubert complex. Fix a
`p`-adic field `F`, an extension `E : Extension F`, and an involution
`σ : E.field ≃ₐ[F.Carrier] E.field` with `σ * σ = 1`.

* `rowEquiv R`: for a row `R : MixedOperators.Row σ hσ V op (D.gl x)`, this is the
  module isomorphism `R.model` as an equivalence between the representation of
  `GL_N(E)` on `V` and the GL representation of the key `x`, read through the group
  chart `R.group`.
* `transport hc hN rep finite action twists shape supported src tgt`: a
  `GLTransport D a c (fieldData F E)` built from a finite-length representation `rep`
  of `GL_N(E)`, where `hN : N = c.G.degree`, with an operator `action` that intertwines
  the pinned twist `σ`. Its complex is
  `MixedOperators.sourceComplex σ hσ hc rep finite action twists`, the actual Aubert
  complex of `(rep, action)`. Its source chart, twist compatibility, input
  equivalence and operator come from the row `src` of `(rep, action)` at `a`. Its
  target chart and twist compatibility come from the row `tgt` of a representation
  `(V, op)` at `c`.
* `transport_X`, `transport_shape`, `transport_target`: for `hN = rfl`, the complex,
  the shape and the target chart of `transport` are `sourceComplex ..`, `shape` and
  `tgt.group`. All three are proved by `rfl`.
* `detects`: assume `MixedOperators.TerminalSign (sourceComplex ..) V op β`. Then
  some shape `shape` with a support proof `supported` makes
  `(transport hc hN .. shape supported src tgt).Detects β` hold. `detects_degree` is
  the case `N = c.G.degree`.
* `beta_eq_of_terminal`: Lemma 4.4.4 (1), scalar part, for the actual Aubert
  complex. Assume the following:
  * the complex of `(rep, action)` has terminal sign `β` on `(V, op)`;
  * the rows `src` and `tgt` read `(rep, action)` and `(V, op)` as the GL rows of
    `a` and `b`;
  * the distribution of `transport` satisfies `SignedIdentity D ea eb F₀` for every
    supporting shape;
  * `D.ECR1 b` and `Nonvanishing D b` hold.

  Then `F₀.beta = β`.

## Proofs

`beta_eq`: fix a matching pair `(f, t)` with nonzero packet sum `c`. Then
`GLTransport.signed` turns `Y.Detects β` into `Y.cuts f = β * (D.L b).extendedTheta f`.
`SignedIdentity` and `F.compare` rewrite the left side as `F.beta * c`. ECR1 at `b`
rewrites the right side as `β * c`. Cancelling `c` gives the claim.

`detects_degree`: unpack the terminal sign. This gives a supported shape, an
intertwining map `t` from the last term of the complex to `V`, and a vector `v` of
the trace diagram in degree `k`. Write `q` for `t` composed with the projection to
the last term. Then `q v ≠ 0` and `q (op_k v) = ((-1)^k β) • op (q v)`, where `op_k`
is the operator of the trace diagram in degree `k`. Unfold `GLTransport.Detects` and rewrite with
`transport_X`, `transport_shape` and `transport_target`. Then take the intertwining
map `(rowEquiv tgt) ∘ t` and the same vector. Nonvanishing follows because
`tgt.model` is injective. The eigen-relation follows by applying `tgt.model` and
using `tgt.extension`, which says that `tgt.model` carries `op` to the extension
operator of the row. `detects` reduces to `detects_degree` by substituting `hN`.

`beta_eq_of_terminal` combines `detects` and `beta_eq`.

## Scope

The signed Aubert identity, ECR1 at `b` and the nonvanishing of a packet sum are
hypotheses of `beta_eq` and `beta_eq_of_terminal`. This file does not prove them. It
does not treat Lemma 4.4.4 (2). It does not prove the description
`Π_ψ̂ = {π̂ | π ∈ Π_ψ}` of the dual packet either.
