# The normalized trace detects the common Weil base

`starBaseLabels` proves [StarBaseLabelsStatement](StarBaseLabels.md), with
all universe parameters of the statement in their order
`u g r i o t v k s w`. The statement page gives the source locators in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3. The proof
uses three private lemmas `character`, `base_iff` and `same_base` in the
namespace `StarBases`.

**Notation.** Fix field models `M : StarFieldModels P B` and a key `x`
with `d : M.TrivialDeligne x`. For an occurrence `j : (B.P x).I` write
$b_j$ for the block `(B.P x).block j`, $a_j > 0$ for its Arthur dimension
`B.C.arthurDim` $b_j$, and $\iota_x$ for the isomorphism
`M.models.weil x.G x.field_eq` from `x.G.Weil` onto the common Weil group
`weilSubgroup P.F P.E`. The block $b_j$ lies in `(B.P x).blocks` by
`good_mem`, so `weilBlock d (good_mem x j)` is a `WeilArthurBlock`
$X_j$. Its first factor is `M.first` $b_j$, its full representation is
`M.rep` $b_j$, its Weil representation `X_j.weil` is the restriction of
`M.first` $b_j$ along the norm graph (`wdWeil`), and its base is
`basisOf X_j.weil X_j.simple`.

## The trace normalization

The lemma `character` shows, for every $z$ in `x.G.Weil`,

$$\texttt{starBaseTrace B x j}\ z = \chi_{X_j}(\iota_x z),$$

where $\chi_{X_j}$ is the character of `X_j.weil`. By definition
`starBaseTrace B x j z` is the trace of
`B.block x.G x.field_eq` $b_j$ at $((z,1),1)$ divided by $a_j$.

1. `M.models.trace` transports this trace to the common field: it equals
   the trace of `M.rep` $b_j$ at $((v,1),1)$ with $v=\iota_x z$.
2. The tensor formula `M.tensor` $b_j$ writes each diagonal entry of
   `M.rep` $b_j$ at $((v,1),1)$, indexed through `finProdFinEquiv` by a
   pair of indices, as the product of a diagonal entry of
   `M.first` $b_j$ at $(v,1)$ and a diagonal entry of
   `GlobalGL.arthurHom` $a_j$ at the identity. Summing over the product
   of the two finite index types, the trace of `M.rep` $b_j$ at
   $((v,1),1)$ is the trace of `M.first` $b_j$ at $(v,1)$ times the trace
   of `arthurHom` $a_j$ at $1$.
3. `arthurHom` $a_j$ is a homomorphism, so its value at $1$ is the
   identity matrix, whose trace is $a_j$.
4. `first_eq`, which uses `d : M.TrivialDeligne x`, identifies
   `M.first` $b_j$ at $(v,1)$ with `wdWeil` of `M.first` $b_j$ at $v$,
   the matrix of `X_j.weil` at $v$. By `Matrix.trace_toLin'_eq` its
   trace is $\chi_{X_j}(v)$.

Since $a_j \neq 0$, division by $a_j$ cancels the Arthur factor exactly
(`div_eq_iff`). This holds for every Arthur dimension, even or odd.
Triviality on the Deligne factor at the key `x` is the only hypothesis on
`M` that the computation needs.

## Bases and normalized traces within a row

The lemma `base_iff` shows, for occurrences `j` and `k` at the same key,
that `X_j.base = X_k.base` holds exactly when
`starBaseTrace B x j = starBaseTrace B x k`.

- If the bases agree, `basisOf_eq_iff` gives equivalences from `X_j.weil`
  and from `X_k.weil` to the representative of `X_k.base`. Equivalent
  representations have equal characters (`traceFunction_eq_of_equiv`), so
  the two normalized traces agree at every $z$ by `character`.
- If the normalized traces agree, `character` gives
  $\chi_{X_j}(\iota_x z)=\chi_{X_k}(\iota_x z)$ for every $z$. The
  isomorphism $\iota_x$ is surjective, so the two characters agree on the
  whole common Weil group. The calculation of constituents
  `weilConstituents_of_trace`, applied to the singleton family
  `{()}` with member `X_k.weil`, gives equal Weil constituents of
  `X_j.weil` and `X_k.weil`. Since both are irreducible,
  `weilConstituents_irreducible` reduces these to `{X_j.base}` and
  `{X_k.base}`, and the bases agree.

## Equal blocks at different keys

The lemma `same_base` takes keys `x` and `y`, proofs
`d : M.TrivialDeligne x` and `f : M.TrivialDeligne y`, blocks
$b \in$ `(B.P x).blocks` and $e \in$ `(B.P y).blocks`, and $b = e$. After
substituting $e = b$, both `weilBlock d hb` and `weilBlock f he` are built
from the same first factor `M.first` $b$; the key, the triviality proof
and the membership proof enter only the proof of irreducibility. Their
bases are therefore `basisOf` of the same representation, equal by
definition (`rfl`). This uses no hypothesis on the Arthur dimension, so it
covers even Arthur dimensions.

## The theorem

Let `H : WeilLabels A M`. For every key `x` with
`h : x.G.degree ≤ n` and `c : x.G.CoTempered x.ψ`, the field `H.trivial`
gives `M.TrivialDeligne x`, and `H.label` identifies
`H.names ((A x h c).base j)` with the base of
`weilBlock (H.trivial x h c) (good_mem x j)`.

*First conclusion.* The structure `⟨A, reads, agrees⟩ : StarBases U` has
`bases = A` by construction.

- `reads`: the embedding `H.names` is injective, so
  `(A x h c).base j = (A x h c).base k` holds exactly when the two names
  agree. By `H.label` these names are the bases of the two Weil blocks at
  `x`, and `base_iff` turns their equality into
  `StarReadsBases (A x h c)`.
- `agrees`: if `(B.P x).block j = (B.P y).block k`, then by `H.label` the
  names of `(A x hx cx).base j` and `(A y hy cy).base k` are the bases of
  the two Weil blocks, which agree by `same_base`. Injectivity of
  `H.names` gives equality of the bases.

This conclusion uses only the injectivity of `H.names`. It does not use
the field `paired` of `WeilLabels`.

*Second conclusion.* If `H.names` is moreover surjective, it is a
bijection from `U.R.Class` onto `P.Label`, and `Equiv.ofBijective` turns
it into an equivalence. For a type `W` with an equivalence
`f : W ≃ P.Label`, composing `f` with the inverse of this equivalence
gives `W ≃ U.R.Class`, whose underlying embedding is the required
`W ↪ U.R.Class`. This is the only use of surjectivity.
