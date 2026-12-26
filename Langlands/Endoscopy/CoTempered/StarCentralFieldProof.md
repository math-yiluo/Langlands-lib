# Recognizing a central constituent and its generator

`starCentralField` proves [StarCentralFieldStatement](StarCentralField.md), the
packet identification used with Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Definition 6.4.1 and Corollary 6.5.2. Besides the
hypotheses of the statement, the proof uses the common Weil coordinates
`StarFieldModels.move` and `StarFieldModels.at_key`, which `StarInducingFieldProof`
and `StarFieldProof` prove.

## The ordinary parameter at a tempered key

In every case the `field` of `StarTempered` at the chosen tempered key $z$ is
the topological isomorphism `M.move z` from the Weil group of `z.G` to the
common Weil subgroup, together with `M.agrees z`, and
`StarFieldModels.tempered_param` supplies `φ` and `parameter`. Temperedness gives an Arthur representative $\psi$ of
`z.ψ` that is trivial on Arthur's special linear group. Transport $\psi$ along
`M.move z` and take the associated L-parameter $\phi$ (`associatedArtinRep`),
whose value at $(w',d)$ is the transported value at $(w',d)$ with the norm
diagonal of $w'$ as Arthur argument. Since
$\psi((w,d),s)=\psi((w,d),1)\,\psi(1,s)=\psi((w,d),1)$ for every Arthur argument
$s$, the trace of $\psi$ at $((w,d),a)$ is the trace of $\phi$ at
$(\mathrm{move}\,w,d)$.

## Even Arthur length

If $b$ is even, `HNTTempered` identifies $(H,\tau)$ with the inducing occurrence
$(B.\mathrm{group}\ y,\ \mathrm{label}\ d)$ itself. The proof takes $z=y$, the
occurrence $d$ and no generator; the two fields for odd length hold vacuously.

## Odd Arthur length: the irreducible constituent

If $b$ is odd, the hypothesis supplies a `StarCentralModel` $C$, and
`HNTTempered` with $a=1$ gives an injective intertwining map $\iota$ from the
model of $\tau$ to the induction $L.\mathrm{ind}(\mathrm{label}\ d)$ along a
standard parabolic model $L$ of the central segment. `C.group` identifies $H$
with the group of `C.z`, and `C.split L` writes this induction as a finite sum of
models of occurrences $f(j)$ in the tempered packet of `C.z`.

The lemma `constituent` finds $j$ with $\tau=\mathrm{label}\,f(j)$. The model of
$\tau$ is irreducible (`TraceScalarProof.model_isIrreducible`), hence nonzero;
choose $v\neq 0$. Suppose $\tau$ differs from every $\mathrm{label}\,f(j)$. A
bijective composite of $\iota$ with the $j$-th projection would be an
equivalence of the two irreducible models, and `TraceScalarProof.eq_of_equiv`
would identify their classes. Hence each composite is not bijective, and Schur's
lemma (`Representation.IsIrreducible.bijective_or_eq_zero`) makes it zero. Since
the inclusions composed with the projections sum to the identity, $\iota v=0$,
and injectivity of $\iota$ gives $v=0$, a contradiction. The occurrence
$f(j)$ of `C.z` is then the required packet occurrence, and
`StarFieldModels.tempered_param` at `C.z` with `C.temp` supplies its parameter.

## Odd length and good type: the central sign

`StarFieldModels.central_good` shows: if $b$ has odd Arthur dimension and is good
at the group of $x$, the signs of $x$ and $z$ agree, and the block $c$ has the
same character on the full Arthur source as the first tensor factor of $b$, then
$c$ is good at the group of $z$.

The tensor formula of $b$ and `TensorFormula.parity_first`, which pairs the two
extremal Arthur columns, give the first factor of $b$ the parity
$\mathrm{sign}(x)\,(-1)^{\dim_A b-1}$. Since $\dim_A b-1$ is even, this is
$\mathrm{sign}(x)$. Inflate the first factor to $U$ along the projection onto
the Weil–Deligne factor. $U$ stays irreducible by `isIrreducible_restrict_iff`,
since the projection is surjective, so it is semisimple. The block
representation of $c$ is semisimple by `completeReducibility`, and its character
equals that of $U$. Character rigidity (`equiv_of_character_eq`) then gives an
equivalence of the two. The parity pairing of the first factor is also one for
$U$, since the Arthur argument acts trivially. `HasParity.pull` transfers it
along the equivalence to $c$. With $\mathrm{sign}(x)=\mathrm{sign}(z)$, the
criterion `M.good` makes $c$ good at $z$.

## The marked generator

The lemma `marked` treats odd length and good type. `C.block` gives a block
$c$ among the blocks of `C.z` with the character of `M.first (p.gl A.j)`, and
`central_good` with `C.sign` makes $c$ good at `C.z`. The blocks of a parameter
are its bad part, its indexed good family and the conjugate duals of the bad
part (`Catalog.expand`). Neither bad half contains a good block (`other`), so
`index_of_good` gives an index $i$ with block $i=c$. Evaluating the character
identity at the identity shows that `B.C.dim c`, the trace of the block
representation of $c$ at the identity, equals the trace of
`M.first (p.gl A.j)` at the identity, which is `B.C.lDim (p.gl A.j)`. By
`A.ldim` this is $h\,a$, so the family dimension at $i$ is $h\,a$. At any argument, `M.at_key`
writes the trace of the block of $i$ at `C.z` as that of $c$ in the common
coordinates. The character identity of `C.block` turns it into the trace of the
first factor, and the heterogeneous equality of `δ` with that factor
(`trace_heq`, with the dimensions identified by `A.ldim`) turns it into the trace
of `δ`.

In the main proof the generator is this $i$ when the block `p.gl A.j` is good at
$x$, and none otherwise, as `oddOther` requires.
