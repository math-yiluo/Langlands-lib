# Weil support of the ordinary standard module: the proof

`starOrdinarySupport` proves
[`StarOrdinarySupportStatement`](StarOrdinarySupport.md), with the same
hypotheses and universe parameters. The statement is a step in the comparison
of the inducing co-tempered parameter $\psi_0$ with the ordinary Langlands
parameter $\phi_{\pi_0}$ in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§7.1–7.5.
The Lean proof does not follow the paper's text. It writes both sides of the
assumed intertwining of infinitesimal parameters as sums of weight strings,
then applies the assumed `StarWeightSupportStatement` once, with the assumed
`StarTwistRigidityStatement` as its argument.

Throughout, $F$ and $E$ are the fields of the factors `c.X.D.factors`. For
$w$ in the Weil group, $d(w)$ is the norm diagonal
`(artinNorm F E).diagonal w` in $\mathrm{SL}_2$ and $h(w)$ is the half-norm
`(artinNorm F E).half w`. For an irreducible class $\beta$, $\chi_\beta$ is
the trace function of its chosen representative, and $\mathrm{Sym}_\ell$ is
`GlobalGL.arthurHom ℓ`, the symmetric power of degree $\ell-1$. A
`StarWeightString` $(\beta,m,\ell)$ has value
$$
(\beta,m,\ell)(w)=h(w)^m\,\chi_\beta(w)\,\operatorname{tr}\mathrm{Sym}_\ell(d(w)).
$$

## The three families of strings

The proof uses three multisets of strings. Each label is pushed into
irreducible Weil classes by the embedding `c.blocks.basis`.

* `source j`, for each block $j$ of the inducing key `c.pres.residual`, has
  label `c.blocks.label j`, exponent $0$, and length equal to the Arthur
  dimension of the block. The multiset $s$ consists of these strings.
* `ordinary L j`, for each block $j$ of the tempered key
  `c.mark.ordinary.key`, has label `(L.label key j).1`, exponent $0$, and
  length `(L.label key j).2`, which is converted to a positive natural number.
  The multiset $t_0$ consists of these strings.
* `segment Z h`, for each half segment $h$ in `c.mark.hnt.m₀`, has label
  `Z.f h.ρ`, exponent `h.mid` and length `h.len`. The multiset $t_1$
  consists of these strings.

## Auxiliary lemmas

* `model`: let $\rho\colon G\to\mathrm{GL}_n$ have an irreducible matrix
  object, and let its multiset of constituents be $\{b\}$. Then
  $\operatorname{tr}\rho(w)=\chi_b(w)$. Unfolding `matrixConstituents` gives
  `weilConstituents` of the continuous object, which equals
  $\{\mathrm{basisOf}\}$ by `weilConstituents_irreducible`. Hence
  `basisOf` is $b$, and `basisOf_eq_iff` gives an equivalence with the
  representative. Equivalent representations have the same trace function
  (`traceFunction_eq_of_equiv`), which is the matrix trace by
  `trace_toLin'_eq`.
* `bounded`: let $\pi$ be an A-parameter of positive degree on $H$, let
  $f\colon H\simeq G$, and suppose
  $\operatorname{tr}\pi((w,1),1)=\chi_b(f(w))\operatorname{tr}\mathrm{Sym}_k(1)$.
  Then `StarBoundedCharacter b` holds, witnessed by
  $r=\pi((f^{-1}(\cdot),1),1)$ and the multiple $k$. The image of $r$ is the
  image of `aWeil π`, whose closure is compact by the boundedness field of
  `π.property`. Also $\operatorname{tr}\mathrm{Sym}_k(1)=k$.
* `blockTrace`: let `X : WeilArthurBlock F E m n` have trivial Deligne action,
  that is $X.\varphi(1,d)=1$ for all $d$. Then
  $\operatorname{tr}X.A((w,d),a)=\chi_{X.\mathrm{base}}(w)\operatorname{tr}\mathrm{Sym}_n(a)$.
  The hypothesis gives $X.\varphi(w,d)=X.\varphi(w,1)$, which is the value of
  `wdWeil` at $w$. `model` with `X.simple` and `X.singleton` identifies the
  trace of `wdWeil` with $\chi_{X.\mathrm{base}}$. The tensor formula
  `X.tensor` gives the diagonal entries of $X.A$ in product coordinates
  (`finProdFinEquiv`) as products, so the trace is a product of traces.
* `traceMatch`: if $ga=bg$ in $\mathrm{GL}_n$, then
  $\operatorname{tr}a=\operatorname{tr}b$.

## Reading the parameters

* `readSource`: given the presentation `pres` of the inducing key,
  $\sum_{x\in s}x(w)=\operatorname{tr}\psi_0((w,d(w)),d(w))$. Write
  $w$ as the image of $v$ under the surjective coordinate map
  `c.T.field₀.move`. `c.T.inducingParam` gives a representative $\psi$ of the
  key's A-class with the same traces as $\psi_0$ in these coordinates. The
  presentation gives a representative $\sigma$ whose trace is the sum of the
  traces of the expanded blocks. The bad part of the expansion is empty by
  `c.blocks.good`, so this is the sum over all blocks of the key. The two representatives are conjugate
  (`Quotient.exact`), and `traceMatch` equates their traces. Each block trace
  becomes the trace of the Arthur block `c.blocks.block j` by
  `c.blocks.identifies`. `blockTrace` and `c.blocks.trivialDeligne` evaluate
  it, and `c.blocks.weil` identifies its base with
  `c.blocks.basis (c.blocks.label j)`.
* `readOrdinary`: given a presentation of the tempered key, the hypothesis
  that it has no bad blocks, and the labels `Y : TemperedBlockLabels ...`,
  $\sum_{x\in t_0}x(w)$ is the character of `c.mark.ordinary.φ` at
  $(w,d(w))$. The argument is the same, with the coordinates
  `c.mark.ordinary.coord` and the trace identity `c.mark.ordinary.parameter`.
  Each block is evaluated by `Y.trace_eq`, and `model` applies with
  `Y.simple` and `Y.label`.
* `readSegment`: for $h\in m_0$, the value of `segment Z h` at $w$ is the
  character of `c.mark.ordinary.segment h` at $(w,d(w))$. The proof sums the
  diagonal entries in product coordinates using `c.mark.ordinary.formula`,
  with `model` for `c.mark.ordinary.weil h.ρ` and the label `Z.label h hh`.

## The main argument

*Boundedness.* Every string in $s$ satisfies `StarBoundedCharacter`. This
follows from `bounded`, applied to the Arthur block of the inducing key with
the coordinate isomorphism `c.T.field₀.move`. Its trace hypothesis comes from
`c.blocks.identifies`, `blockTrace` and `c.blocks.weil`. Every string in $t_0$
is handled in the same way, with the block of the tempered key, the
coordinates `c.mark.ordinary.coord.move` and `Y.trace_eq`. For a string in
$t_1$ the witness is direct: degree `S.deg h.ρ`, multiple $1$, the
representation `c.mark.ordinary.weil h.ρ`, boundedness from the hypothesis on
the segments, and the trace from `model` with `Z.label`.

*Character identity.* Let $v$ be the multiset of reflected segment pieces
$\langle\_,\mathrm{reflect}(\texttt{c.mark.ordinary.segment}\ h)\rangle$ for
$h\in m_0$. For every $w$,
$$
\sum_{x\in s}x(w)=\sum_{x\in t_0+t_1}x(w)+\sum_{y\in v}\chi_y(w,d(w)).
$$
By `readSource`, the left side is $\operatorname{tr}\psi_0((w,d),d)$. The
hypothesis `JacquetGamma.Infinitesimal` gives $g$ intertwining
`artinLambda` of $\psi_0$ with `artinLambda` of $\phi_{\pi_0}$. After
unfolding, `traceMatch` gives
$\operatorname{tr}\psi_0((w,d),d)=\chi_{\phi_{\pi_0}}(w,d)$. The field
`c.mark.ordinary.decomposes` realizes $\phi_{\pi_0}$ by the tempered piece
followed by `paired` of the segment pieces. So `Realizes.character_eq` writes
its character as the character of `c.mark.ordinary.φ`, plus the characters of
the segment pieces, plus those of their reflections. `readOrdinary` and
`readSegment` identify the first two parts with the sums over $t_0$ and $t_1$.

*Conclusion.* `StarWeightSupportStatement`, applied to the rigidity statement,
$s$, $t_0+t_1$ and $v$, gives for each string of $t_0+t_1$ a string of $s$
with the same Weil class. A string of $s$ has the form `source i`. Its class
is `c.blocks.basis (c.blocks.label i)`, and `c.blocks.basis` is injective, so
the ordinary label `(L.label key j).1` and the segment label `Z.f h.ρ` lie in
the range of `c.blocks.label`. The exponents and lengths of the strings are not
used in this conclusion.
