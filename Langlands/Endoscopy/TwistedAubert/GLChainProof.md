# The pinned involution on the normalized GL cut complex

`Langlands.Endoscopy.TwistedAubert.glChain` proves `GLChainStatement` of
[GLChain](GLChain.md). It constructs the comparison on the [actual cut
complex](../../Representation/Aubert/ActualCutComplex.md) from the pinned
matrix formula, the Haar modulus of the radical and the maps on Jacquet
classes. The argument works in every rank, including zero. It uses the
supplied topology on the p-adic field $E$ and a continuous involutive
$F$-algebra automorphism $\sigma$ of $E$. For a smooth complex representation
$\pi$ the only condition on the linear equivalence $T$ is
$T\pi(g)=\pi(\theta g)T$. In particular the calculation of the square is valid
before imposing $T^2=1$.

## Matching the actual groups

Write $a$ for `roots n` and $as$ for `reflect s`. Mapping a difference of
finite sets along an embedding preserves that difference, and a permutation
maps the full set to itself. Thus reversal carries the cuts complementary
to $J$ to those complementary to $aJ$.

For a matrix position $i$ write $\bar i=n-1-i$. A cut $d\in s$ after
position $d$ goes to $a(d)=n-2-d$. Then $\bar i\le a(d)$ exactly when
$i>d$. By `blockIndex_eq_iff_cut_sides`, two positions have the same block
label if and only if they lie on the same side of every cut. Exchanging the
two sides preserves that test. This proves `block_rev_eq`, and monotonicity
of block labels gives strict reversal of the block order in `block_rev_lt`.

In `twist_entry` each of the two matrix products involving the signed
antidiagonal reduces to a single term. Since the inverse of this
antidiagonal is its transpose, the pinned twist satisfies
\[
 (\theta g)_{ij}=(-1)^i\,\sigma\big((g^{-1})_{\bar j,\bar i}\big)\,(-1)^j.
\]
Take $g$ in the subgroup indexed by $as$. Its inverse belongs to the same
subgroup. The transpose and reversed order carry the vanishing conditions
below the block diagonal to those for $s$, proving the parabolic inclusion.
For the Levi one uses vanishing between distinct blocks. For the radical
the entries on and below the block diagonal must agree with the identity
matrix. Off-diagonal zeros are preserved, and on the diagonal the two signs
multiply to one. Applying the same inclusions again gives the converses
because both $a$ and $\theta$ square to the identity.

For $b\in P_{as}$, conjugation by $b$ on $U_{as}$ corresponds under $\theta$
to conjugation by $\theta b$ on $U_s$. The lemma `closedHalfCharacter_transport`
identifies the resulting positive half characters. On both parabolics,
[generalLinearModulusCompatibility](../../Representation/Aubert/GeneralLinearModulusCompatibilityProof.md)
and `BlockShape.generalHalfCharacter_eq` identify them with the explicit
block half moduli. This gives $\delta_s^{1/2}(\theta b)=\delta_{as}^{1/2}(b)$
and completes `Matches`.

## The normalized coefficient action and the two squares

On a representative the transport through the ambient coinvariants reduces
to $q_s[v]_{as}=[Tv]_s$. Denote the inflated normalized Jacquet action by
$J_s$. The identity `Transition.inducing_mk` gives
\[
 \delta_s^{1/2}(b)\,J_s(b)[v]_s=[\pi(b)v]_s\qquad(b\in P_s).
\]
To prove `Compatible`, take $b\in P_{as}$ and multiply both sides of the
desired intertwining equality by the common half modulus. On $[v]_{as}$
the two sides become $[T\pi(b)v]_s$ and $[\pi(\theta b)Tv]_s$. They agree
by the hypothesis on $T$. The scalar is a unit, and every class has a
representative, so this proves the equality on the whole quotient.

The resulting `InductionTransport.Change.pullback` has evaluation formula
$(u_s f)(g)=q_s(f(\theta^{-1}g))$. For $s\subseteq t$, write $p_{s,t}$ for
`Transition.quotient` and $\phi_{s,t}$ for the transition of induced terms.
Both $q_t p_{as,at}$ and $p_{s,t}q_s$ send $[v]_{as}$ to $[Tv]_t$ by
`Transition.quotient_mk`. Evaluating this equality at $f(\theta^{-1}g)$
gives $u_t\phi_{as,at}=\phi_{s,t}u_s$ pointwise. These calculations work for
every proof of the matching and compatibility conditions used to define
the maps.

## Signed action and its square

Let $\lambda_s$ denote `orientationSign (roots n) s`. In cut degree $k$,
the component at $s$ of $L_k x$ is $\lambda_{as}u_s(x_{as})$. The pullback
intertwines right translation by $g$ with right translation by $\theta g$.
Linearity moves the source sign through this action, proving the same
identity on the degree. Applying [assembly](AssemblyProof.md) to the
induced transition square gives $L_{k+1}d_k=d_kL_k$.

For the square, `signed_eval_mk` allows a scalar already present on the
source value. For $t=as$ it gives
\[
 x_t(\theta^{-1}g)=z[v]_t\quad\Longrightarrow\quad
 (L_k x)_s(g)=\lambda_t z[Tv]_s.
\]
Starting at $x_s(g)=[v]_s$, apply this first with target $as$ at
$\theta^{-1}g$ and scalar one, then with target $s$ at $g$ and scalar
$\lambda_s$. The substitutions cancel because $\theta^{-1}$ is involutive,
and `orientationSign_square` gives $\lambda_{as}\lambda_s=1$. The result is
$(L_k^2 x)_s(g)=[T^2v]_s$. When $T^2=1$, surjectivity of the Jacquet
projection and equality of functions at every argument give $L_k^2 x=x$.

Finally [reversalSigns](ReversalSigns.md) supplies the stable summand
weight $(-1)^{|s|}\lambda_s=(-1)^{\#(s/\langle a\rangle)}$ and the
$\mathrm{GL}_3$ Borel computation. This is a sign calculation on the
complex. The proof uses no assertion about cohomology or existence of traces.
