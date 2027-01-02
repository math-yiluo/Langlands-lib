# Smooth functionals with support conditions

The construction in `Langlands.SmoothRep.SupportCondition` is derived from
the definition of `SmoothRep.regularHom`. It allows the support condition
in that definition to vary while retaining a common space of functionals.
This is useful, for example, when comparing support bounds in different
directions of the centre.

Let $G$ be a topological group. A `SupportCondition G` is a family of
subsets containing the empty set and closed under taking subsets, finite
unions and preimages under both left and right translations. The examples
`compact` and `all` mean containment in some compact set and no restriction,
respectively. The operation `inter` imposes two conditions at once.

For a smooth complex representation $X$ write
$$c_{\ell,x}(g)=\ell(\rho_X(g^{-1})x).$$
For a support condition $S$, the representation `S.obj X` consists of the
smooth linear forms $\ell$ on $X$ for which the support of $c_{\ell,x}$
belongs to $S$ for every $x$. The bound may depend on the vector. This is a
linear subspace by the union and subset properties. Acting by $h$ on the
functional replaces $g$ by $gh$, so the right translation property gives
stability. Pullback along $a:X\to Y$ replaces the vector $x$ in the
coefficient by $a(x)$. This yields the additive contravariant functor
`S.dual`. Relaxing the support condition gives the natural transformation
`inclusion`.

## Comparison with regular Hom

`compactIso` gives a natural isomorphism from `(compact G).dual` to
`regularHom G` on the opposite of the full smooth category, with the
carrier universe $\max(u,v)$ used by `regularHom` for $G$ in universe $u$.
The forward map sends $\ell$ to $x\mapsto c_{\ell,x}$. The coefficient is
locally constant by smoothness of $x$ and continuity of inversion. Its
support lies in a compact set, which gives compact topological support
using the separation property `R1Space` of topological groups. Acting by
$h$ on $x$ replaces $g$ by $h^{-1}g$, giving left equivariance. The right
translation formula gives an intertwiner for the remaining action, so
`smoothLift` factors it through the smooth vectors. The pullback formula
gives naturality.

Conversely, for a smooth left intertwiner $f$ into test functions, put
$\ell(x)=f(x)(1)$. Left equivariance gives
$f(\rho_X(g^{-1})x)(1)=f(x)(g)$. Therefore a right open stabilizer of
$f$ fixes $\ell$, and the coefficients have compact support. This formula
and evaluation at $1$ give the two inverse identities on vectors. They
imply that each component is both mono and epi, hence an isomorphism in
the abelian category of smooth representations.
