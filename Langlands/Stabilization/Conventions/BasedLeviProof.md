# Constructing the determinant spaces in a split torus

`Langlands.Stabilization.Conventions.basedLevi` proves
[`BasedLeviStatement`](BasedLeviStatement.md). The sources and conventions
of the statement are recorded on its page: Arthur (2013), §3.1,
pp. 124–126, for the projection through the connected center, and
Mœglin–Waldspurger (2016), I.1.1, p. 3, and X.5.1, pp. 1205–1206, for the
fixed center and the quotient spaces. The proof only constructs the spaces
of [`TwistedLeviSpaces`](LeviDeterminant.md) and their maps; it does not
touch the determinants $\det(w-1)$ or the factor $j(\tilde G)$.

## Linear algebra in a finite-dimensional space

The private lemma `realize` works in a finite-dimensional real vector
space $E$ with subspaces $A,C,R,W$ and linear maps $\varphi,\pi$ of $E$.
It assumes $C\le A$, $C\cap R=0$, that $\pi x\in C$ and $x-\pi x\in R$ for
$x\in A$, that $\varphi$ is injective and preserves $C$, and that
$W=\{x\in C:\varphi x=x\}$. It then builds a `TwistedLeviSpaces A`
satisfying `TwistedLeviSpaces.Realizes`.

Pull $C$ and $R$ back along the inclusion of $A$. Disjointness in $E$
gives disjointness in $A$, and the decomposition $x=\pi x+(x-\pi x)$
gives complementarity. Projecting the same decomposition identifies
`toCenter` with $\pi$. The restriction of $\varphi$ to the center is
injective, hence surjective by finite dimensionality, and
`LinearEquiv.ofBijective` turns it into the automorphism `theta`. A vector
of the center is fixed by `theta` exactly when its value in $E$ is fixed by
$\varphi$, which gives the pullback of $W$ as `fixedSpace`. If $\varphi$
is the identity, so is `theta`. When $\varphi$ preserves both $A$ and $R$,
its restriction to $A$ is an endomorphism $w$ with `IsWeylAction w`: it
preserves the relative part and agrees with `theta` on the center.

For the finite-period clause (compare Mœglin–Waldspurger I.1.5, p. 8),
iterates of `theta` are compared with iterates of $\varphi$ through the
same inclusions, so a period of $\varphi$ on $C$ is a period of `theta`.
The private lemma `period_complement` then treats an automorphism $e$ of
a finite-dimensional real space with $e^n=1$ for some $n>0$. Put $f=e-1$.
If $y=fx$ and $ey=y$, induction gives $e^k x=x+ky$. Taking $k=n$ yields
$ny=0$, hence $y=0$ over $\mathbb R$. So the range and kernel of $f$ are
disjoint, and rank–nullity
(`Submodule.eq_top_of_disjoint`) makes them complementary.

## The split torus

`basedLevi` applies `realize` in the real cocharacter space $V(T)$, which
is finite dimensional since $T$ is split. Take $A=\operatorname{aSpace}(T,J)$
and $C=\operatorname{aSpace}(T,\Delta)$, the common kernels of the roots in
$J$ and in $\Delta$; then $C\le A$ since $J\subseteq\Delta$. Take
$R=\operatorname{relativeSpace}(D,J,\Delta)$, the intersection of $A$ with
the span of the coroots of $\Delta$, the based-action cocharacter map
$\varphi$, and $\pi$ the level projection at $\Delta$. The inputs come
from the following Library results.

- `GroupScheme.ArthurRelative.disjoint_aSpace_relativeSpace` gives
  $C\cap R=0$.
- `GroupScheme.ArthurRelative.levelProjection_mem_rootAnnihilator` puts
  $\pi x$ in $C$. `sub_levelProjection_mem_span` puts $x-\pi x$ in the
  coroot span, and $x-\pi x\in A$ because $x\in A$ and $\pi x\in C\le A$.
- $\varphi$ is the map on real cocharacters induced by the torus
  isomorphism of $b$, hence injective (`cocharacterRealCongr`).
- `TraceFormula.TwistedParabolic.ProjectionProof.map_aSpace` together with
  `image_simple` shows that $\varphi$ preserves $C$.
- `ProjectionProof.mem_fixed` identifies `b.fixedA Δ` with the fixed
  vectors of $\varphi$ in $C$.
- When $\theta$ is the identity of $G$, `ProjectionProof.identity` gives
  `b.fixedTorus = ⊤`, so $\varphi$ fixes every vector.
- When `b.image J = J`, `map_aSpace` shows that $\varphi$ preserves $A$.
  `map_span`, applied with the stability of $\Delta$ from `image_simple`,
  shows that it preserves the coroot span. Hence $\varphi$ preserves $R$.
