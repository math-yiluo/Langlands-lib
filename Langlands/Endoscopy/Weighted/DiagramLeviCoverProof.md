# The Lie algebra of a Levi in an ambient simply connected cover: proof

`Langlands.Endoscopy.Weighted.diagramLeviCover` proves
[`DiagramLeviCoverStatement`](DiagramLeviCover.md). That page gives the
mathematical setting (Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §5.2 and §5.4). The helpers are in the namespace
`Langlands.Endoscopy.Weighted.DiagramLeviCoverProof`. The proof reuses four
modules about the simply connected cover of the whole derived group:

- [`DiagramLieCoverLie`](DiagramLieCoverLie.md), for injectivity of the
  differential of the cover over `F`;
- [`DiagramLieCoverLift`](DiagramLieCoverLift.md), for the factorization of
  geometric points modulo the centre;
- [`DiagramLieCoverTorus`](DiagramLieCoverTorus.md), for the toral Lie vectors
  `vec` and the membership criterion `mem_iff_vec`;
- [`DiagramLieCoverClass`](DiagramLieCoverClass.md), for `adjoint_target`,
  `central_eq` and injectivity of the cover's differential over `K`.

## The data

Unfolding `IsAmbientLeviCover f` gives the following data:

- a connected reductive group $G$ with derived subgroup $d\colon D\to G$;
- a simply connected cover $\pi\colon C\to D$ (`IsSimplyConnectedDerivedCover d π`);
- a homomorphism $a$ from a commutative group whose centralizer is represented by
  $i\colon N\to G$;
- a closed subgroup $j\colon P\to C$;
- the square $j\,\pi\,d=f\,i$;
- the equality of subgroup functors
  $\operatorname{range} j=(\operatorname{range} i)\circ(\pi d)^{-1}$.

The proof does not use that $a$ is a split subtorus. Of the closed subgroup $j$
it uses only that $j$ is a monomorphism (`IsClosedSubgroup.mono_overHom`). The
field $K$ is algebraically closed (`IsAlgClosure.isAlgClosed`). In
characteristic zero $K/F$ is Galois, so Galois descent of Lie vectors applies.
Below, $df$ is `Lie.targetMapLinear f E`, the map on Lie algebras with
coefficients in $E$, and $X_K$ is the extension of coefficients
(`lieKernelMapLinear _ (Algebra.ofId F K)`).

## Injectivity of the differential

`targetMapLinear_comp` shows that the differential of a composite is the
composite of the differentials. In `injective_of_square`, if
$j\,q=f\,i$ with $j$ monic and $dq$ injective over $E$, then $df$ is injective
over $E$. Indeed $di\circ df=d(f i)=d(j q)=dq\circ dj$, and $dj$ is injective
for a monomorphism (`Lie.targetMapLinear_injective`). The map $q=\pi d$ has
injective differential in characteristic zero. Over $F$ this is
`DiagramLieCoverLie.targetMapLinear_injective`: a vector in the kernel is
central in $C$, and the Lie algebra of the semisimple group $C$ has trivial
centre. Over $K$ it is `DiagramLieCoverClass.targetMapLinear_injective_baseChange`.

## Geometric points of the Levi

`exists_lift`: every $g\in N(K)$ can be written $g=c\cdot f(a')$ with
$a'\in P(K)$, $c\in N(K)$ and $i(c)$ in the centre subfunctor of $G$. By
`IsSimplyConnectedDerivedCover.exists_central_mul_lift`,
$i(g)=c_0\cdot \pi d(a_0)$ with $c_0$ central in $G$ and $a_0\in C(K)$. A
central point commutes with every point of the torus, so $c_0$ lies in the
torus centralizer, which is the range of $i$; thus $c_0=i(c)$. Then
$\pi d(a_0)=i(c^{-1}g)$, so $a_0$ lies in $(\operatorname{range} i)\circ(\pi
d)^{-1}=\operatorname{range} j$, say $a_0=j(a')$. The square gives
$i(g)=i(c)\,i(f(a'))$, and $g=c\,f(a')$ because $i$ is monic.

`adjoint_eq_self_of_central`: such a $c$ acts trivially on the Lie algebra of
$N$ over $K$. For a vector $W$,
$di(\operatorname{Ad}(c)W)=\operatorname{Ad}(i(c))\,di(W)=di(W)$, by
`DiagramLieCoverClass.adjoint_target` and
`Lie.adjoint_eq_self_of_mem_scheme_center`. Injectivity of $di$ gives the
claim.

## The actions

`existsUnique_action` is linear algebra. Let $\varphi\colon M\to V$ be an
injective $E$-linear map and let a monoid act on $V$ through $A$. If $A(g)$
preserves $\varphi(M)$ for every $g$, there is exactly one monoid homomorphism
$\rho$ into $\operatorname{End}_E(M)$ with $\varphi\circ\rho(g)=A(g)\circ\varphi$.
Here $\rho(g)(x)$ is the unique preimage of $A(g)(\varphi x)$. Additivity,
homogeneity, $\rho(1)=1$, multiplicativity and uniqueness all follow from
injectivity of $\varphi$. It remains to show that the image of $df$ is stable.

- Over $K$ (`stable_of_decomposition`): write $g=c\,f(a')$. Then
  $\operatorname{Ad}(g)(df\,X)=\operatorname{Ad}(c)\,df(\operatorname{Ad}(a')X)
  =df(\operatorname{Ad}(a')X)$.
- Over $F$ (`stable_rational`): let $g\in N(F)$ and $X$ be a rational vector.
  Stability over $K$ gives $Y'$ with
  $df(Y')=\operatorname{Ad}(g_K)(df\,X_K)=(\operatorname{Ad}(g)\,df\,X)_K$.
  This uses `adjoint_naturality` and `lieKernelMapLinear_targetMapLinear`. For
  $\sigma\in\operatorname{Aut}(K/F)$, $df(\sigma Y')=\sigma(df\,Y')=df(Y')$
  (`Lie.lieKernelMapLinear_base_fixed`), so $\sigma Y'=Y'$ by injectivity over
  $K$. Galois descent (`Lie.exists_lieKernelMapLinear_eq_of_fixed`) gives a
  rational $Y$ with $Y_K=Y'$. Injectivity of extension of coefficients
  (`Lie.lieKernelMapLinear_base_injective`) then gives
  $df(Y)=\operatorname{Ad}(g)(df\,X)$.

## The rational loci

`vec_torus` assumes the cocharacter compatibility of `IsLeviTorusMap`. It shows
$\mathrm{vec}_N(e_K x)=df(\mathrm{vec}_P(x))$ for the toral Lie vectors of
[`DiagramLieCoverTorus`](DiagramLieCoverTorus.md). On a pure tensor
$1\otimes y$ both sides are tangent vectors of cocharacters
(`vec_cocharacter`), which agree by the compatibility.
`DiagramCentersProof.tensor_ext` extends this to all of $K\otimes Y$.

`class_eq_of_torus` assumes three things:

- the cocharacter compatibility;
- injectivity of $df$ over $K$;
- the decomposition $g=c\,f(a')$ of geometric points with $\operatorname{Ad}(c)$
  trivial.

Under these hypotheses, for `IsDiagramCentralLie n.pin y Z` it proves
$$
\mathcal C_N(e_K x+z)=\{df(V)+Z : V\in\mathcal C_P(x)\}.
$$
First, $\mathrm{vec}_N$ of the left point equals $df(U)+Z_K$ with
$U=\mathrm{vec}_P(x)$, by `vec_torus` and `DiagramLieCoverClass.central_eq`.

- Inclusion $\subseteq$. Let $\operatorname{Ad}(g)(Y_K)=df(U)+Z_K$ with
  $g=c\,f(a')$. Then $\operatorname{Ad}(c)$ is trivial and $Z_K$ is fixed by
  every geometric conjugation. Hence $(Y-Z)_K=df(V')$ with
  $V'=\operatorname{Ad}(a'^{-1})U$. As above, $V'$ is Galois fixed by
  injectivity over $K$, so it descends to a rational $V$. This $V$ lies in
  $\mathcal C_P(x)$, conjugated to $U$ by $a'$, and $Y=df(V)+Z$ by
  injectivity of extension of coefficients.
- Inclusion $\supseteq$. If $\operatorname{Ad}(g)(V_K)=U$ with $g\in P(K)$,
  then $\operatorname{Ad}(f(g))$ carries $(df(V)+Z)_K$ to $df(U)+Z_K$.

The empty case needs no separate treatment: both inclusions are proved
elementwise.

## Assembly

`diagramLeviCover` unfolds `IsAmbientLeviCover`. It obtains the affineness of
$G$ and $C$ from their reductivity, and injectivity of $df$ over $F$ and $K$
from `injective_of_square`. It builds the decomposition of $N(K)$ from
`exists_lift` and `adjoint_eq_self_of_central`. `existsUnique_action` with
`stable_rational` and `stable_of_decomposition` gives `HasLeviLieAction` over
$F$ and over $K$, and `class_eq_of_torus` gives the identity of rational loci.
