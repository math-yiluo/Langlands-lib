# The rational orbit as an open density domain, from three inputs

The theorem `raoDomain_of_inputs` proves
[`RaoDomainStatement`](RaoDomain.md) (Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.1.5) from the three
statements

* [`RaoGradingStatement`](RaoGrading.md), the filtration calculation,
* [`RaoParabolicStatement`](RaoParabolic.md), the action of the parabolic,
* [`RaoFormsStatement`](RaoForms.md), the polynomial from an invariant
  pairing,

taken at the universes of the target (the Lie algebra of `G` lives in the
universe of `F`). All declarations are in the namespace
`Langlands.Endoscopy.Weighted.Unramified`. Norms on `F` are those of
`LocalGalois.localNormedField F`, as in the statement.

Notation: $W_n$ is `RationalLie.weightsFrom χ n`, $Q_0$ the rational points
of `Dynamic.parabolic χ`, and $O$ is `raoDomain χ X i`, the set of $x$ with
$i(x)=q^{-1}\cdot X$ for some $q\in Q_0$.

## Squares near one

`exists_sq_of_norm_sub_one_lt`: in a nonarchimedean local field of
characteristic zero, $\|s-1\|<\|4\|$ implies that $s$ is a square. Put
$w=(s-1)/4$, of valuation less than one (`LocalGalois.localNormedField_le`
compares norms and valuations). The monic polynomial $X^2+X-w$ over the
valuation ring has value $-w$ in the maximal ideal at $0$, and derivative
$1$ there. The valuation ring is Henselian
(`Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer`), so there
is $a$ with $a^2+a=w$, and $(1+2a)^2=1+4w=s$.

## Orbits of a subgroup contain neighbourhoods

`orbit_mem_nhds`: let $j:H\to G$ be a morphism of smooth affine group schemes
over $F$, $W$ a subspace of the Lie algebra of $G$ containing $X$ and stable
under $H(F)$, with $W\subseteq[\operatorname{Lie}H,X]$ (through the tangent
map `Lie.targetMapLinear j F`), and assume that for every $c\neq0$ some point
of $H(F)$ sends $X$ to $c^2X$. If $i:F^\alpha\to\mathfrak g$ is linear with
image $W$ and $i(x_0)=X$, then the set of $x$ with $i(x)$ in the $H(F)$-orbit
of $X$ is a neighbourhood of $x_0$.

The proof works in the coordinates `Lie.coordinateEquiv` of
`Lie.finiteCoordinates G`, with the matrix representation
`(Lie.adjointRepresentation c).restrict j` of $H$. Choose a complement $C$
of $W$ and a basis of $C$; the slice matrix $B$ has as columns the
coordinates of $X$ and of this basis, so $B t$ is the coordinate vector of
$t_0X+\sum_k t_{k+1}b_k$. At $t^\circ=(1,0,\dots,0)$ the slice is
transversal: by `MatrixRepresentation.tangentMatrix_restrict` and
`Lie.adjointKernelDifferential_mulVec` the tangent action of $\xi\in
\operatorname{Lie}H$ on the coordinates of $X$ is that of
$[j_*\xi,X]$, these brackets cover $W$, and the remaining columns cover
$C$. The slice lemma `Lie.exists_open_sliceImage_nhds`, applied to the open
set $N=\{t:\|t_0-1\|<\|4\|,\ t_0\neq0\}$, gives an open set $U$ around the
coordinates of $X$ each of whose points is the coordinate vector of
$h\cdot(t_0X+c)$ with $h\in H(F)$, $c\in C$ and $t\in N$
(`MatrixRepresentation.affineAction_restrict` and
`Lie.adjointRepresentation_affineAction` identify the matrix action with
the adjoint action). If $i(x)$ has coordinates in $U$, then
$t_0X+c=h^{-1}i(x)\in W$, so $c\in W\cap C=0$. By the previous lemma
$t_0=s^2$ with $s\neq0$, and a point $h'$ with $h'X=s^2X$ gives
$i(x)=(hh')\cdot X$. The preimage of $U$ under the continuous linear map
$x\mapsto$ coordinates of $i(x)$ is the required neighbourhood.

## Auxiliary lemmas

* `weightsFrom_le`: $W_m\le W_n$ for $n\le m$.
* `mem_weightsFrom_of_mem_weightSpace`: a vector of weight $n$ lies in $W_n$.
* `rationalPoints_smul_smul_comm`: the adjoint action of a rational point
  commutes with scalars.
* `exists_linearEquiv_comp_eq`: if $i$ is injective and a linear
  automorphism $A$ maps the image of $i$ onto itself, there is a linear
  automorphism $T$ of the parameter space with $i\circ T=A\circ i$ (built
  from `LinearEquiv.ofInjective` and `LinearEquiv.submoduleMap`).
* `image_raoDomain`: if $q\in Q_0$ and $i\circ T=\operatorname{Ad}(q^{-1})\circ i$,
  then $T(O)=O$; a point with $i(x)=p^{-1}X$ goes to one with
  $i(Tx)=(pq)^{-1}X$.
* `isOpen_raoDomain`: $O$ is open when $Q_0$ preserves a subspace
  $W\ni X$ equal to the image of $i$, every element of $W$ is $[a,X]$ with
  $a$ in the image of the tangent map of `Dynamic.Affine.parabolicHom χ`,
  and $Q_0$ sends $X$ to $c^2X$ for every $c\neq0$. For $x_0\in O$ with
  $i(x_0)=q_0^{-1}X$, apply `orbit_mem_nhds` to the parabolic, with the
  parametrization $\operatorname{Ad}(q_0)\circ i$ (again of image $W$) and
  base point $x_0$; a point $x$ of the resulting neighbourhood has
  $i(x)=(j(h)^{-1}q_0)^{-1}X$. Points of the parabolic are the image of
  its representative by `SubgroupFunctor.rationalPoints_eq_range`.

## The main proof

1. The representative `Dynamic.Affine.parabolicScheme χ` is affine over $F$,
   since its inclusion is a closed immersion
   (`Dynamic.Affine.isClosedSubgroup_parabolicHom`), and smooth by
   `dynamicSmooth_ring`.
2. The grading statement gives $X\in W_2$, the orthogonality
   $W_n^\perp=W_{1-n}$, the bracket bounds, the bracket images
   $[X,W_n]=W_{n+2}$ for $n\ge-1$, and, with $y=0$ in its last clause, a
   point of $Q_0$ sending $X$ to $c^2X$ for each $c\neq0$. The parabolic
   statement gives that $W_0$ is the image of the tangent map, that $Q_0$
   preserves every $W_n$, the closedness of $Q_0$ and the determinant
   formula for its modular character. Since $[-a,X]=[X,a]$, every element of
   $W_2=[X,W_0]$ is a bracket $[a,X]$ with $a\in W_0$, so
   `isOpen_raoDomain` proves that $O$ is open.
3. Dilation: take $c$ with $\|c\|>1$ (`NormedField.exists_one_lt_norm`) and
   $a=c^2$. If $i(x)=q^{-1}X$ and $q'X=c^2X$, then
   $i(c^2x)=q^{-1}q'X=(q'^{-1}q)^{-1}X$.
4. Orbit membership of $\xi(x)$ for $x\in O$ is the compatibility hypothesis
   on $\xi$, with $g=j(q)$. The subgroup $Q=j(Q_0)$ is closed because $j$
   is a homeomorphism.
5. Apply the forms statement with $U=W_{-1}$, $\mathfrak p=W_0$ and the base
   point $x_0$ with $i(x_0)=X$, which lies in $O$ (take $q=1$). Its
   hypotheses: $\operatorname{im} i=W_2=W_{-1}^\perp$,
   $W_2\le W_0\le W_{-1}$, $[W_0,W_{-1}]\subseteq W_{-1}$ and
   $[X,W_{-1}]=W_1=W_0^\perp$. For $q\in Q$ write $q=j(q')$ with
   $q'\in Q_0$ and take $A=$ `RationalLie.conjugation G q'⁻¹`, the
   automorphism $S$ of $W_0$ from the parabolic statement, and $T$ from
   `exists_linearEquiv_comp_eq`. The form is $A$-invariant by hypothesis,
   $A(W_{-1})=W_{-1}$, $T(O)=O$ by `image_raoDomain`, and
   $\xi(Tx)=j(q')^{-1}\xi(x)j(q')$ by `TwistedSpace.conj_mul`: if
   $i(x)=r^{-1}X$ then $i(Tx)=(rq')^{-1}X$. The modular character of $q$
   in $Q$ equals that of $q'$ in $Q_0$ by
   `Langlands.Aubert.General.modularCharacter_continuousMulEquiv`, applied
   to the topological group isomorphism $Q_0\simeq Q$ induced by $j$.
6. The forms statement yields $P$ with $P(x_0)\neq0$ and `RaoLinearAction`.
   If $\alpha$ is empty then $P=1$, the parameter space is the single
   point $x_0\in O$, and `raoDensity O P` takes the value
   $\sqrt{|1|}=1$ there.

The sketch in [`RaoDomain.md`](RaoDomain.md) obtains openness from the orbit
map composed with a linear left inverse of $i$. The Lean proof instead uses
the slice lemma with the slice spanned by $X$ and a complement of $W_2$; the
$X$-coordinate of a slice point is absorbed by a square root near one and
the square dilates of $X$ in its orbit.
