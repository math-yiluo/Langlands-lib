# A normalized self-map on the summand supported on the open subgroup: proof

`Langlands.Endoscopy.Tempered.zeroExtensionCompatibility` proves
[`ZeroExtensionCompatibilityStatement`](ZeroExtensionCompatibilityStatement.md) in all
three universe parameters `g`, `v` and `t`, for the type exactly as stated there. The
sources and the meaning of the hypotheses are on the statement page. The proof uses only
the axioms `propext`, `Classical.choice` and `Quot.sound`.

The only analytic input is `Langlands.Endoscopy.Tempered.weylRestriction`
([`WeylRestrictionProof`](WeylRestrictionProof.md)), which proves
[`WeylRestrictionStatement`](WeylRestrictionStatement.md). It is applied with the
homomorphism $\iota$ taken to be the inclusion `H.subtype` of $H$ into $G$, the given
isomorphism $e$ of radicals, quotient identification $q$ and measures, the two
`WeylLine` families, and the linear map underlying $p$. The hypotheses
$\iota(u)=w$ and $\iota(y)=e(y)$ of `WeylRestrictionStatement` are then the hypotheses
`(u.rep : G) = w.rep` and `((y : H) : G) = (e y : G)` of the present statement. The
proof does not use the hypotheses that $H$ is open and that `P.P ≤ H`. They describe
the geometric situation in which extension by zero produces sections, and the
statement records that situation through the given intertwiners $j_z$.

## Notation

For $z\in\mathbb C$ and a section $a$ of `Q.ind (σ z)`, write $j_za$ for the section
`j z a` of `P.ind (π z)`, and $f(x)$ for the value `P.eval` or `Q.eval` of a section
$f$ at a point $x$. The two hypotheses on $j$ are

$$
p\bigl((j_za)(h)\bigr)=a(h)\quad(h\in H),\qquad (j_za)(x)=0\quad(x\notin H).
\tag{J}
$$

Write $\Phi_A$ for `w.selfMap (π 0) (R 0) A` and $\Psi_B$ for
`u.selfMap (σ 0) (T 0) B`. By definition `Lift.selfMap` composes the normalized operator
with the pointwise action of the given Levi equivalence. The goal is
$\Phi_A\circ j_0=j_0\circ\Psi_B$ as linear maps.

## Step 1: extension by zero preserves flatness

Let $a$ be a family of sections with `Flat Q L σ a`, that is $a_z(l)=a_0(l)$ for all
$z$ and all $l\in L$. Then the family $z\mapsto j_za_z$ is `Flat P K π`. Indeed, let
$k\in K$. If $k\in H$, then $k$, viewed as an element of $H$, lies in
`K.subgroupOf H`, hence in $L$ by the hypothesis `K.subgroupOf H ≤ L`. By (J) and
flatness of $a$,

$$
p\bigl((j_za_z)(k)\bigr)=a_z(k)=a_0(k)=p\bigl((j_0a_0)(k)\bigr),
$$

and $p$ is injective. If $k\notin H$, both values vanish by (J).

## Step 2: the restriction comparison for the self-maps

Let $a$ and $b$ be families of sections flat for $L$, let $x\in G$ and $y\in H$, and
suppose that for every $z$ and every $n\in H$

$$
p\bigl((j_za_z)(nx)\bigr)=b_z(ny).
$$

Apply `weylRestriction` to the family $z\mapsto j_za_z$, which is flat for $K$ by Step 1,
to the family $b$ and to the points $x$ and $y$. Its hypothesis near $s$ holds because
the identity above holds for every $z$ (`Filter.Eventually.of_forall`). Its second
conclusion, with $p'=p$ and the commuting square $pA=Bp$ given by hypothesis, is

$$
p\bigl((\Phi_A\,j_0a_0)(x)\bigr)=(\Psi_B\,b_0)(y).
$$

## Step 3: comparison of the two sections

Fix a section $a_0$ of `Q.ind (σ 0)`. By the lifting hypothesis it is the value at zero
of a family $a$ flat for $L$. A section is determined by its underlying function, so it
suffices to compare the two sections at every point $x\in G$. Since $p$ is injective it
suffices to show

$$
p\bigl((\Phi_A\,j_0a_0)(x)\bigr)=p\bigl((j_0\,\Psi_Ba_0)(x)\bigr).
$$

*The point lies in $H$.* Apply Step 2 with $b=a$ and $y=x$, viewed as an element of
$H$. The hypothesis of Step 2 is (J) at the point $nx\in H$. The left-hand side
becomes $(\Psi_Ba_0)(x)$, and by (J) this is the right-hand side.

*The point lies outside $H$.* Then the whole coset $Hx$ misses $H$: if $nx\in H$ for
some $n\in H$, then $x=n^{-1}(nx)\in H$. Apply Step 2 with the zero family $b_z=0$,
which is flat, and $y=1$. Its hypothesis holds because by (J)
$p\bigl((j_za_z)(nx)\bigr)=p(0)=0$. Hence

$$
p\bigl((\Phi_A\,j_0a_0)(x)\bigr)=(\Psi_B\,0)(1)=0,
$$

as $\Psi_B$ is linear. On the other side, $(j_0\,\Psi_Ba_0)(x)=0$ by (J), so its image
under $p$ is $0$ as well.

No step assumes that the Weyl operators preserve support in $H$.
