# Proof of the comparison of real weight spaces

`Langlands.Endoscopy.Weighted.pairedWeightSpaces` proves
`PairedWeightSpacesStatement` from [the statement page](PairedWeightSpaces.md):
the compatibility of real measures for nonstandard pairs in Halleck-Dubé,
Remark 17.7, p. 173, in the common coordinates of the statement. Fix a frame
$e:V\to\operatorname{Hom}_{\mathbb Q}(X^*(T_A)_{\mathbb Q},\mathbb R)$ and write
$d=\psi_*\circ e$, where $\psi_*$ is `realPush ψ`, precomposition with the
rational pullback $\psi^*$ (`ψ.pull`). The proof works directly on these real
cocharacter coordinates and uses three fields of the input data:
`Isogeny.transpose`, `LeviPair.roots` and the character clause of
`Isogeny.ActsTogether` supplied by `CommonAction.compat`.

## The two evaluation formulas

Evaluating $d(v)$ on a rational character $x$ of the second datum gives
$e(v)(\psi^*x)$ by the definition of `realPush`, so the first conjunct holds by
`rfl`. For a rational cocharacter $y$ of the first datum, the real cocharacter
$x\mapsto\langle x,y\rangle$ is carried by $\psi_*$ to
$x\mapsto\langle\psi^*x,y\rangle$, and `Isogeny.transpose` gives
$\langle\psi^*x,y\rangle=\langle x,\psi_*y\rangle$.

## Equality of the flats

For each Levi pair $M=(M_1,M_2)$ the private lemma `geometricFlat_eq` proves
that the geometric flats agree. It uses, for each real cocharacter $e(v)$,

$$
e(v)(x)=0 \quad\Longleftrightarrow\quad \mathbb Q x\subseteq\ker(e(v)).
$$

By `LeviPair.roots` the set of lines $\mathbb Q\,\psi^*y$ for the roots $y$ of
$M_2$ equals the set of lines $\mathbb Q\,x$ for the roots $x$ of $M_1$. So every
vanishing condition $e(v)(\psi^*y)=0$ for $d$ is one of the conditions
$e(v)(x)=0$ for $e$ up to a rational multiple, and conversely. This is
independent of the scaling and the signs of the individual roots.

The private lemma `fixedFlat_eq` adds the invariance condition. Since $\psi^*$
is surjective, invariance of $e(v)$ under the first action may be tested on
characters of the form $\psi^*x$. The character clause of `Isogeny.ActsTogether`
gives $a_g(\psi^*x)=\psi^*(b_g x)$ for the two actions $a_g$ and $b_g$ of each
$g\in\Gamma$ on rational characters, which turns the condition
$e(v)(a_g\psi^*x)=e(v)(\psi^*x)$ into the invariance condition
$d(v)(b_g x)=d(v)(x)$ for $d$.

The private lemma `relativeFlat_eq` follows by rewriting the definition of
`relativeFlat`, an intersection with an orthogonal complement in the one
Euclidean space $V$, with `fixedFlat_eq` for $M$ and for $L$.

## Projected weights and measure factors

For a finite family $y_i$ of real cocharacters of the first datum, the
transported vertices satisfy $d^{-1}(\psi_*y_i)=e^{-1}(\psi_*^{-1}\psi_*y_i)=e^{-1}(y_i)$
by `LinearEquiv.symm_trans_apply` and `LinearEquiv.symm_apply_apply`. With
`relativeFlat_eq` both values of `pairedProjectedWeight` use the same subspace,
the same vertices and hence the same orthogonal projection and induced volume.
Rewriting the three relative subspaces with `relativeFlat_eq` turns the two
values of `GMFamily.measureFactor` into the same expression.

The proof uses no nesting of the Levi subsets, in accordance with the statement.
