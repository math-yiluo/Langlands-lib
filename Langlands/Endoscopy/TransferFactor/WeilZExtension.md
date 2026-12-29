# Transfer by a simultaneous z-extension

Langlands and Shelstad, *On the definition of transfer factors* (1987),
§4.4, pp. 33–34, remove the assumption that $\mathcal H$ is an L-group.
For a fixed lift they match elements of $H_1(F)$ with elements of the
original inner form. Here $G$ is the quasi-split group and $G'$ is its
inner form. The definitions use the nonarchimedean Weil setting of
`WeilRelativeStatements`. The application is in characteristic zero.

## Fixed lift

`Weil.ZTransferData` specifies the groups, maps and compatibility conditions
used for evaluation. The z-extensions of $G$ and $G'$ satisfy
`GroupScheme.IsZExtension`. The extension of $H$ has the same induced
central torus $Z$, with an fppf quotient and no condition on simple
connectedness of the derived group of $H_1$. The inner twist upstairs
projects to the given geometric isomorphism and acts identically on $Z$.

The matrix realization uses ordinary endoscopic data $D,D_1$ as in §1.2.
The continuous injection $e:{}^LG\to{}^LG_1$ preserves the Weil projection
and pinned Weil section of the ambient group. It sends $(s,1)$ to $(s_1,1)$
and the inverse image of $D_1.\mathrm{group}$ is $D.\mathrm{group}$.
The predicates on the two original dual groups specify pinned algebraic
realizations, with `IsEndoscopicGroup` for $H$. For $\mathcal H$ the
splitting-preserving lifts of individual Weil elements need not form a
homomorphism. Upstairs `IsQuasiSplitTransferData` includes a pinned Weil
section for $H_1$.

The projections induce actual morphisms of the chosen maximal tori.
`TransferFactor.cocharacterMap` is postcomposition after base change to $K$.
The two cocharacter identifications $\ell_1,\ell$ commute with projection,
and $\ell_1$ identifies the two copies of $X_*(Z_K)$. On the dual torus
of $H$, the restriction of $e$ acts by precomposition with the map on
cocharacters of $H_1\to H$. Compatibility of the dual tori and the
commuting square give the corresponding formula on the dual torus of $G$.
These conditions describe a presentation with compatible choices of
splittings. They do not construct the auxiliary extension.

## Relative value

`ZTransferData.IsStronglyGRegular` tests the projection of $h\in H_1(F)$
using a strongly regular representative of its image class in $G(F)$
(§1.3 and the use of the quasi-split form in §4.2). For $g\in G'(F)$,
`IsImageLift h g x` requires both $p'(x)=g$ and the upstairs `IsImage`
relation of §1.3. `Matches` means such an $x$ exists.

`IsRelativeFactorValue` applies the lift rule of p. 33 to the relative
factor of §3.7. Both pairs are on the strongly regular domain and the
reference pair $(h',g')$ must have a matching lift $x'$. At a matching
lift $x$ of the first pair we use
$$
  \Delta_1(h,x;h',x').
$$
This is `IsInnerFormRelativeFactorValue` for $D_1$, including the
χ-data embeddings and the section for $H_1$ in the computation of
$\Delta_{III_2}$ (§3.5). The cochain for the lifted twist is existentially
quantified. If the first pair has no matching lift, the value is zero.
Failure to supply auxiliary choices for a matching pair does not trigger
this zero clause.

This is a relation for fixed auxiliary endoscopic data. The definition
does not prove existence or uniqueness of lifts or values, compare
different extensions, or establish the transformation law under $Z(F)$.
