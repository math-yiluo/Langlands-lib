# Determinant commutation for divided Jacquet powers

`Langlands.Endoscopy.CoTempered.starJacquetTwist` proves
[`StarJacquetTwistStatement`](StarJacquetTwist.md) in its nine universe
parameters `t v k i g r o w u`, with all the hypotheses of the statement.
The auxiliary lemmas are private declarations in the namespace
`Langlands.Endoscopy.CoTempered.StarJacquetTwist`.

## Notation

For a group index $H$ of the packet table write $G_H$ for its group of
points `(B.Y.group H).X`, $G_H^0$ for its open identity subgroup and
$\chi_H$ for the character supplied by `TableJacquetData.Signs`. Thus
$\chi_H(z)=1$ for $z\in G_H^0$ and $\chi_H(z)=-1$ otherwise. For a selected
parabolic $P=MU$ of $G_H$ with $M\cong \mathrm{GL}_m(E)\times G_{H'}$,
`Signs.radical` says $U\subseteq\ker\chi_H$, and `Signs.residual` says
$\chi_H(z)=\chi_{H'}(z_2)$ for $z\in M$, where $z_2$ is the second
coordinate of $z$ under the identification. For a class $a$ of
admissible irreducible representations, $\pi_a$ is its chosen model. For a
character $\chi$, $\chi\otimes\sigma$ is the twist `twist χ σ` of a
representation $\sigma$.

## Composition series (`twisted`)

Suppose $A$ has an actual composition series with exactly $m$ factors
equivalent to $T$ (`HasJordanHolderMultiplicity A T m`). Then
$\chi\otimes A$ has one with exactly $m$ factors equivalent to
$\chi\otimes T$.

The order isomorphism `twistSubrepresentationOrderIso` between the invariant
subspaces of $A$ and those of $\chi\otimes A$ carries the given series to a
monotone series from $\bot$ to $\top$. An order isomorphism preserves
covering relations, so by `LengthCriterionProof.hasSimpleFactors_iff_covBy`
the new series again has simple factors. Its $i$th graded piece is the twist
by $\chi$ of the old $i$th graded piece: the identity linear map intertwines
the two actions, as one checks on representatives using surjectivity of the
graded projection. An equivalence of $\chi\otimes\mathrm{gr}_i$ with
$\chi\otimes T$ untwists by `untwistIntertwining` to one of $\mathrm{gr}_i$
with $T$, and `twistEquiv` gives the converse. The two sets of indices
counted by `factorMultiplicity` therefore coincide, and the count is $m$.

## External tensor products (`right`)

Let $e:X\to Y\times Z$ be a homomorphism, $\sigma$ a representation of
$Y$, and $\pi,\tau$ representations of $Z$. Let $\chi$ be a character of
$X$ and $\eta$ one of $Z$ with $\chi(g)=\eta(e(g)_2)$. Write
$\sigma\boxtimes\pi$ for the pullback along $e$ of the external tensor
product (`outer`). An equivalence $F:\tau\simeq\eta\otimes\pi$ gives the
equivalence
$$
\mathrm{id}\otimes F:\ \sigma\boxtimes\tau\ \simeq\
\chi\otimes(\sigma\boxtimes\pi).
$$
On a pure tensor $a\otimes v$ both sides give
$\sigma(e(g)_1)a\otimes \eta(e(g)_2)\,\pi(e(g)_2)F(v)$, and the scalar
passes through the tensor product.

## The twist permutation of a fiber (`model_eq`, `perm`, `ker`)

`model_eq`: two classes whose chosen models are equivalent are equal, by
`SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv`.

`ker`: the kernel of $\chi_H$ contains the open subgroup $G_H^0$ and is
therefore open (`Subgroup.isOpen_of_openSubgroup`).

`perm`: let $\chi$ be a character of a local group with open kernel that
is $1$ on the identity subgroup and $-1$ elsewhere. For each class $a$, the
twist $\chi\otimes\pi_a$ is irreducible by
`SmoothRep.isIrreducible_twist_iff` and admissible by
`isAdmissible_twist_iff`. Its isomorphism class has a chosen model
equivalent to it. Transporting admissibility back along this equivalence
gives a class $p(a)$ with $\pi_{p(a)}\simeq\chi\otimes\pi_a$; the map $p$
comes from choice. Then
$\pi_{p(p(a))}\simeq\chi\otimes\chi\otimes\pi_a$. Since $\chi(z)^2=1$ for
every $z$, the identity map is an equivalence of
$\chi\otimes\chi\otimes\pi_a$ with $\pi_a$. So `model_eq` gives
$p(p(a))=a$. Hence $p$ is an involution and in particular a permutation.

In the main proof this is applied to every group index $H$ with
$\chi=\chi_H$. This gives permutations $p_H$ of the fibers `B.S.Irr H` with
$\pi_{p_H(a)}\simeq\chi_H\otimes\pi_a$. Together they form the permutation
`act` $=$ `Equiv.sigmaCongrRight p` of `TableIrr B`, which sends
$(H,a)$ to $(H,p_H(a))$.

## One Jacquet coefficient (`one`, `entry`)

`one`: let $P$ be the parabolic chosen by `D.levi H m H' = some P`, let $Y$
be a smooth representation of $\mathrm{GL}_m(E)$, and suppose the
normalized Jacquet module $r_P(\pi_a)$ has Jordan–Hölder multiplicity $\mu$
of $Y\boxtimes\pi_b$ (`TableLevi.Multiplicity`). Write $\eta$ for the
restriction of $\chi_H$ to $M$ (`subgroupSmoothCharacter`). Then:

1. The equivalence $\pi_{p_H(a)}\simeq\chi_H\otimes\pi_a$ is an
   isomorphism of smooth representations, and the normalized Jacquet
   functor carries it to $r_P(\pi_{p_H(a)})\simeq r_P(\chi_H\otimes\pi_a)$.
2. Since $U\subseteq\ker\chi_H$ (`Signs.radical`),
   `normalizedJacquetCharacterTwistEquiv` identifies
   $r_P(\chi_H\otimes\pi_a)$ with $\eta\otimes r_P(\pi_a)$.
3. By `Signs.residual`, $\eta(z)=\chi_{H'}(z_2)$. Applying `right` to the
   identification of $M$ with $\mathrm{GL}_m(E)\times G_{H'}$, with the
   identity on $Y$ and the equivalence
   $\pi_{p_{H'}(b)}\simeq\chi_{H'}\otimes\pi_b$, gives
   $Y\boxtimes\pi_{p_{H'}(b)}\simeq\eta\otimes(Y\boxtimes\pi_b)$.
4. `twisted` with $\eta$ shows that $\eta\otimes r_P(\pi_a)$ has
   multiplicity $\mu$ of $\eta\otimes(Y\boxtimes\pi_b)$.
   `equivJordanHolderMultiplicityTransport` moves this along the
   equivalences of steps 1–3. The result is that $r_P(\pi_{p_H(a)})$ has
   multiplicity $\mu$ of $Y\boxtimes\pi_{p_{H'}(b)}$.

`entry`: let `jac` satisfy `D.Actual jac`. Then for all labels
$x=(H,a)$ and $y=(H',b)$,
$$
\mathrm{jac}_{\rho,d}(\delta_{\mathrm{act}(x)})(\mathrm{act}(y))
=\mathrm{jac}_{\rho,d}(\delta_x)(y).
$$
Both entries satisfy `TableJacquetData.Count`, and the parabolic
`D.levi H (D.rank ρ) H'` is the same for both, because `act` preserves the
group index. If there is no parabolic, both entries are $0$. Otherwise both
are Jordan–Hölder multiplicities of the segment model `D.seg ρ d` tensored
with the target model. `one` shows that the entry at $(x,y)$ is also such a
multiplicity for $(\mathrm{act}(x),\mathrm{act}(y))$, and
`HasJordanHolderMultiplicity.unique` gives equality.

## All powers (`iterate`)

Let $e$ be a permutation of $I$ and $F$ an additive endomorphism of
$I\to_0\mathbb N$ with $F(\delta_{e(x)})(e(y))=F(\delta_x)(y)$ for all
$x,y$. Evaluating at $e(y)$ shows that $F$ commutes with relabeling along
$e$ (`Finsupp.mapDomain e`) on each $\delta_x$. Induction on the
coefficient extends this to $c\,\delta_x$, and `Finsupp.induction_linear`
extends it to all of $I\to_0\mathbb N$. Induction on $m$ then shows that
$F^m$ commutes with the relabeling. Evaluating $F^m(\delta_{e(x)})$ at
$e(y)$ gives $F^m(\delta_{e(x)})(e(y))=F^m(\delta_x)(y)$ for every $m$.

## Determinant twists at the keys (`agree`)

Let $x$ be a key whose group has regular Haar measure, and let $s$ be any
`DetTwist` of the spectrum at its group. `Tempered.residualSpectrum` gives
three facts. The characters $\Theta$ of all classes are linearly
independent (`B.Independent x`). Tests split into component tests
(`ComponentTests`). For the sign character (here `Signs.component`) there
is a `DetTwist` $a$ with $\pi_{a(c)}\simeq\chi\otimes\pi_c$ for every class $c$.
Here $s(c)$ and $a(c)$ abbreviate `s.twist c` and `a.twist c`.

Write a test as $f=f_0+f_1$ with $f_d$ supported on component $d$
(`ComponentTests.split`). The trace rule of `DetTwist`, applied to $s$ and
to $a$, gives
$\Theta_{s(c)}(f_d)=\mathrm{parityCharacter}(d)\,\Theta_c(f_d)
=\Theta_{a(c)}(f_d)$. Hence $s(c)$ and $a(c)$ have the same character,
and independence gives $s(c)=a(c)$. Finally
$\pi_{a(c)}\simeq\chi\otimes\pi_c\simeq\pi_{p(c)}$, so `model_eq`
gives $a(c)=p(c)$. Every determinant twist at the key is therefore the
twist permutation of its fiber.

## Assembly (`starJacquetTwist`)

Take keys $x,y$ with regular Haar measures, determinant twists $s$ and
$t'$, and the divided matrix
$A(c)(c')=(n!)^{-1}\,\mathrm{jac}_{\rho,d}^{\,n}
(\delta_{(x,c)})((y,c'))$ (`DerivativeRank.coeff_apply`). Here $(x,c)$
abbreviates the label `tableFiber B (B.P x).group c` of $c$ in the fiber
of the group of $x$, and similarly for $(y,c')$.
To prove `s.Commutes t' A`, evaluate $A(s(c))$ at $t'(c')$; every
target label has this form because $t'$ is surjective. The relabeled
vector $(A(c))\circ t'^{-1}$ takes the value $A(c)(c')$ there. By
`agree` at $x$ and at $y$, $s(c)=p(c)$ and $t'(c')=p(c')$, so the
two labels are $\mathrm{act}$ applied to $(x,c)$ and $(y,c')$.
`iterate` with `entry` gives equality of the $n$th powers, and
multiplying by $(n!)^{-1}$ gives the equality of matrix entries. No
divisibility or support condition is used.

For the second part, packet actions `B.Action x s` and `B.Action y t'`
give a `TwistComparison`. Its fields are the component tests at $y$ from
`Tempered.residualSpectrum`, the twists $s$ and $t'$, the two packet
actions, and the commutation just proved.
