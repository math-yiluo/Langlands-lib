# Proof of the exterior action on a single full cell

`exteriorCell` proves `ExteriorCellStatement`: every signed source $S$
at a table place $P$ satisfying `S.ExteriorCell` gives `P.OuterData`.
The mathematics is the deduction, in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, of the action of the exterior involution on
Whittaker functionals from the exceptional equation of Theorem 1.8.1(1),
p. 27, with the reduction of §2.1, pp. 34–38. The exceptional equations
themselves are hypotheses of `S.ExteriorCell`. Two independent
functionals on a single inducing representation are allowed, as in
Lemma 2.1.1(b); the argument never uses a basis adapted to the residual
occurrences.

The proof uses `CellEquations.fixes_after` and
`TablePlace.SignedSource.fullHeredity` from the module `CommonCell`,
`JacquetTest.values_of_continuation` from `OuterJacquetTest`,
`shiftedRealization` from `ShiftedRealizationProof`, and `shiftedFix` and
`shift_sq` from `SignedPlaceAction`.

## Transport of evaluations

Write $d$ for the exterior representative, the representative of the
conjugator $\varepsilon:P\to Q$, $w$ for the long representative of the
cell $C$ and $w'=dwd^{-1}$ for that of the conjugate cell $C'$. Let $q$
be the measure preserving isomorphism of integration domains with
$q(n)=dnd^{-1}$, and assume that conjugation by $d$ preserves the
character datum $(U,\chi)$.

The lemma `ExteriorEquations.transport` starts with a functional
$\Lambda$ on the $Q$-model with a continued Jacquet value on $C'$ for an
inducing form $\omega$. It shows that the pulled back functional

$$y\longmapsto \Lambda\bigl(L(d)\,I(d)\,y\bigr)$$

on the $P$-model, which is `Outer.pullback` of $\Lambda\circ L(d)$,
satisfies the local evaluation formula `JacquetTest.Values` on $C$ for
$\omega$, on an open subgroup containing $w$. Here $I(d)$ is right
translation in the induced representation and $L(d)$ is left translation
to the conjugate parabolic model.

`values_of_continuation` gives an open subgroup $K'$ containing $w'$ on
which $\Lambda$ satisfies the evaluation formula on $C'$. Its preimage
$K$ under conjugation by $d$ is open and contains $w$. Given a test set
$N$ in the domain of $C$, a vector $v$ and a section $f$ equal to $v$ on
$w^{-1}N$ and to zero on the rest of $w^{-1}$ times the domain, apply the
formula for $K'$ to the image $q(N)$, the same vector and the section
$L(d)I(d)f$:

- measure preservation of $q$ gives $\mu_{C'}(q(N))=\mu_C(N)$;
- the identity $(w')^{-1}q(n)=d\,(w^{-1}n)\,d^{-1}$ transports the
  condition $w^{-1}n\in K$ to $(w')^{-1}q(n)\in K'$;
- since $q(n)$ is the element of $U$ given by the preservation of
  $(U,\chi)$, the character takes the same value at $n$ and at $q(n)$;
- the identity $d^{-1}(w')^{-1}q(n)=w^{-1}n\,d^{-1}$ shows that $L(d)I(d)f$
  evaluated at $(w')^{-1}q(n)$ is $f$ evaluated at $w^{-1}n$.

Hence both sides equal $\mu_C(N)\,\omega(v)$.

## Invariance under the exceptional equations

`ExteriorEquations.fixes` proves, under `ExteriorEquations`, that
$$\ell\bigl(S\,I(d)\,x\bigr)=\ell(x)$$
for every $(U,\chi)$-functional $\ell$ on the $P$-model, where
$S=I(E)T$ is the self-intertwiner obtained from the normalized operator
$T$ and an inducing equivalence $E$ fixing every form in $L$, and where
the Whittaker space of the induction is isomorphic to $L$. It applies
`CellEquations.fixes_after` on the cell $C$ with the additional map
$R=I(d)$, which preserves the Whittaker space by `Outer.pullback`. For a
nonzero $\omega$ the hypothesis gives $\Lambda_\omega$ on the $P$-model
of $u\tau$ with a continued Jacquet value on $C$, and $\Lambda'_\omega$ on
the $Q$-model with a continued Jacquet value on $C'$, related by the
exceptional equation
$$\Lambda_\omega\,T=\Lambda'_\omega\,L(d).$$
The source functional required by `fixes_after` is
$y\mapsto\Lambda'_\omega(L(d)I(d)y)$, which has the local evaluation
formula on $C$ by `transport`; the target functional is $\Lambda_\omega$;
and the comparison $\Lambda_\omega(T\,I(d)\,y)=\Lambda'_\omega(L(d)I(d)y)$
is the exceptional equation evaluated at $I(d)y$. The conditions
$u.\mathrm{rep}\notin H$ and $w\in H$ in `ExteriorEquations` are not
needed for this deduction.

## Application to the table

`exteriorCell` keeps the parity, component, splitting, exterior element,
packet detection and packet multiplicity hypotheses unchanged; the
inclusion $U\le H$ is not used.

For the invariance, fix an inducing class $c$. `fullHeredity` gives an
isomorphism between the Whittaker space of the full induction and the
space $L$ of product functionals on the inducing representation. If the
former is zero, the identity holds for the zero form. Otherwise $L$ is
nontrivial and the hypothesis supplies a generic realization $Z$, a lift
$u$ with the shifted representative, and `ExteriorEquations` for the
normalized operator. `shiftedRealization` (with `shift_sq`) gives the
inducing equivalence $E$, equal to the shifted extension, for which the
model self-intertwiner transports the table operator `R.selfMap`.
The model change intertwines the right action of $d$, so the table
identity is the model identity for the transported form. This follows
from `ExteriorEquations.fixes`, with the isomorphism of Whittaker spaces
composed from `modelFunctionals` and `fullHeredity`, and with the
invariance of the inducing forms under $E$ given by `shiftedFix`.

For each residual occurrence $b$,
`TablePlace.SignedSource.inducedRank` shows that the Whittaker space of
the full induction from $b$ has the dimension of the residual functional
space: `fullHeredity` identifies it with the product functionals, and
`slice`, applied to the one-dimensional Whittaker space of the general
linear factor given by `signedBlockLines`, identifies these with the
residual functionals. This
holds whatever the dimension of the residual space, two included.
Summing over the occurrences transfers the assumed total residual
dimension two to the full inductions.
