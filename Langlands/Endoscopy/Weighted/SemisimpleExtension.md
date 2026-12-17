# Geometric extension using semisimple class maps and Lie weights

`Langlands.Endoscopy.Weighted.Unramified.SemisimpleExtensionStatement`
specializes the comparison in `GeometricExtension` to filters defined by
semisimple class maps and to equisingularity defined by a geometric
centralizer. The inputs are over a nonarchimedean local field $F$ of
characteristic zero.

## Two regular loci

`ClassData` specifies the maps $p,q$ from the ordinary and stable indices
to invariant spaces $Y,C$, respectively, and a continuous comparison map
$d:C\to Y$. The filters at $c$ are the inverse image filters of the
neighborhoods of $d(c)$ and $c$. Stable orbital evaluations are continuous
in the stable index, as is $q$. Every nonzero term of the Levi transfer
row at $j$ has ordinary invariant $d(q(j))$.

The ambient regular family in `RegularData` has dense locus and is a
restriction of the Levi family, with identical coefficients there. Both
families use the same test transfer. `ClassShifts.rows` imposes the
translated coefficient formula near the identity on the **Levi** family,
with a locally constant character multiplier. It is important to allow
the two loci to differ. For the diagonal torus in $\mathrm{GL}_2$, a
Levi central translation by $\operatorname{diag}(u,1)$ can send the
regular element $\operatorname{diag}(u^{-1},1)$ to the identity, even for
$u\ne1$ arbitrarily close to one. No fixed neighborhood of translations
preserving every ambient regular index is needed.

## Equisingularity and transfer

Over a field extension $F\to K$, `ClassData` supplies an affine group
scheme locally of finite type, a closed representable Levi subgroup
functor and automorphisms $y_c$. The equisingular condition is containment
in the Levi of the neutral component of the fixed subgroup of $y_c$.
The torus translations are given on tests with their orbital formulas.
They act continuously on classes for each translation. `ShiftWeights`
and `ShiftRepresentatives` give the Lie weight projections and the
comparison of differentials at translated representatives.

`ClassTransportStatement` gives support control and detection for the
ambient family. The support condition is inherited by restriction and
detection uses density of this smaller locus. Density passes to the larger
locus, where the translation formula applies. The statement also gives
`GeometricShifts`, including commutation of the transpose with translation
near one, and equisingular support in general position for each stable
geometric distribution.

## Weighted identity

`SemisimpleIdentityStatement` assumes the regular scalar identity for the
specified induced family. At a member of the family it requires
`ClassData.LocalExpansions`, namely finite source local test quotients
and, on the equisingular locus, finite stable local test quotients and
the ordinary expansion and vanishing inputs of `LocalComparison`.
`ClassShifts` includes the root and deformation hypotheses from
`Deformations`, with the shifts now acting by transposition of orbital
translations. With these hypotheses the asserted equality is
$$
 \sum_{q'} i(q')\,s_{q'}(\delta)=r(T^*\delta)
 \qquad\text{for every }\delta\in\sum_{c\in C}D_c^{\rm st}.
$$
Here $D_c^{\rm st}$ is the dual of the local test quotient at $c$ inside
the dual of the stable orbital quotient. The index $q'$ ranges over the
induced elliptic lifts and $i(q')$ is the center index ratio. The
transport assertion supplies the support and commutation inputs of the
geometric extension, so these are conclusions at the class level.

This is derived from C. Mœglin and J.-L. Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1 (2016), I.5.1 pp. 119–120, I.5.4
pp. 129–130, II.1.2 p. 185, II.2.6 pp. 267–270 and II.4.1–8 pp. 300–309
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The class maps, automorphisms, transfer rows and analytic hypotheses are
inputs. Their realization for the unramified data under I.6.1(1)–(4) and
(Hyp), in the scope described in `GeometricExtension`, is separate.
