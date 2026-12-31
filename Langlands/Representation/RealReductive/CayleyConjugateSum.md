# Conjugates of the summands of a generating restriction

Throughout this page an orthogonal sum or decomposition means
`IsOrthogonalSumOf`. It is a finite decomposition into irreducible Hilbert
representations by equivariant isometries whose images are mutually
orthogonal and span the whole space.

Let $H$ be a normal subgroup of $G$, let $(\delta_a)_{a\in\iota}$ be any
family of representations of $H$, and let $\kappa$ be finite.
`HilbertRepresentation.HasConjugateSum π δ κ` means that the restriction
of $\pi$ to $H$ splits as an orthogonal sum indexed by $\kappa$. Each
selected summand $\delta_a\circ\operatorname{Ad}(g)$ is irreducible, with
$\operatorname{Ad}(g)(h)=ghg^{-1}$ for some $g\in G$. The labels and the
conjugating elements may repeat.

## Generating subrepresentation

Suppose $\pi$ is unitary and `π.IsGeneratingRestriction ρ` in the sense of
`CayleyComponentGeneration`. Suppose $\rho$ splits as a finite orthogonal
sum of irreducibles $\delta_a$ and $\pi|_H$ has a finite orthogonal
decomposition into irreducibles $\tau_b$ indexed by $\kappa$.
`IsGeneratingRestriction.hasConjugateSum` supplies a decomposition of
$\pi|_H$ by conjugates of the $\delta_a$ on that same index type $\kappa$.
The two given decompositions may use Hilbert spaces in different universes.

For each summand $\tau$ of $\pi|_H$ with embedding $b$, consider the adjoint
$b^*$ and the embeddings $A_a$ of the $\delta_a$ in $\pi$. If every
$b^*\pi(g^{-1})A_a$ were zero, the kernel of $b^*$ would contain all the
translates of $\rho$. Generation would imply $b^*=0$, contradicting
$b^*b=1$ on a nonzero space. A nonzero such entry is an intertwiner from
$\delta_a\circ\operatorname{Ad}(g)$ to $\tau$. The unitary irreducible
intertwiner lemma gives an isometric equivalence. The proof uses this
argument for each summand, then changes all the models by
`IsOrthogonalSumOf.of_summandIsometries`.

## Fineness under conjugation

For the identity component of a real reductive group,
`IsFineComponentLimit.conjNormal` proves that a fine component limit stays
fine for every ambient conjugate. The existence of a compact Cartan gives
the full norm-one condition on the component. The compact representative
and limit transport in `IdentityComponentCompactConjugation` and
`IdentityComponentLimitConjugation` give a limit at the transported Cartan
and transported parameter. The root correspondence preserves pairings by
`IdentityComponentCartanConjugation`.

The additional reflection check uses the formula for `rootReflection`.
The transported coroot vector is the adjoint image of the original one,
so the Cartan equivalence intertwines the two reflections. If a group
element realizes the transported reflection, conjugating it back realizes
the original reflection in the full group. This rules out such a realization
at every singular root of the transported parameter.
