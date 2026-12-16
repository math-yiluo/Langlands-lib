# Compact conjugation of inverse Cayley transforms

Let $a$ belong to the maximal compact subgroup and carry a Cartan
$\mathfrak b$ to $\mathfrak b'$. The root form is transported by
`cartanConjForms`, so its value on $\operatorname{Ad}(a)X$ is the original
value on $X$. In particular a real root remains real by
`isRoot_cartanConjForms_iff`.

`RealCartanRootTriple.conjByCompact` sends the positive vector and the
coroot through $\operatorname{Ad}(a)$. The bracket relations follow because
the adjoint action preserves brackets and commutes with the dagger for
compact $a$. In particular the compact direction $E-E^\dagger$ transforms
by the same map. Applying `mem_inverseCayleyCartan` in both directions now
shows that the inverse Cayley Cartan of the new triple is the conjugate of
the original inverse Cartan. This uses the explicit description as the sum
of the root kernel and the compact direction.

`vanishesOnRegularCartan_of_common_inverse` applies this equivariance to a
function invariant under conjugation on the regular set. If the inverse
Cartan is compact, `exists_conjSubalgebra_eq_of_isCompactCartan` carries it
to a prescribed compact Cartan. Hence vanishing for all triples with that
prescribed inverse implies vanishing on the original regular Cartan by
`VanishesOnRegularCartan.of_conj`.
