# Harish-Chandra's regularity theorem for irreducible unitary characters

`Langlands.Archimedean.HarishChandraRegularCharacterStatement` states
Harish-Chandra's regularity theorem for the characters of irreducible unitary
representations of a real Lie group \(G\) of the Harish-Chandra class. For
every maximal compact subgroup \(K\), every left Haar measure \(\mu\) and every
irreducible unitary Hilbert representation \(\pi\) admissible on \(K\), there
is a function \(\Theta : G \to \mathbb{C}\) such that for every smooth
compactly supported test \(f\) the operator \(\pi(f)=\int_G f(g)\pi(g)\,d\mu(g)\)
is trace class with
\[
\operatorname{tr}\pi(f) = \int_G f(g)\,\Theta(g)\,d\mu(g),
\]
and \(\Theta\) is continuous on the regular set of Harish-Chandra. The file
states the theorem and does not prove it.

## The group and the representations

The group hypotheses are those of
`Langlands.Archimedean.HarishChandraTemperedCharacterDensityStatement`, except
that the centre need not be compact: \(G\) is a Hausdorff, second countable
real Lie group modelled on a finite-dimensional space with a boundaryless model
with corners, with its Borel structure, satisfying `IsHarishChandraClass`.
Maximality of \(K\) is expressed by inclusion among compact subgroups. The
model space, the chart space, the group and the Hilbert space of \(\pi\) have
independent universes.

The representations are the structures
`IrreducibleUnitaryHilbertRepresentation G K`: jointly continuous unitary
actions on complex Hilbert spaces, topologically irreducible and admissible on
\(K\). The operator \(\pi(f)\) is `integratedAction`, defined on each vector by
the Hilbert-space-valued Bochner integral `integratedAction_apply`; trace class
and trace are `IsTraceClass` and `operatorTrace`.

## The regular set

`IsHarishChandraRegular I γ` says that the generalized eigenspace of the
tangent adjoint operator \(\mathrm{Ad}(\gamma)\) for the eigenvalue \(1\),
whose dimension is `adjointGeneralizedFixedDimension I γ`, has the least
dimension among all elements of \(G\). For a group of the Harish-Chandra class
this least dimension is the rank \(l\) of the Lie algebra, and the set of such
elements is Harish-Chandra's regular set \(G'\), the set where the coefficient
\(D(\gamma)\) of \(t^l\) in \(\det(t+1-\mathrm{Ad}(\gamma))\) does not vanish.
The theorem
`IsRegularSemisimple.isHarishChandraRegular` records that the regular
semisimple elements of `IsRegularSemisimple`, which in addition have
semisimple adjoint operator, belong to this set. For the groups of the
Harish-Chandra class the two sets agree, since regular elements are
semisimple; the statement does not use that fact.

## The character function

`IrreducibleUnitaryHilbertRepresentation.IsRegularCharacterFunction I μ Θ`
has three clauses:

- \(\Theta\) is continuous on the set of `IsHarishChandraRegular` elements, as
  a function restricted to that set;
- whenever a central element \(z\) acts by a scalar \(c\), so that
  \(\pi(z)=c\cdot 1\), the function satisfies \(\Theta(zg)=c\,\Theta(g)\) for
  every \(g\in G\);
- for every smooth compactly supported test \(f\) the product \(f\Theta\) is
  \(\mu\)-integrable, \(\pi(f)\) is trace class, and its trace is
  \(\int_G f\Theta\,d\mu\).

The function is determined by the third clause up to a \(\mu\)-null set. In
Harish-Chandra's theorem it is real analytic on \(G'\), whose complement is
null, and the second clause holds on \(G'\) by continuity; since \(G'\) is
stable under central translation, setting \(\Theta=0\) off \(G'\) gives a
function satisfying the second clause everywhere. Conjugation invariance and
real analyticity are not part of the statement.

## Sources

Knapp (1986), Chapter X, treats linear connected reductive groups.
Theorem 10.2 (printed pp. 333–334) shows that every irreducible
unitary representation has a global character: \(\pi(f)\) is trace class for
every smooth compactly supported \(f\), and \(f\mapsto\operatorname{tr}\pi(f)\)
is a distribution. Section X.5 (printed pp. 355–356) states Harish-Chandra's
theorem that irreducible characters are given by locally integrable functions
real analytic on the regular set, and Theorem 10.25 (printed p. 356) proves
the analyticity on the regular set. Harish-Chandra proved the theorem in
"Invariant eigendistributions on a semisimple Lie group", Trans. Amer. Math.
Soc. 119 (1965), 457–508; the groups of the Harish-Chandra class are those of
Varadarajan, Harmonic Analysis on Real Reductive Groups, Lecture Notes in
Math. 576 (1977), Part II, §1.1, used by `IsHarishChandraClass`.
[Knapp (1986), Theorem 10.2 and §X.5](https://press.princeton.edu/books/paperback/9780691090894/representation-theory-of-semisimple-groups)
