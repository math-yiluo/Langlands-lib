# Conjugation and change of parabolic for induced twisted traces

`parabolicConjugation` proves `ParabolicConjugation` for an arbitrary admissible representation and an endomorphism satisfying the stated intertwining law.

Write $k$ for the first normalized constant term, $s(m)=E.f(m)E.a$ and $c$ for the ratio of the pushforward of the first Levi Haar measure under $E.f$ to the second Levi measure. `parabolicConjugationReduction` identifies the transported trace of $k$ with the original trace of the test $g$ given by
$$
g(s(m))=c\,\omega(x)k(m).
$$
This change of variables accounts for the endomorphism $\omega(x)\pi(E.a)A$.

`transportConstantTerm` puts the difference of $g$ and the second constant term in the regular orbital kernel. It uses a translated Iwasawa formula, allowing the two compact subgroups to differ. The theorem `twistedSingularOrbital` gives convergence of singular orbital integrals and their vanishing on this kernel. The implication `twistedDensity_of_singular` then gives twisted density. Applying density to the covariant trace on the second Levi kills the difference. This proves equality of the two induced distributions on every ambient test function.
