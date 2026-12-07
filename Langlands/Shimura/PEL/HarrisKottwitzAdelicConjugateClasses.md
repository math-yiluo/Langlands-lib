# Rational classes in an adelic conjugacy class

Let \(G\) be a group scheme over a number field \(F\) and \(x\) a rational
section. `AdelicallyConjugateClasses x` is the set of rational sections \(y\)
that are conjugate to \(x\) over an algebraic closure \(\overline F\)
(`IsConjOnCover` for the cover \(\operatorname{Spec}\overline F \to
\operatorname{Spec}F\)) and by an adelic point (`IsConjAdelic`), modulo
conjugacy by rational points.

Suppose \(G\) is separated and quasi-compact over \(F\) and the centralizer of
\(x\) is represented by a smooth geometrically connected group scheme
\(I \to G\).

- `adelicallyConjugateClassesEquivLocallyConjugateClasses` identifies
  `AdelicallyConjugateClasses x` with `LocallyConjugateClasses x`, the
  corresponding quotient for sections conjugate to \(x\) over \(\overline F\)
  and over every completion. For a section conjugate to \(x\) over
  \(\overline F\), `isConj_adeles_iff_isConjAtEveryPlace` makes the two
  defining conditions equivalent. Both quotients use rational conjugacy, so the
  equivalence of the representing subtypes descends to the quotients.
- `adelicallyConjugateClassesEquivRelativeHasseKernel` composes this with
  `locallyConjugateClassesEquivRelativeHasseKernel`, giving a bijection with
  the relative Hasse kernel `NumberFieldHasseKernel.Relative` of
  \(I \to G\), that is, with \(\ker[\ker^1(F, I) \to \ker^1(F, G)]\).

## Source

Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275
(1986), §9.6, printed p. 394, equation (9.6.2): for a semisimple element
\(\gamma\) contributing to (9.6.1), with \(I\) its connected centralizer, the
number of terms of the second sum in (9.6.1) indexed by
\(G(\mathbb A)\)-conjugates of \(\gamma\) is
\(|\ker[\ker^1(F, I) \to \ker^1(F, G)]|\). There \(G\) is connected reductive
with simply connected derived group, the terms are the rational conjugacy
classes in the stable conjugacy class, and \(I\) equals the full centralizer.
`adelicallyConjugateClassesEquivRelativeHasseKernel` gives the corresponding
bijection for a separated quasi-compact group scheme over a number field. It
starts from a rational section and its geometric conjugacy class, and assumes
that the full centralizer is represented by a smooth geometrically connected
group scheme. It states a bijection of sets and makes no finiteness assertion.
