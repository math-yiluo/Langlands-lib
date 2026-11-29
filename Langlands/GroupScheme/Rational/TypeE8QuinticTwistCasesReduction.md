# Quintic cocycles of type \(E_8\) after the solvable \(\{2,3\}\)-compositum: two cases

Let \(K\) be a totally complex number field and \(C\) the compositum, inside the separable
closure of \(K\), of the finite solvable Galois extensions of \(K\) whose degrees have prime
factors in \(\{2,3\}\) (`solvableTwoThreeClosure`). Let \(G\) be a quasi-split, simply
connected, absolutely almost-simple group of type \(E_8\) over \(K\) and \(\xi\) a cocycle of
\(G\) on a Galois cover \(\operatorname{Spec} L\to\operatorname{Spec} K\) of degree five.
`TypeE8QuinticVanishingAfterSolvableTwoThreeBaseChangeStatement` asserts that the scalar
extension of \(\xi\) to \(C\) is trivial. This module reduces it to two statements, according
to whether the twist of \(G\) by \(\xi\) is anisotropic over \(C\) or not.

## Statements

* `NumberFieldTotallyComplexTypeE8IsotropicTwistVanishingStatement`: for a totally complex
  number field \(K\), a group \(G\) as above, a cocycle \(\xi\) of \(G\) on a finite Galois
  field cover of \(K\) of any degree and a twist \(H\) of \(G\) by \(\xi\) acting by
  conjugation (an affine group \(H\) with a family of local isomorphisms from \(G\) whose
  discrepancy is \(\xi\)): if \(H\) contains a closed copy of \(\mathbb G_m\), then \(\xi\)
  is trivial.
* `TypeE8QuinticAnisotropicTwistVanishing F`, for a field \(F\): for a quasi-split, simply
  connected, absolutely almost-simple group \(G\) of type \(E_8\) over \(F\), a cocycle
  \(\xi\) of \(G\) on a Galois field cover of \(F\) of degree five and a twist \(H\) of \(G\)
  by \(\xi\) acting by conjugation: if \(H\) is anisotropic, then \(\xi\) is trivial.
* `TypeE8QuinticTwistCasesReductionStatement`: the first statement, together with the second
  for the field \(C\) attached to every totally complex number field \(K\), implies
  `TypeE8QuinticVanishingAfterSolvableTwoThreeBaseChangeStatement`. It is proved by
  `typeE8QuinticVanishingAfterSolvableTwoThreeBaseChange_of_twistCases`.

This file does not prove the first two statements; they are the hypotheses of the third.

## Proof

Let \(H\) be the twist of \(G\) by \(\xi\) over \(K\) given by `finiteGaloisTwistExistence`,
with its family \(\varphi\) of local isomorphisms. It becomes isomorphic to \(G\) over \(L\),
so it is simply connected, hence smooth and of finite presentation. By
`conjugationTwistScalarExtension`, for every extension \(F\) of \(K\) and every field \(N\)
over \(F\) and \(L\), the scalar extension \(H_F\) is the twist of \(G_F\) by the scalar
extension of \(\xi\) to the cover \(\operatorname{Spec} N\to\operatorname{Spec} F\).

*Anisotropic case.* If \(H_C\) is anisotropic, the hypothesis over \(C\) applies to \(G_C\),
which is again quasi-split, simply connected, absolutely almost simple of type \(E_8\), to
the given cover of \(C\) of degree five, and to the twist \(H_C\).

*Isotropic case.* Otherwise \(H_C\) contains a closed split torus of positive dimension, and
a coordinate cocharacter of it is a closed copy of \(\mathbb G_m\) in \(H_C\). By
`solvablePrimeClosureSplitLine` there is a finite solvable Galois stage \(E\subseteq C\) of
the compositum such that \(H_E\) contains a closed copy of \(\mathbb G_m\). The field \(E\)
is a totally complex number field, \(G_E\) keeps the properties of \(G\), and the compositum
\(N=E\cdot L\) inside the separable closure of \(K\) is a finite Galois extension of \(E\).
The hypothesis for isotropic twists over \(E\) gives the triviality of the scalar extension
of \(\xi\) to the cover \(\operatorname{Spec} N\to\operatorname{Spec} E\); this is why that
hypothesis is stated for finite Galois covers of every degree. Hence the base change of
\(\xi\) to \(E\) is trivial (`GaloisCocycle.isTrivial_baseChange_of_scalarExtension`), so is
its base change to \(C\), because \(K\to C\) factors through \(E\)
(`Cocycle.isTrivial_baseChangePullback_of_factor`), and so is the restriction of the latter
to the given cover of \(C\), which is the scalar extension of \(\xi\) to \(C\).

## Origin

In Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, printed p. 393,
the proof that \(H^1(L/E,G_0)\) is trivial over the maximal solvable \(\{2,3\}\)-extension
\(E\) of the ground field starts with this dichotomy: if the twist is isotropic over \(E\),
Proposition 6.22 (printed p. 378) applies, and otherwise Theorem 6.30 and Proposition 6.25
are used. The source applies Proposition 6.22 over the infinite extension \(E\) itself. Here
the isotropic case is instead brought back to a number field: only cocycles coming from the
ground field are considered, and the closed copy of \(\mathbb G_m\) is defined over a finite
stage of the compositum, so that the isotropic input is needed only over totally complex
number fields.
