# Automorphic occurrence for a nonzero coefficient vector

`HeckeVectorOccurrenceStatement` relates the automorphic families of
Arthur, *The Endoscopic Classification of Representations*, §3.3,
pp. 137–140, to the identity on pairs in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.8.1 (2),
p. 1241. This is a deduction for the adelic spectrum and Hecke models.

Take a Hecke stage \(X\), the test chart `X.TestChart T K` and
`HeckeTransferred.Alignment X B d`. Thus the central test subgroup is
trivial, the twists, compacts and levels agree as in
[HeckeTestChart](HeckeTestChart.md), the base contains the ramification
set, the transfer rows use the target Hecke spectrum of \(X\), and every
representation of nonzero coefficient has a continuous central character
trivial on rational central elements. Assume the spectral identity
`B.SpectralIdentity d` and the realization `FromForms` of each such
representation in the chosen automorphic model \(O\). The latter is the
automorphic subquotient input of [HeckeConstituent](HeckeConstituent.md).

Fix \(V\) containing `X.V` and a pair \((\nu,c)\) with nonzero coefficient
vector `S.part d V ν c`. There is a unique family realizing \(c\) that
belongs to `X.U.CAutAt O V` and occurs in every automorphic subquotient
equipped with a `CoreMap` for any index where that vector is nonzero.
This applies before evaluation on a test, including when contributions
cancel in the trace. Uniqueness is for the family of outside classes.
Several representations may have these labels.

## Lifting a fixed vector

Let \(U\) be the compact subgroup at the places outside \(V\), embedded
with identity components elsewhere. For a contributing representation
\(\pi\), the spherical label provides a nonzero \(U\)-fixed vector \(x\).
Choose a continuous complex linear functional \(\ell\) with \(\ell(x)=1\).
By continuity of the action and compactness of \(U\), some neighbourhood
of \(x\) consists of vectors \(y\) satisfying
\[
  \operatorname{Re}\ell(\pi(k)y)>0\qquad(k\in U).
\]
The test-generated core is dense, so choose such a \(y\) in the core.

Lift \(y\) to a form \(f\) in the numerator of the given subquotient.
Finite level makes the orbit map on \(U\) locally constant. Its image is
finite by compactness. Sum the distinct translates of \(f\). This sum
lies in the numerator and \(U\) fixes it because each element permutes
the orbit. The real part of \(\ell\) on its image under the `CoreMap`
is positive by finite equivariance, so the sum survives in the quotient.
This proves the simultaneous fixed vector assertion in `OccursIn`.
`HeckeConstituent.eigen_mod` gives the local double coset equations on
every vector fixed at the respective place.

## The family of classes

`HeckeTransferred.realized` supplies a family for the nonzero part,
and `HeckeSupported.unique` uses separation by spherical eigenvalues
outside the base. `HeckeTransferred.compatible` identifies the central
values. `HeckeSupported.part_twisted` uses the transfer on Frobenius
classes to obtain the twisting condition. Taking one contributing index
and its given realization proves automorphy. The lifting argument applies
to each contributing index and each realization separately.
