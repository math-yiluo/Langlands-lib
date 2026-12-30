# The mixed regular term of the geometric splitting

`MixedDescent.Statement` evaluates the contribution of a rational strongly
regular class of the selected proper Levi in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.2, pp. 1228–1229.
It combines the definition of \(h^f_V\) on p. 1228 with the single weighted
factor in (2) on p. 1229. It is a derived implication for the part of the
calculation after descent to that expression.

## Places and tests

Lean writes `V` for the finite places of the level and includes every
infinite place separately. The number field, twisted adelic groups and proper
Levi map are those of `FiniteEpsilon.Family`. At the finite places, `Applicable`
requires a representative supported on the regular locus at one place and
relative cuspidality at two distinct places. The domain of the local tests
already imposes the exceptional set restrictions. This covers the case where
all three conditions can be imposed at finite places.

At each infinite place `Infinity` supplies a real presentation of the Levi
points by a topological group isomorphism respecting the twist, and the
character from the single-place inclusion in the adeles. At a complex place
the real presentation must be supplied as well. It uses the compact expansion
system of `RealInsertion`, an associated Levi component and a supplied linear
constant term into that component's compact quotient. The hypothesis on `j`
identifies it on representatives with the inclusion into the almost compact
quotient. The geometric construction of the constant term and its compatibility
with an adelic test are separate inputs to an application.

A `Class` uses one rational strongly regular point of the Levi. All local
coordinates are base changes of that point. At infinity one also needs the
regular loci and decompositions of the orbital distributions under transfer.
The statement assumes the finite realization of VIII and the compact links,
density and quotient results of V and IX in `RealInsertion` (in particular
the subtraction of IX.8.3, pp. 1116–1117). It derives existence and uniqueness
of the family of linear forms on the real almost compact quotients which give
the twisted orbital integrals on representatives.

## Formula and normalization

Write \(c_v\) for the constant term in the almost compact quotient and
\(e_v\) for epsilon at the local test. In the tensor product of the finite
and infinite tensor spaces `Infinity.h` is
\[
  \left(\sum_{i\in V} e_i\otimes\bigotimes_{j\ne i}c_j\right)
       \otimes\bigotimes_{v\mid\infty}c_v
  +\bigotimes_{i\in V}c_i\otimes
       \left(\sum_{v\mid\infty} e_v\otimes\bigotimes_{w\ne v}c_w\right),
\]
where each changed factor stays in its indexed slot. `Class.orbital` is the
linear form multiplying the local orbital evaluations with their given orbit
measures and characters. No extra measure factor occurs. Let \(o_v\) denote
the ordinary Levi evaluation of the compact constant term and \(D_v\) the
ordinary invariant weighted value minus the endoscopic one. Then `Class.split`
satisfies
\[
 \sum_{v\in U\sqcup W}D_v\prod_{w\ne v}o_w
   = -\operatorname{orbital}(h^f_V),
\]
with the product over the other places of the full level. Here \(U\subseteq V\)
and \(W\) is a subset of the infinite places. Off these sets assume local
agreement on the finite rows and zero discrepancy at the given infinite
points respectively. This permits restriction to the places of equal split
rank in X.7.2 once the requisite local descent is known. Taking the full sets
requires no such agreement. The minus sign records that epsilon evaluates
to endoscopic minus ordinary. Weyl weights, the units outside the level and
the global class coefficients enter the subsequent geometric summation.
