# Smooth contragredience preserves support size

`Connected.RankDualStatement` asserts that the actual smooth dual of a
finite-length representation of support size $t$ still has finite length
and support size $t$. The field is any nonarchimedean local field and the
group is connected reductive. The maximal split torus and the generic
cocharacter are fixed. The assertion covers all $t$, including zero. It
allows the cuspidal representations occurring in the support to change.
It does not assert that contragredience fixes an inertial class.

This is the rank preservation needed to form the two covariant composites
on a single category in the finite-length connected setting of
Cheng–Kaletha, *The Aubert and Bernstein involutions for disconnected
groups*, arXiv:2607.10660v1, proof of Proposition 3.8.3, p. 43. It is an
internal formulation using `rationalFiniteRank` and
`rationalFiniteLengthContragredient`. Finite length of the image follows
from the codomain of that functor. The remaining content concerns all
irreducible subquotients of its value. This file states the assertion.
