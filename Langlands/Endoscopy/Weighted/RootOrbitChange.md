# Splitting change on a symmetric orbit

This is the symmetric orbit calculation in the change of splitting
invariant of Kottwitz–Shelstad, *On splitting invariants and sign
conventions in endoscopic transfer*, §3.4, pp. 7–8. The scalar $x$ lies
in the multiplicative group of the fixed field of the sign involution.
The homomorphism $\chi$ on this group has the relative norms as kernel.

`Coroot.classMap` maps the torus complex in degree zero to the ambient
complex by evaluating the geometric points of the orbit torus and taking
the product of coroots. `inversion_cycle` verifies the cycle condition
for the pair consisting of the product on the inversion set and $1$.
It uses the connecting cocycle of $x^{-1}$, which is locally constant.

`pair_change` assumes adjointness of this map with the [projection onto
the dual orbit torus](RootOrbitProjection.md) for the arithmetic Tate
pairing and the given ambient pairing. The Weil group has dense image in
the Galois group. If the dual cycle evaluates nontrivially on one signed
coroot, the pairing of the inversion cycle with that cycle is $\chi(x)$.
Indeed a Galois element carries the chosen embedding to its opposite,
so its coordinate cocharacter is reversed. The projected dual point
has the prescribed nontrivial value on that cocharacter. The [Tate
calculation](RootOrbitTate.md) now applies to the norm sequence.
