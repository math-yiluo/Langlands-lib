# Spherical Whittaker rank one in degrees one and two

`KPThetaSphericalWhittakerRankOneKFiniteSmallDegreeStatement` restricts
`KPThetaSphericalWhittakerRankOneKFiniteStatement` to $n\leq 2$. The degree
is nonzero, so the two possibilities are $n=1$ and $n=2$. The definition
uses the same `KPThetaSphericalWhittakerRankOneKFiniteProperties` for each
cover of $\mathrm{GL}_{r+1}$ and every allowed rational lift arising from the
specified number field data. In particular there is no restriction on the
real places of the field.

Take the exceptional Eisenstein data and the residue $\theta$ on
`kpArchimedeanFiniteEisensteinSections`. Assume the local Whittaker rank
is one for every specified realization at every finite place with $|n|_v=1$.
Fix a finite set $S$ of finite places containing all those with $|n|_v\ne 1$,
realizations $R_v$ there and a nontrivial continuous additive character of
the adeles trivial on the field. There is a common complex linear form $L$
on $\bigotimes_{v\in S}V(R_v)$. For every linear map $T$ into the span of
the residues intertwining the covers at $S$ with right translation and
having values fixed by the lifted level away from $S$, and every adelic
cover element $e$ with trivial projected coordinates at $S$ and integral
projected coordinates at the remaining finite places, there is a scalar $a$
with

$$ W_\psi(Ty)(e)=aL(y)\qquad\text{for all }y. $$

The assertion allows zero coefficients. It is the spherical, compact-finite
specialization in low degree of the factorization used by Kazhdan and
Patterson, *Metaplectic forms*, §II.2, proof of Theorem II.2.5(b), p. 126
(see also p. 123 on archimedean uniqueness). The degree restriction isolates
the cases that can occur when the field contains a primitive $n$-th root
and admits a real embedding. The formulation with intertwiners keeps the
common form independent of both $T$ and $e$.
