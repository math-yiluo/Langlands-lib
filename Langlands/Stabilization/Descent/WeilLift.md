# Lifting the quotient cocycle on the global Weil group

`DescentChart.KernelModel.global_lift` proves the `HasLift` conclusion
used by `DescentFibre.Model.lift` in the global arithmetic setting. The
source is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, VII.6.4, pp. 841–842, citing R. P. Langlands, *Stable conjugacy:
definitions and lemmas* (1979), p. 719, equation (1)
(`langlands-1979-stable-conjugacy-definitions-lemmas`). The latter is
surjectivity on **continuous first cohomology** for the indicated sequence
of complex tori.

## Hypotheses and scope

Write \(T\) for the chart torus, \(q:T\to A\) for the quotient by the
connected fixed torus, and \(K=\operatorname{Hom}(M,\mathbb C^\times)\)
with the evaluation topology, for a finite free integral lattice \(M\).
The Weil group is identified topologically with the group of an arithmetic
Weil map system. Its action factors through a finite discrete quotient
\(\Gamma\) coming from the absolute Galois group. The action on \(K\)
comes from lattice automorphisms.

`KernelModel` requires a continuous equivariant identification of \(K\)
with the kernel via an embedding \(\iota\), continuous matrix and quotient
maps, and a continuous homomorphic section \(s\) of \(q\). Only the
embedding has to intertwine the actions. Such a section in complex torus
coordinates corresponds to splitting the exact sequence of free lattices
as abelian groups. This module takes the presentation as input.

For a continuous cocycle \(f=q\circ t\) the proof produces a crossed
homomorphism \(u\) with continuous matrix image and \(qu=f\) pointwise.
It does not impose boundedness, compact image conditions, or prescribed
inertia representatives. In particular the use of a lift on inertia at
p. 842 and the local character tests in VII.6.5–6 require separate
arguments.

## Construction

The proof uses `Endoscopy.TwistedTransferFactor.globalZPairLift` for the
coinduced torus \(K^\Gamma\) with right translation. Its quotient by the
orbit of \(K\) has normalized coordinates
\(P(x)(a)=x(a)/(a\cdot x(1))\). A cohomological lift may differ from the
specified cocycle by the coboundary of a normalized function \(d\).
Viewing \(d\) itself as a function in \(K^\Gamma\) gives a preimage. The
coboundary of this preimage corrects the lift continuously.

Define \(r\) by \(\iota r(x)=x/s(qx)\). This is a continuous retraction
onto \(K\). The homomorphism \(b(x)(a)=r(a\cdot x)\) is equivariant and
maps the kernel to the orbit of \(K\), so \(Pb\) factors through \(q\).
Thus \(Pb(s(f))\) is a cocycle. Lift it exactly to a cocycle \(g\) in
\(K^\Gamma\) as above. For \(z=s(f)\), set

\[
  u(w)=z(w)\,\iota\left(g(w)(1)/b(z(w))(1)\right).
\]

Equality of normalized functions gives \(bu=g\), while \(qu=f\).
The two maps jointly detect equality since evaluation of \(b\iota\) at
one is the identity. The two cocycle laws therefore give the cocycle law
for \(u\). This is `KernelModel.exact_lift`. In `global_lift` the
coboundary parameter in `DescentChart.HasLift` can consequently be one.
