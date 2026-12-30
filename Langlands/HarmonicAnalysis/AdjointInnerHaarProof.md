# Adjoint inner automorphisms preserve Haar measure

`Langlands.HarmonicAnalysis.adjointInnerHaar` proves
[`AdjointInnerHaarStatement`](AdjointInnerHaarStatement.md). Let \(p:G\to H\)
be the adjoint quotient of a connected reductive group over a nonarchimedean
local field \(F\). Give \(G(F)\) its rational point topology and any Borel
measurable structure. For \(m\in H(F)\), write \(e_m\) for the action of
\(m\) on \(G(F)\). We prove \((e_m)_*dg=dg\) for every Haar measure \(dg\).

The map \(G(F)\to H(F)\) need not be surjective. The key is that some
positive power of \(m\) lifts. Its action preserves Haar measure by
unimodularity, and a positive real scaling factor whose power is one must
itself be one.

## Lifting a power over the base field

First consider a central isogeny \(q:D\to H\). In `central_power`,
`IsCentralIsogeny.exists_pow_eq_one_kernel` gives an integer \(N>0\)
annihilating the kernel on **every** test scheme over \(F\). For two such
points \(x,y\) of \(D\) with the same image, \(z=xy^{-1}\) lies in the
kernel. Centrality gives
\[
  x^N=(zy)^N=z^Ny^N=y^N.
\]
Thus the power map \([N]_D\) agrees on any pair of points over the same
point of \(H\). Since \(q\) is finite and faithfully flat, it is an effective
epimorphism. By `CocycleTorsor.exists_desc` there is an \(F\)-scheme
morphism \(b:H\to D\) with \(b\circ q=[N]_D\). Precomposing with \(q\)
now gives
\[
  (q\circ b)\circ q=q\circ [N]_D=[N]_H\circ q,
\]
so \(q\circ b=[N]_H\). In particular \(b(m)\) lifts \(m^N\). The proof
requires neither a smooth kernel nor a group homomorphism property of \(b\).

In `adjoint_power`, `derivedSubgroupRepresentability` gives the derived
subgroup \(d:D\hookrightarrow G\). Since \(H\) is semisimple,
`semisimplePerfect` identifies its derived subgroup with \(H\) itself.
The map \(p\) is surjective with central kernel, so
`IsDerivedSubgroup.isCentralIsogeny_map` makes \(q=p\circ d\) a central
isogeny. Applying the preceding argument gives \(g=d(b(m))\in G(F)\)
with \(p(g)=m^N\).

## The Haar character of the action

`continuous_act_point` evaluates the action at the identity morphism of
\(G\), after pulling \(m\) back to \(G\). Naturality identifies the action
on rational points with composition by the resulting scheme morphism.
`continuous_rationalPointMap` gives continuity, and the same argument
for \(m^{-1}\) gives continuity of the inverse.

The rational point group is locally compact, Hausdorff and second countable,
so the given Haar measure is regular. For the continuous automorphism \(e_m\),
Mathlib's `mulEquivHaarChar` uses the convention
\[
  c(m)\,(e_m)_*dg=dg.
\]
The action law gives \(e_{st}=e_s\circ e_t\). By `mulEquivHaarChar_trans`
and commutativity of the scalars, \(c\) is a homomorphism to the
multiplicative monoid of nonnegative reals.

For the lift above, `IsAdjointQuotient.innerAction_act_lift` identifies
\(e_{m^N}\) with \(x\mapsto gxg^{-1}\). Left translation preserves \(dg\).
For right translation, `rationalReductiveUnimodularity` gives triviality of
the modular character of \(G(F)\), using `rationalPoints_nonarchimedeanGroup`
and `standardCocharacter` for its remaining hypotheses.
`isMulRightInvariant_of_modularCharacter_eq_one` therefore gives right
invariance of \(dg\). Composing the two translations proves
\((e_{m^N})_*dg=dg\).

Consequently `mulEquivHaarChar_eq` and `haarScalarFactor_self` give
\(c(m)^N=c(m^N)=1\). Since \(N>0\) and \(c(m)\ge 0\), we get \(c(m)=1\).
The formula `mulEquivHaarChar_smul_map` now yields \((e_m)_*dg=dg\).
