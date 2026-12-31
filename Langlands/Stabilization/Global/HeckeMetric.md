# Twisted comparison on one shell of infinitesimal characters

Arthur, *The endoscopic classification of representations*, §3.1, p. 123,
uses the length of the imaginary part of the infinitesimal character.
See also the choice of normalization on p. 132, (3.2.3) on p. 134
and Hypothesis 3.2.1 on p. 137. The pair comparison comes from
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
II, X.8.1 (2), p. 1241. `HeckeMetricStatement` isolates the passage
between the two decompositions for the [twisted system](HeckeTwisted.md).
It gives a criterion in terms of the metric on related infinitesimal
characters.

## Which comparisons are needed

Let \(N\) be the ambient system of norms, \(d\) the semi-finite
coefficients on the adelic spectrum \(S\), and \(B\) the endoscopic
family. At a finite level \(V\) and a radius \(t\), `HeckeMetric.AtShell`
asks for the scalar equalities
\[
 \operatorname{tr}_S(S.\mathrm{part}(d,V,\nu,c))(f)
   = \operatorname{tr}_S(B.\mathrm{atPair}(V,\nu,c))(f)
 \qquad (\|\operatorname{Im}\nu\|_N=t)
\]
for every outside character \(c\) and every test \(f\) with the unit
outside \(V\). The unit condition is stronger than bi-invariance at
the level. `atShell` obtains these equalities directly from
`B.SpectralIdentity d` when \(V\) contains the ramification set.
The single-radius conclusion needs the scalar equalities only for
this \(t\), on all levels containing both prescribed sets of places.

For each source take a
[restriction metric](../Ordinary/Spectral/RadiusMetric.md).
For a pair of infinitesimal characters related by central restriction,
the two charts must admit representatives with the same real
coefficients in lists of vectors with equal Gram matrices. This
allows different ambient dimensions. It implies equality of the two
lengths on the relation. In particular the destination assigned to
a source character outside the relation need satisfy no length
condition when its trace vanishes on every matching test.

## Passage to Hecke tests

`at_test` uses `B.Inputs N` from spectral stabilization, the
semi-finiteness of \(d\), and the scalar comparison. For each \(\nu\)
on the shell, the outside-unit expansion sums over \(c\) for \(d\)
and for the endoscopic coefficients. The decomposition of the latter
identifies their terms with `B.atPair`. Summing the resulting
equalities over the shell identifies the two pieces. The fixed-radius
formula expands the second piece over the finite set \(B.E(V)\).
`RestrictionMetric.on_match` converts each transported trace to the
source trace at \(t\). Indeed a nonzero source trace on a matching
test forces the assigned destination to be related, by the support
and comparison conditions on the transfer rows. A zero trace
contributes zero for either choice of shell.

The normalized Levi family \(H\) and the linear forms \(L_t\) are
linked by `Covers`. For each global Hecke test this supplies a level,
a joint realization of the trace formula and the pair labels, matching
spectral and Hecke transfers, and [ordinary alignment](HeckeOrdinarySum.md)
at the active sources. `at_level` uses the joint trace and pair sum to
identify \(L_t\) on the given test. The ordinary diagram must satisfy
`Inputs`. Its recursive alignment retains the size conditions on the
ordinary steps. The restriction metrics here concern the outer twisted
transfer.

For an admissible Hecke system, `comparison` passes from the chosen
matches to all matches by stability of the ordinary residual forms.
At an inactive datum the orbital image vanishes, so every match has
stable value zero. Conversely a family matching on the finite active
set extends by zero. Thus `Identity` includes existence of global
matches, a `HasSum` over all representatives, the support assertion,
and the finite formula at every allowed Hecke level. The central
subgroup and its character are trivial.

The statement also gives [the coefficient identifications](HeckeFromMW.md)
under the model, Cartan and character module conditions in the twisted
system, including the component order and the factor relating the
Mœglin–Waldspurger and Kottwitz–Shelstad coefficients. Finally, with
the full spectral identity and a Hecke expansion `ExpandsAt` of
\(L_t\) for every \(t\geq 0\), it gives `Stabilizes` with those
expansions and the ordinary stable reductions. The spectral identity,
admissibility and the covering realizations remain inputs to this
last assertion.
