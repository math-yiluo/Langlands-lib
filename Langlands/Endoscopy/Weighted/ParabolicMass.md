# Comparing parabolics on a compact part of the orbit

`ParabolicMassStatement` gives a sufficient condition for the positive
mass estimate of `PolynomialMass` in the setting of the parabolic
substitution of Arthur, *The local behaviour of weighted orbital
integrals*, §6, pp. 251–252. Its model is the comparison of successive
ratios in §4 (4.1)–(4.3), pp. 240–241, for use in the weight limit of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol.
1, II.1.5, pp. 194–196. The module states two implications without proof.
In particular it assumes the single factor limits and the representation
of the product on the test region.

## Uniform containment in a set of finite measure

A `ParabolicMotion` consists of the data of `ParabolicMeasures` and Levi
points $p_b$ with fixed stabilizing subgroups $A,H$. The Jacobian is
$a_b$ eventually. The whole Levi orbit map at $p_b$ must eventually
be a left translate of a fixed orbit map at $y$ by some element of a
fixed compact set in $M$. Central translation near the identity is the
intended example. `locallyFinite` asks for finite Levi quotient measure
on the preimages of compact sets under the orbit map at $y$.

In `factor`, a measurable ratio on $H\backslash G$ agrees almost
everywhere in the Iwasawa parameters with a measurable function on
$A\backslash M\times U$ evaluated after the commutator substitution.
The latter function tends to a strictly positive finite value almost
everywhere for the fixed marginal measure. The first clause of the
statement gives `InChart` for each compact ambient region $S$.
Indeed, the condition that the ambient orbit point belong to $S$ puts
the pair consisting of the shifted Levi point and the new radical
coordinate in the compact `ParabolicChart.conjPreimage S`, by the
orbit identity of `ParabolicComparisonStatement`. Project to each
factor and undo the compact family of left translations on the Levi.
The product of the resulting two compact sets pulls back to a measurable
set of finite measure by `locallyFinite` and finiteness of Haar measure
on compact sets. Use `pair` with the identity as coordinate map to
transport this containment and the factor identity to the joint measure.

## The product on a reference chart

The second clause concerns a finite family of such factors. All the
parabolic motions share the same ambient quotient measure, Jacobian and
ambient points. For the reference motion, take a measure preserving map
$f$ from its marginal to a measure $μ$ on $Z$ and a measurable $K⊆Z$ of
finite positive measure. `onRegion` asks that $W_b$ in these coordinates
agree with the product on the ambient quotient over $K$ almost everywhere
in the original parameters, eventually in $b$.

One can first work on the marginal itself. Choose a compact subset $E$
of $f^{-1}(K)$ of positive measure by regularity. The bounded translations
and compact subgroup put all orbit points over $E$ in a common compact
$S$ eventually, by continuity of the fixed orbit, the parabolic product
and conjugation. This gives `ProductChart` for $W_b∘f$ and $f^{-1}(K)$,
again using `pair` with the identity. Apply the first clause for this $S$
then `ProductMassStatement` and push forward by $f$. This yields
`PositiveMass` on $K$ without requiring injectivity of $f$. Measurability
of $W_b$ ensures the comparison events descend through the image measures.
