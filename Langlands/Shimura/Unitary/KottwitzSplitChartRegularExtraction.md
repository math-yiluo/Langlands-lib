# Extracting orbital identities from stable matching at a split chart

The stable matching clause `StableOrbitalMatchingAt` quantifies over finite families of
representatives, compatible orbital measures and centralizer models that are étale inner forms of
one quasi-split group. When the base stable class and the norm fibre each consist of one
conjugacy class, the signed sums for chosen representatives recover the individual orbital
integrals. This is a consequence of the definitions in `KottwitzStableOrbitalMatching` and
`KottwitzOrbitalCentralizer`. It reverses the sum calculation used in
`stableOrbitalMatchingAt_of_singularParts`.

`ConjugacyRepresentatives.ofSingleClass` puts the chosen representative at the unique index of
`Fin 1`. Its coverage follows from the hypothesis that every point in the given set is twisted
conjugate to the representative. `ConjugacyRepresentatives.ofIsEmpty` uses `Fin 0` for an empty set.
These constructions work for an arbitrary group and twist, including the identity twist.

`orbitalIdentity_of_stableOrbitalMatchingAt` applies the matching clause with the ordinary
representative \(x\) and the twisted representative \(\delta\). It returns the integrability
clauses at their respective indices. The signed equality becomes

\[
(-1)^{q-r_x} O_x(f_j) = (-1)^{q-r_\delta} TO_\delta(\phi_j),
\]

where \(q\), \(r_x\), and \(r_\delta\) are the split ranks, taken with `.toNat`, of the common
quasi-split group and the two centralizer models. The equality
\((q-r_x)+(r_x-r_\delta)=q-r_\delta\) and cancellation of the nonzero ordinary sign give the
factor \((-1)^{r_x-r_\delta}\) on \(TO_\delta(\phi_j)\).

`orbitalVanishing_of_stableOrbitalMatchingAt` supplies the empty family and its vacuous orbital
measure and centralizer data on the extension side. The ordinary integrability clause applies
at the single base index. The stable non-norm vanishing clause states that the ordinary orbital
integral times its centralizer sign is zero. Since the sign is nonzero, the ordinary orbital
integral itself vanishes.

Both extractions use normalized ambient Haar measures and an ordinary orbital measure profile.
At the chosen ordinary representative \(x\), `V.AssociatedOrdinaryHaar x (oF.centralizer x)`
normalizes the ordinary centralizer Haar measure by the tangent volume \(V\). At a norm, the
identity also requires `V.AssociatedTwistedHaar D delta (oU.centralizer delta)` for the twisted
centralizer Haar measure at \(\delta\), using the same \(V\). Each quotient measure is compatible
with its supplied ambient and centralizer Haar measures. The relevant centralizer models are
étale inner forms of the supplied common quasi-split model. The same implications apply at any
semisimple element satisfying these hypotheses.
