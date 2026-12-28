# Transport of the covered shear comparison

Fix a field $K$ of positive characteristic different from the prime
$\ell$, a proper group scheme $G$ over $K$ and an integer $e\ge 0$.
`CoveredTransportStatement` gives two equivalences for `HasCoveredShear`
with these fixed parameters.

* Let $c:H\otimes A\to A$ and $c':H'\otimes A'\to A'$ be pairings of
  bounded constructible complexes over $K$. If isomorphisms $j:H\to H'$
  and $i:A\to A'$ satisfy $ic=c'(j\otimes i)$, then one pairing admits
  the covered shear comparison exactly when the other does.
* Given maps $\operatorname{Spec} K\xrightarrow{h}Y\xrightarrow{g} X$ with
  $X,Y$ topologically Noetherian and a pairing of bounded constructible
  complexes on $X$, the comparison for its pullback along $gh$ is
  equivalent to that for the iterated pullback along $g$ and then $h$.
  Both pullbacks include the tensor comparison of derived pullback.

This is a formal compatibility for use in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §§7.6.1–7.6.2, pp. 125–126. It allows restriction of
the cap of §7.4.2 through a local base when comparing with a group action
on the fibre. The first equivalence transports the two maps in the shear
comparison. The second follows by the monoidal compatibility of composition
for derived pullback. Neither equivalence requires a smoothness or dimension
hypothesis on $G$.
