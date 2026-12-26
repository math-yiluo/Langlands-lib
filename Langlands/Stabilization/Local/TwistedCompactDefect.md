# A compact test representing the correction to the exterior comparison

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VIII.4.4(1)–(5), pp. 975–977, compares the local defect with an almost compact class away from the conjugates of a compact subset of the Levi. `TwistedCompactDefectStatement` gives an implication from the ordinary and endoscopic link data, the indicated integral models, and local germ data. It separates a bound on regular parameters from the conclusion on geometric distributions.

`CompactModels` fixes at every ordinary level a source Levi with the common regular points and identifies the uncorrected row there with `Geometry.raw`, the equisingular integral. The endoscopic terms use `ProjectedRows` and agree with the specified individual ambient transfer sums on stable geometric distributions. Those rows require the upper point expansions and compatible distribution lifts of `TwistedProjected`. The stable parameters need agree with the source label only on regular matching pairs. The link data include the compact recursions and the comparisons at intermediate levels of VIII.1.9, VIII.3.9 and VIII.4.1, pp. 954–955 and 968–972.

For every ambient test class, the ordinary and endoscopic compact terms at common regular points vanish outside one compact set of Levi labels. This bound uses no comparison with a parameter on each larger ordinary group.

For the remaining conclusions assume the two local induction hypotheses for comparison and paired germs, and the expansions on the stable coordinates at every Levi label. Write \(\Delta=I^{\mathcal E}-I\) and \(\theta={}^c\theta-{}^c\theta^{\mathcal E}\) for the two differences. The order in \(\theta\) follows by solving for the top defect after subtracting the ordinary link from the endoscopic link. It reverses the displayed definition of \(\varphi\) immediately after VIII.4.4(5) on p. 977, as explained in `WeightedDifference`.

On the test subspace vanishing at the exceptional parameters there is a linear choice \(u(f)\) of compactly supported locally constant Levi tests. The almost compact class of the defect is \(\theta(f)\) plus the image of the class of \(u(f)\). For every geometric distribution \(\delta\) the height sum is finite and
\[
  \Delta(\delta,f)=
  \left(\sum_a \delta\circ\mathrm{component}_a\right)(\theta(f))
       +\delta([u(f)]).
\]
In particular, for fixed \(f\), one compact subset \(\Omega\) of the twisted Levi suffices to drop the last term for every \(\delta\) carried on a finite-orbit set disjoint from \(\Omega^M\). This is the exterior comparison with support read on the group. The assertion does not require a proper map from Levi points to labels or assert separate compact bounds for both terms at singular distributions.
