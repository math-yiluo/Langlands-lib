# Compact representatives below the central extension

`twistedProjected` proves [TwistedProjectedStatement](TwistedProjected.md).
The argument first runs the ordinary compact recursion upstairs. Its
`PointExpansion` hypothesis controls the uncorrected rows at singular
points through the limits of the corrected perturbations.

For a fixed ordinary test class at the top node, `upper_support` applies
the geometric recursion clause of [`twistedPerturbation`](TwistedPerturbationProof.md) to the upper source groups. It gives a compact $K$ in the upper Levi. The central projection is continuous, so its image of $K$ lies in the interior of a compact $\Omega$ downstairs.

Only now fix the stable distribution $d$ and the set $O$ carrying
it downstairs. `UpperRecursion.lift` supplies an upper distribution
$u$ carried by a finite-orbit set $P$ projecting into $\overline O$,
with $\mathrm{base}(d)={}^cI(u,\top)$ as forms on the test classes.
Both $u$ and $P$ can depend on $(d,O)$, while $K$ and $\Omega$ depend
only on the recursion and the test class.

If the upper carrying set meets the conjugates of $K$, `Auxiliary.project_conj` exhibits a point of the closure of $O$ as a conjugate of a point of the projected compact set. By `closure_avoids_conjugate` this contradicts disjointness of $O$ from the saturation of $\Omega$. Thus the upper bound applies, and the equality of the lifted forms gives vanishing of the base term.

`twistedProjected` uses pairs of distributions and downstairs carrying sets as the indices of [`StableSystem.stableSupport`](StableSupportProof.md). Its two conclusions give the bounds for the subtracted form and the form evaluated on the chosen stable lift. Finally `at_target` transports the second bound along the identification of the output auxiliary space. Substitution of the specified row formula gives `StableRowSupport` at each ambient parameter.
