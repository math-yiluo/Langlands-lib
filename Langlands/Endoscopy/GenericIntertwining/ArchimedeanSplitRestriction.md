# Restriction of smooth induction to a split root

This gives coordinate changes for the rank one calculation of AGIKMS v3,
§§2.6–2.7, using the Weyl and Jacquet integrals of §§1.6–1.7. The smooth
induction convention is the one in `ParabolicPair.normalizedInductionSmooth`.

For a continuous homomorphism $\iota:\mathrm{SL}_2(F)\to G$ and a continuous
linear functional $\ell$ on the inducing Hilbert space, `splitRead` takes a
section $f$ to $g\mapsto\ell(f(\iota(g)^{-1}))$. `SplitWeight` requires
the upper triangular subgroup to map into the inducing subgroup and the
functional to have the prescribed eigencharacter for its inducing action.
The right covariance of $f$ gives `Split.UpperLaw` on the resulting continuous
function.

`SplitRoot` matches the pinned lift and maps the additive Haar measure to
the Weyl quotient measure by the upper unipotent coordinate. For an operator
$J$ satisfying `WeylLift.Realizes`, `SplitRoot.intertwine` proves
$$
 T(\mathrm{splitRead}(f))=\mathrm{splitRead}(Jf),
$$
where $T$ is the pinned split integral. The proof maps the quotient integral
back to $F$, identifies the inverse argument in its kernel, and commutes
$\ell$ with the absolutely convergent Hilbert space integral.

`SplitCell` prescribes the Jacquet measure, inverse argument and character
in the root coordinates. `SplitCell.pull` pulls an absolutely convergent
Jacquet integral back to the split chart. `SplitCell.continuation` does this
on an affine parameter line $\nu+z\delta$ for an entire `Continues` family
whose region of convergence meets $\Re z>0$. It assumes that applying
$\delta$ to the Iwasawa height of $\iota(q(x))^{-1}$ gives
$\log(1+\|x\|^2)$. Under this geometric condition, `flatTransport` multiplies
the chart values by exactly the damping factor in `Split.Continuation`.
Analyticity on the line gives continuity at zero and `pull` gives agreement
on a germ in the right half-plane. These implications use supplied root
and cell coordinates and a continuous inducing functional.
