# Regular summands for the split torus twisted by inversion

Take \(M=G=\mathbf G_m\), the inversion twist with base point one, the
trivial character, the split integral model and the trivial endoscopic
group. We use Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§§2.4–8, pp. 123–128 and §§3.1–5, pp. 135–139.

For the split torus there are no roots. The full centralizer is
\(\mu_2\), abelian with trivial identity component in characteristic zero,
so the connected centralizer is a torus of rank zero. The matching
quotient by \(1-\theta\) is trivial since the squaring map is surjective
over the algebraic closure. `geometric` proves the single geometric orbit
assertion by taking a square root of the ratio. On rational points we take
the entire locus and use the square classes and representatives of
[`InversionClasses`](InversionClasses.md).

For the dual group \(\mathbb C^\times\), inversion fixes precisely
\(\mu_2(\mathbb C)\). Its identity component is trivial, giving the
trivial endoscopic torus for the parameter \(s=1\). In `lifts`, the fixed
subgroups in the numerator and denominator of the lift space coincide.
`unique_lift` cancels the image of each fixed element in the quotient.
Both full centres are the ambient complex torus and both endoscopic
centres are trivial, so the two intersection indices and `coefficient`
are one. With the one-point quotient of mass one the endoscopic integral
`stableUnit` is one. Here the trivial group has no proper terms to
subtract.

`NormalizedFactor` isolates the part of §2.7 used at the chosen
representatives. The torus is split, the hyperspecial subgroup is its
unit group and the parity test on roots is empty. A representative on a
supported class is a unit and the matching point of the trivial group is
integral. Accordingly the factor must be one there. Away from this set
we allow arbitrary nonzero values. This is a sufficient condition on the
factor. We do not assert that all such functions arise from transfer
data. `trivialFactor` supplies a constant example.

`summands` combines these data in `RegularSummands`, using the connected
quotient orbital integral of [`InversionIntegral`](InversionIntegral.md).
The index of the connected subgroup in the full centralizer is two, and
the transfer factor omits the discriminant already included in the
integral. `classFintype` uses the cardinality four at odd residue
characteristic.
