# Factor sets and coordinate changes for a corrected section

`Langlands.Endoscopy.Cover.sectionProduct` proves `SectionProductStatement`.
This is the algebra in Kaletha, *Covers of reductive groups and functoriality*,
§3.1, equations (3.1.2)–(3.1.4), pp. 46–47.

For any section $p$, taking the two coordinates of $p(\sigma)p(\tau)$
gives
$$
 p(\sigma)p(\tau)=z_p(\sigma,\tau)p(\sigma\tau).
$$
If conjugation by $p$ on the kernel is an action $\theta$, applying the
conjugation homomorphism to this identity and cancelling $\theta_{\sigma\tau}$
shows that $z_p(\sigma,\tau)$ acts trivially on the kernel. Injectivity of
the kernel inclusion then gives centrality. Moving $k$ across $p(\sigma)$
by conjugation gives the product in `mul_mk`. Expanding associativity on
the three elements with left coordinate $1$ and taking the left coordinate
of the result proves the cocycle identity.

For $p=x^{-1}s$, substitute $s(\sigma)=x(\sigma)p(\sigma)$ into the
factor set identity for $s$ and use the product formula. After cancelling
the common right lift one finds
$$
 x(\sigma)\theta_\sigma(x(\tau))z_p(\sigma,\tau)
 = z_s(\sigma,\tau)x(\sigma\tau).
$$
Move the central factor to the left and cancel the coboundary to obtain
`factor_corrected`. For $q=y^{-1}s$ we have
$p(\sigma)=x(\sigma)^{-1}y(\sigma)q(\sigma)$. The same conjugation argument
gives centrality of $x(\sigma)^{-1}y(\sigma)$ if both corrected actions
agree. Composing realization for $p$ with inverse realization for $q$
gives the claimed transition and its compatibility with realization.

Finally, for a standard endoscopic datum, compose realization for the
corrected matrix section with the inclusion of `D.group` in `L.group`.
Realization is bijective, so the composite is injective with the required
image. Multiplication in the ambient matrix product gives the two
coordinates in (3.1.4).

The intermediate results are public in the namespace
`Langlands.Endoscopy.Cover.SectionProduct`: `realize_mk`, `section_mul`,
`central`, `mul_mk`, `cocycle`, `centralModel`, `factor_corrected`,
`change_central` and `change`. The proof uses only `propext`,
`Classical.choice` and `Quot.sound`.
