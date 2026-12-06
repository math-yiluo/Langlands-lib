# Complex spherical functions and intertwining integrals

Let \(F\) be a nonarchimedean local field and let \(\pi\) have order one.
For a character \(\chi\) of the integral exponent lattice with values in
\(\mathbb C^\times\), `spherical` evaluates \(\chi\) on the exponent of an
Iwasawa decomposition \(g=u\pi^\lambda k\). The decomposition gives the
left unipotent, right maximal compact and diagonal covariance rules.
The open translates \(gK\) give continuity, and those covariance rules
determine the function from its value at the identity.

`intertwining` is the Bochner integral of \(\Phi(w^{-1}ay)\) with the
product of the additive measures over the roots of \(U\cap wU^-w^{-1}\).
This is the complex form of the integral in
`Langlands.Group.GL.PositiveIntertwiningIntegral`, using the
Gindikin–Karpelevich setting of Kazhdan and Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), §I.2, pp. 62–63, including Proposition I.2.3.
The definitions and proof use the
Library's Iwasawa and inversion coordinates for the linear group.

`integrable_intertwining_spherical` identifies the pointwise absolute
value of the integrand with the positive spherical integrand for
\(|\chi|\). It applies `PositiveSpherical.intertwining_spherical_lt_top`
under the root inequalities for \(|\chi|\), with additive Haar measure.
`intertwining_mul` uses `inversionProduct_measurePreserving` for a
length-additive product \(w_1w_2\). Absolute integrability on the
combined coordinates transfers to the product coordinates, so Bochner
Fubini gives \(I_{w_1w_2}\Phi=I_{w_1}(I_{w_2}\Phi)\) at the point where
the integrability hypothesis holds. At an adjacent transposition the
coordinate product consists of one additive variable, giving
`intertwining_simpleReflection`.
