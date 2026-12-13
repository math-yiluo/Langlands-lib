# The identity limit for cusp forms

`Langlands.RealReductive.CuspidalIdentityLimitStatement` is a formulation of
the two conclusions of Wallach, *Real Reductive Groups I* (1988), §7.6.1,
printed pp. 254–255, using the cusp condition of `CuspidalCartanMoment`.
It assumes inner type and `⁰G = G`. Without a compact Cartan subalgebra
every cusp form is zero. For the identity limit the statement additionally
assumes connectedness, so the compact Cartan subgroup is a torus.

For each such Cartan and Haar measure on `⁰G`, the statement asks for a
positive system $\Delta$, an enumeration without repetitions and a
constant $c\ne0$ independent of the cusp form $f$. Write $O_f(t)$ for
$\int_{{}^0G} f(x^{-1}tx)\,d\mu(x)$. The continuous function $\varphi$
on the torus must agree at regular $t=\exp X$ with
$$
  \prod_{\alpha\in\Delta}(1-e^{\alpha(X)}) O_f(t).
$$
The smooth function $F$ on the Cartan algebra is required to satisfy
$F(X)=e^{-\rho(X)}\varphi(\exp X)$ everywhere. The iterated directional
derivative of $F$ at zero in the directions `corootVector` of the listed
roots must equal $c f(1)$. For the empty list this is evaluation at zero.
No value of the raw orbital integral at singular elements is prescribed.

## Relation to the source

Compare Wallach §7.5.4, p. 254, and the conclusion of the limit argument
in §§7.6.8–9, p. 259. On the regular set the factor in $F$ equals
$$
 e^{-\rho(X)}\prod_{\alpha\in\Delta}(1-e^{\alpha(X)})
 =(-1)^{|\Delta|}e^{\rho(X)}\prod_{\alpha\in\Delta}(1-e^{-\alpha(X)}).
$$
This is the Weyl denominator up to a fixed sign. It amounts to using the
inverse square-root coordinate on the $\rho$-cover, together with the
conjugate of the unshifted product. The function $F$ only needs to be
smooth on the Lie algebra. The equality with $\varphi$ specifies its
transformation under periods without assuming that $\rho$ exponentiates
on the torus. This is a derived formulation that requires the extension
and limit with this shift even when the ordinary half-sum character does
not exist.

The full conjugation integral uses the opposite conjugation convention
to the quotient integral in Wallach. Inversion in the unimodular group
and the finite positive volume of the compact Cartan account for the
change, up to scale. The sign, Haar scale and conversion from the
complex root directions to the real trace-dual vectors for the imaginary
parts of the roots are absorbed into $c$. The statement contains no
Fourier expansion, parameter or representation assertion.
