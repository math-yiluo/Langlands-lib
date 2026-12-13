# Integration in Levi, nilradical and compact coordinates

For the Cartan decomposition \(H=T A_0\) associated to \(P\), `exists_lintegral_integral_cartanLeviQuotient` uses the quotient measure decomposition in `CartanLeviQuotientMeasure`. If \(\Psi(Tm,n,k)=Hmnk\), the measure on \(H\backslash{}^0G\) is \(C\Psi_*(\nu_L\otimes dn\otimes dk)\) for some \(0<C<\infty\).

For a measurable nonnegative integrand, the proof uses the formula for a lower integral against a pushforward measure and applies Tonelli's theorem to obtain the iterated integral in the order \(dk\), \(dn\), \(d\nu_L\). For a continuous integrable complex-valued function, integrability transfers to the product by the pushforward identity and scalar measure rule. Bochner Fubini then gives both the iterated integral formula and integrability of the two inner integrals as a function of the Levi coset.

The quotient calculation supplies the measure factor in Wallach, *Real Reductive Groups I* (1988), 7.4.10 (1), printed p. 250.
