# Integrals over regular Cartan conjugacy images

The weighted pushforward from the Cartan quotient implements the conjugation Jacobian in Wallach, *Real Reductive Groups I* (1988), §2.4.4, printed pp. 63–64. `weylIntegration_of_ae_isRegular` deduces the integration formula of §7.4.1, printed p. 243, for a family of θ-stable Cartan representatives and a full-measure regular locus.

Pulling back a Haar-integrable function along the conjugation map gives an integrable function on the weighted product. On quotient representatives this pullback agrees with the descended orbit integrand because the Cartan subgroup is abelian.

Fubini gives almost-everywhere integrability of the orbit integrand and integrability of the inner norm integral for the weighted Cartan measure. The discriminant is nonzero almost everywhere for Cartan Haar measure, so the first conclusion also holds for that measure. The with-density integrability equivalence places the discriminant weight in the outer integrand of the norm integral.

Applying Fubini to the complex integral and dividing by the positive Weyl-group cardinality gives the integral over the regular conjugates of the Cartan subgroup. The regular conjugacy images are measurable and disjoint for distinct representatives. They cover the regular locus, and the full-measure hypothesis identifies the sum of their restricted integrals with the ambient integral.
