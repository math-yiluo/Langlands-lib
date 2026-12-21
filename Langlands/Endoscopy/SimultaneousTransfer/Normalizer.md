# The normalizer action on the twisted Levi orbital quotient

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. I, I.3.1, p. 57, use the action
\[
 (g f)(y)=\omega(g) f(g^{-1}yg)
\]
on Levi tests. `SourceLevi.Normalizer.representation` constructs its action
on the orbital quotient for any subgroup of the ambient rational points
equipped with the following normalizer data.

`Normalizer g` gives inverse conjugation on the group and twisted Levi
charts by a continuous group automorphism and a homeomorphism, respectively.
It gives the induced permutation of the rows regular in both spaces and
requires invariance of Levi Haar measure and of the Levi square root of
the discriminant on these rows. The construction uses the Levi measure
comparisons in `SourceLevi` and coherent neutral measures on the ambient
space. It does not construct the charts from an algebraic normalizer.

`neutral` transports the neutral centralizer measure into the ambient
group, across by conjugation and back to the Levi. In `orbital_tests`
the induced map on left quotients preserves measure by uniqueness in
Weil integration. Conjugation preserves the restricted character, hence
also the condition that it be trivial on the neutral centralizer. The
weighted integrand changes by the single scalar \(\omega(g)\), including
the case when both integrands vanish by definition. This gives
\[
 I^M_q(g f)=\omega(g) I^M_{g^{-1}qg}(f).
\]

In characteristic zero, separation on the common regular rows and
bijectivity of the row permutation prove `kernel`. The weighted pullback
therefore induces the linear equivalence `act` with evaluation law `eval`.
The group laws for `representation` follow on test representatives by
injectivity of the twisted Levi chart. They need no extra coherence between
the normalizer charts for different group elements.

`constant` uses the constant term evaluation law under `DescentLaws`.
Ambient orbital covariance cancels the factor \(\omega(g)\). With
coherent Levi measures `trivial` applies the same cancellation inside the
Levi for any element in the image of the Levi group. Thus the image of
the action fixes constant terms and Levi elements in the subgroup act
trivially. The representation constructed here has the chosen subgroup
as its domain.
