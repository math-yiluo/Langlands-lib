# Pinned descent under a coprimality condition on inertia

This gives a sufficient condition for the strongly regular weighted identity
in the setting of `CompactRegular.PinnedExpansion`. The covering measures
and stable subtraction follow the comparisons of Waldspurger, *À propos du
lemme fondamental pondéré tordu*, §§4.4, 5.3–5.4 and 6.3, with the inverse
label in the barred rows. Coprimality with the inertia image is an extra
hypothesis of this specialization.

For a torus \(V\), `inertiaOrder` is the index of the kernel of the
inertia action on its geometric character lattice. This is positive because
the action factors through a finite extension. It is one when the torus
splits over the inertia fixed field. Given a product isogeny on characters
with common composite \(m\), `ProductIsogeny.coprime_order` applies the
coinvariant norm calculation to the free geometric character lattices. If
\(m\) is prime to `inertiaOrder` of the lower torus, then for every lift
\(\phi\) of arithmetic Frobenius the kernel orders on coinvariants satisfy
\[
 d_\phi(V)=d_\phi(Z)d_\phi(W).
\]

For one representative of a twist let \(n\) be the exponent of the power
section of its central covering reduction. The constructed character maps
have \(m=n^2\). Coprimality for \(n\) suffices, and the central torus \(Z\)
has a reductive model, so \(d_\phi(Z)=1\). The two remaining orders are
positive and equal. By the inertia formula this proves `TwistTori.weight_one`.
`coefficient_of_coprime` sums over the nonempty set of twists. It needs one
choice of representative and reduction passing the test for each twist.

`LocalComparison.identity_of_coprime_inertia` uses the actual local models
at the main argument and all auxiliary arguments. Its assumptions include
the rank, splitting and lattice bounds in `LocalComparison`, the bounds
\(2<p\) and `WaldspurgerGood N p`, weighted facet independence, and the
standard and paired sources over the Laurent series field. `LocalComparison.lie`
specializes the two Lie inputs. The coprimality test on each twist makes
every coefficient one, regardless of the twist counts. `PinnedExpansion.identity`
then proves equality of the endoscopic and transferred group sums. This
argument allows nontrivial inertia. It does not establish the coprimality
test for all stabilizers at the given residue characteristic.
