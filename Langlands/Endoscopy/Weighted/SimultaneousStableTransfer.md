# Simultaneous stable transfer at fixed residue cardinality

`SimultaneousStableTransferStatement` states a change of field for a
nonstandard Levi pair with a common action. Waldspurger, *Changement de
caractéristique pour les intégrales orbitales pondérées*, §7.1,
pp. 1809–1811 and §8.6, p. 1816, provides the setting for comparison by
labels and the recursive stable subtraction for one datum. The paired
assertion also requires the two labels to correspond simultaneously and
the normalizations to vary by the same factor. The measure convention for
paired groups is that of Halleck-Dubé, Remark 17.7, pp. 173–174. The
assertion is derived from the single-datum comparisons together with the
toral graph and paired measure comparisons.

Let $F,L$ have residue cardinality $|k|$, where $k$ is a finite field.
Require $\operatorname{char} k>\mathrm{pairedPrimeBound}(\psi)$. This is the
maximum of `eventualBound` at the larger character rank and
`parameterModulus`, twice the product of the two lattice indices and the
two Weyl orders. Given an unramified splitting quotient over $F$, there
exist `ComparisonFields` carrying that quotient to $L$. The pair satisfies
`GoodAt`. For **every** such comparison one obtains the unit conditions
and the two equivalences $j,j'$ of regular parameters induced by the toral
maps. `PairedMatching` preserves integrality and carries simultaneous
labels in both directions, with lifts covering both fields.

Take unramified `StableLieFamily` objects $U,W$ over $F$ and $X,Y$ over
$L$. Use the same induced diagram in both fields on each side, the same
real frame on the first side and its pushforward on the second. This
includes the case of an invariant frame. The objects supply the local
realizations, the ordinary classes and all rows of the stable subtraction.

* There are measure systems on all four families, paired along both entire
  graphs and using reduction measures. With these choices both stable
  values agree exactly on matching labels.
* Keep the original measures instead and suppose `PairedAt` holds along
  each graph at integral regular arguments. For **each** pair of matching
  parameters $p,q$ there is a positive real $c$ such that
  $$ X(q)=c\,U(p),\qquad Y(j'q)=c\,W(jp). $$
  Here a family denotes its stable value. The factor may depend on the
  matched parameters. The identities on the two full regular spaces are
  equivalent,
  $$ (\forall p,\ U(p)=C W(jp))\quad\Longleftrightarrow\quad
     (\forall q,\ X(q)=C Y(j'q)),\qquad C=\rho.\mathrm{coefficient}(M). $$

Only integrality of the parameter is used for the measure hypothesis.
Regularity of its reduction is unnecessary. The field comparison itself
asserts neither of the two identities in isolation. This file states the
comparison and does not prove it.
