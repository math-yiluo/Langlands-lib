# The identity Levi datum in the stable recursion

James Arthur, *A stable trace formula I. General expansions*, §6,
pp. 83–84, equations (6.2)–(6.3), characterizes the stable term for the identity
Levi datum in the quasi-split case. In local coordinates with a common
source of stable distributions these equations have the form

$$
 I_M^{G,\mathcal E}(\delta,f)
   = \sum_{G'\ne G} \iota_M(G,G')\,
       \widehat S_M^{G'}(\delta,f^{G'}) + S_M^G(\delta,f),
 \qquad I_M^{G,\mathcal E}(\delta,f)=I_M^G(\delta,f).
$$

Here the input on the identity datum and its image are identified, as
in the discussion following (6.3). `ArthurStableData.Equations H I E`
uses `I` for the endoscopic term on the left and `E` for the last
stable term. Both act on the stable geometric inputs in $H$. Their
values on an arbitrary extension of this domain are immaterial.

The coefficient of §6, p. 81, is a ratio of orders of fixed centre quotients.
The Levi order is one for the identity datum. `properSum` uses the
reciprocal of `barredCentreOrder`, the relative index in the endoscopic
fixed centre. The finite list consists of representatives of the
nonidentity elliptic parameters modulo the ambient fixed centre.
`ArthurStableData` uses the attachment of `StableInputs` but permits
different representatives, transfer maps, auxiliary groups, smaller
stable rows and invariant recursion inputs. This is the local coordinate
form of the equations, with the identifications of the input
distributions across auxiliary data already made.

`LocalSystemB.unit` keeps the root models and replaces every weight by
one. `common` uses the resulting recursion of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.9,
p. 212, and II.1.10(8), pp. 217–218, including remark (ii). For another presentation, `Matched` requires equivalent
attached data at equal cosets and an isomorphism of the auxiliary test
quotients carrying one transfer to the other and intertwining the
smaller stable rows on the specified inputs. `ProperLevis` matches
the evaluations on the almost compact images of the compact test for
the two recursions of the invariant integral. These are compatibility
hypotheses on proper terms.
