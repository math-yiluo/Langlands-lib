# Inversion of the ordinary elliptic lifts

Use the dual torus coordinates of `EndoscopicLifts`. Write $A$ and $B$
for `fixedG` and `fixedM`, respectively. To pass from the inverse
ordinary-class evaluation to a positive character at the inverse
parameter, one must also reindex the induced terms. For $s\in T$ this
is the map

$$
 sB/A \longrightarrow s^{-1}B/A,\qquad [sz]\longmapsto [s^{-1}z^{-1}].
$$

`LiftCoset.inverse` replaces $s$ by $s^{-1}$. `invert` and `uninvert`
use inversion on $T/A$ in the indicated directions. Both maps use the
same $A,B$. The distinguished classes correspond.

In the ordinary root description of Waldspurger C §8.4, take $\Phi$
to be the dual roots in the common coordinates given by the embedding.
For a parameter $t$ the selected roots are those with $\alpha(t)=1$.
For a given endoscopic action let $U$ be its fixed subgroup of the torus.
`IsOrdinaryCenter Φ U Z t` says that $Z$ consists of the points of $U$
killed by all the selected roots. Since
$\alpha(t^{-1})=\alpha(t)^{-1}$, the same root test works for $t^{-1}$,
with the same positive system and action. This applies separately to the
Levi and each induced group. The action used for one induced group need
not be the action used for another.

`EndoscopicLifts.inverse` retains the Levi and comparison centres and
pulls the induced centres back along `uninvert`. This construction uses
the ordinary convention just described. Its formal definition works on
any supplied centre data. The root test is a separate assertion for
centres presented by roots, and does not construct a Galois action.

`LiftInversionStatement` asserts invariance of that test, bijectivity on
the quotient coset, preservation of the base and equality of the induced
centres at corresponding lifts. It gives an equivalence of the elliptic
subtypes preserving the ambient index and the rational coefficient. The
Levi index is unchanged by definition. For finite elliptic sets with
stable values agreeing along this equivalence the weighted sums agree,
both for all terms and, when the base is elliptic, after deleting it.
For $s=1$ the latter sum is the correction subtracted in the stable
recursion. Equality of the stable values and finiteness are inputs to
the sum identities. No claim about twisted root systems is made.

## Sources

* Waldspurger C, `waldspurger-2009-changement-integrales-ponderees`, §8.4 pp. 1814–1815, SHA-256 `583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`.
* Halleck-Dubé, `halleck-dube-2611-26750-v1`, Definition 16.5 and equation (16.1.1) p. 152, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`.

The inversion assertion is derived from the quotient and index formula
in the first source. The two finite sums are the right sides used for
the full identity and its stable recursion in the second.
