# Descent in split coordinates for a Lie facet

`Facet.Chart R P` fixes coordinates for an actual connected reductive group
$G/F$. Write $K=F^{\mathrm{sep}}$. The grading `P` uses a framed tame
subfield of $K$ and an identification of its residue field with $\bar k$.
The pinning is over $K$ with underlying torus defined over $F$.
`LeviCoordinates` identifies the character lattice with the whole $X$ of
the based datum and identifies the roots with $R$, respecting the coroot
pairings. Thus one can keep the toral coordinates when $R$ shrinks.

The chart includes the split linear decomposition
$$
  \operatorname{Hom}_{\mathbb Z}(X,K)\oplus K^R \simeq \mathfrak g(K).
$$
The equations `toral` and `roots` prescribe this map on both summands.
They take the toral tangent with the indicated character differentials and
the sum in nonzero root vectors, change base through the tangent kernel
identification and apply $\operatorname{Ad}(g)$. The point `g` may be
geometric. The conjugate torus need not contain a maximal $F$-split torus.
The optional predicate `Chart.FromWords` specifies a normalization of all
root vectors by transporting pinned simple vectors along lists of simple
representatives. These are the positive-negative-positive lifts for root
maps with tangent scaling one. The same `Words` can be used on two charts.

`Transport R k` records maps indexed by the common tame operators $\tau$.
`Chart.Realizes` tests these maps on every absolute Galois lift $\sigma$.
The character action is tested on actual conjugated torus points and the
corresponding tangent action is required on the toral summand. For the
conjugated root vectors the equation is
$$
  \sigma E_a=c_{\sigma,a}E_{\tau a},\qquad
  \operatorname{val}(c_{\sigma,a})=s_{\tau,a},\qquad
  \operatorname{in}_{s_{\tau,a}}(c_{\sigma,a})=u_{\tau,a}.
$$
In Lean membership in the piece at $s$ gives the lower bound and the
nonzero reduction $u$ rules out strict inequality by `GradedField.ker_reduce`.
The coefficients belong to the tame field and the root vectors are fixed
by automorphisms trivial there. Two realizations of one `Transport`
therefore share the permutation, shifts and initial coefficients while the
multipliers themselves can lie in different fields. The maps in a bare
`Transport` carry no assertion of realizability.

The filtration bound `rootDepth` is $d-v(\alpha_a)$. Adding $s_{\tau,a}$
to this bound gives the bound for $\tau a$ precisely when
$v(\alpha_{\tau a})+s_{\tau,a}=v(\alpha_a)$. This is `Transport.Position`.
It only constrains the image of the position modulo central directions.
It imposes no denominator condition and makes no assertion that such a
position has been identified with a point of a rational apartment.

## Origin

These definitions express the normalizer reduction of Waldspurger,
`waldspurger-2009-changement-integrales-ponderees` §§1.1–1.5, in individual
character and root coordinates. The valuation convention comes from the
split filtration in `waldspurger-endoscopie-changement-caracteristique-preprint`
§§2.1–2.3. In the root decomposition a normalizer element permutes the
lines and on each line multiplies by a scalar. Passing to a graded line
retains exactly the shift in valuation and the initial coefficient. This
explains the choice of comparison data here. The module defines the
coordinate hypotheses and does not assert existence or a quotient theorem.
