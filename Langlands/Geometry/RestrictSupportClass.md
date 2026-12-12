# Restricting the supported class of a correspondence

Let \(c\) be an endocorrespondence of a separated, quasi-compact scheme
locally of finite type over a field. The coefficient complex is bounded
constructible with \(\overline{\mathbf Q}_{\ell}\)-coefficients. The field has
prime characteristic distinct from \(\ell\). Write \(s\) for the support
map to the product and \(j\) for the inclusion of an open subscheme of the
support.

`Correspondence.SupportedClassRestrictSupportStatement` identifies the
class of the restricted coefficient map with the original supported
class precomposed by
\[
(s\circ j)_!\mathbf 1 \simeq s_!j_!\mathbf 1
  \longrightarrow s_!\mathbf 1.
\]
The last map is the image under \(s_!\) of the open extension counit on
the unit. This is the class-level compatibility for open restriction of
the support in Varshavsky, *Lefschetz–Verdier trace formula and a generalization
of a theorem of Fujiwara*, §1.1.9. [Source](https://arxiv.org/abs/math/0505564v2)

The proof uses the uncurried class bijection. The left projection formula
for \(s\circ j\) is the composite of the two left projection formulas.
For \(j\), the projection formula followed by the counit on a pulled-back
object is tensoring with the open counit on the unit, followed by the
right unitor. The latter identity follows from the adjunction
\(j_!\dashv j^*\) and the monoidal left-unit axiom for \(j^*\).
The exceptional counit for \(s\circ j\) transports along composition of
adjunctions. The resulting uncurried class is the original uncurried
class precomposed with the displayed map in its support variable.
Associativity of the ordinary and exceptional inverse-image comparisons
identifies the coefficient map used here with the one in
`Correspondence.restrictSupport`. Composing the class with the inverse
Künneth–Verdier isomorphism gives the supported class identity.
