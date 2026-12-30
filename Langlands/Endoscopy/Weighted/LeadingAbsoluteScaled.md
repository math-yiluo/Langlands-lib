# The leading absolute statement for charts with scaled word vectors

This module reduces `LeadingAbsoluteStatement` for an arbitrary chart $C$ on
the roots $R$ to a statement about its root vectors. Let $\Omega$ be the
separable closure of the local field and `ord` its valuation. Suppose the
pinned data of $C$ with Kostant root maps $m$ has words $w$ on $R$ whose word
vectors are unit multiples $c_a\,X_a$ of the raw root vectors $X_a$ of $C$, and
that $\operatorname{ord}(c_a)=\psi(a)$ for a linear form $\psi$ on the
characters. Then the conclusion of `LeadingAbsoluteStatement` holds for $C$.
The theorem `leadingAbsolute_of_scaled` states this, with
`LeadingAbsoluteStatement` as a hypothesis.

## Contents

- `Chart.scaleRoots κ` multiplies the root coordinates of
  $(\text{toral part},\ \text{root coordinates})$ by the units $\kappa_a$ and
  leaves the toral part alone.
- `Chart.withMaps C m` is the pinned data of $C$ with root maps $m$. It keeps the
  group, the pinning, the Levi coordinates and the conjugator of $C$.
- `Chart.scaledExpansion C m w b hb c hv` gives `withMaps C m` an expansion
  along $w$ when the word vectors are $c_a X_a$. Its linear expansion is
  `C.expand` precomposed with `scaleRoots c`. The weight, toral and root clauses
  follow from those of $C$, because each word vector is a unit multiple of
  $X_a$.
- By `Chart.scaledExpansion_splitBound`, if $\operatorname{ord}(c_a)=\psi(a)$, then a
  vector satisfies the split bound of the expanded chart at $v+\psi$ exactly when
  it satisfies the split bound of $C$ at $v$. The root coordinates of the
  expansion are those of $C$ multiplied by $c_a^{-1}$, which shifts their
  valuations by $-\psi(a)$. The root depth `rootDepth (v + ψ) d a` is
  `rootDepth v d a - ψ a`. The two auxiliary lemmas on `WithTop ℝ` handle the
  infinite valuation of zero.

## Proof of `leadingAbsolute_of_scaled`

Let $\hat C$ be the chart of the expansion. It satisfies `FromWords` for $w$
(`Expansion.fromWords`), so `LeadingAbsoluteStatement` applies to it. On toral
vectors $(X,0)$ the expansions of $\hat C$ and $C$ agree. By
`scaledExpansion_splitBound`, split bounds of $\hat C$ at $v+\psi$ are split
bounds of $C$ at $v$. The hypothesis on $g$ therefore transfers to $\hat C$ at
$v+\psi$. The element $h$ given by the statement for $\hat C$ fixes the toral
vector of $Z_0$. The product $h^{-1}g$ preserves every split bound of $\hat C$
at $v+\psi$, and hence every split bound of $C$ at $v$. This gives membership in
`C.splitStabilizer v`.
