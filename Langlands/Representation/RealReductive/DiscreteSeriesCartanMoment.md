# Discrete series from proportional restrictions to a compact Cartan

When `R.zeroGroup = ⊤`, `regularCompactCartanRestriction` pulls a function
on `R.zeroGroup` back along the inverse of `fullSliceEquiv` on the regular
elements of the compact Cartan subgroup. This is precisely where the
character enters the integral `cartanMoment`.

The lemma `IsDiscreteSeriesCharacterFormula.regularCompactCartanRestriction_eq`
uses `eq_on_compactCartan_of_same_characterFormula` to show that a fixed
parameter determines this restriction. More generally, suppose that two
restrictions satisfy $\Theta|_{B_{\rm reg}}=c\,\Psi|_{B_{\rm reg}}$.
The discriminant and the orbital integral in the moment are the same for
both functions. Pulling the constant out of the integral gives
$M_f(\Theta)=c M_f(\Psi)$ for every test function $f$. In particular,
equality of restrictions gives equality of moments.

For a connected group, let the two functions be regular characters of
irreducible discrete series $\pi,\sigma$ for the same Haar measure and
trivial split character. Choose a nonzero compact-finite vector of $\pi$
and use its diagonal coefficient with the group argument inverted as $f$.
With probability Haar measure on the compact Cartan, elliptic orthogonality
applied to $\pi$ twice gives $M_f(\Theta)\ne 0$. Thus both $c$ and
$M_f(\Psi)$ are nonzero. Elliptic orthogonality for $\pi,\sigma$ now gives
an intertwining isomorphism. This identifies the representation even when
the compact Cartan formula only specifies the restriction up to a scalar.
