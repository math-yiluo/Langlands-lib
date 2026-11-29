# Maps into Kummer root schemes

The root scheme `Scheme.kummerCover Y n f` parametrizes \(n\)-th roots of a
global function \(f\) on \(Y\). Its tautological section `kummerRootSection`
is pulled back from the adjoined root in \(\Gamma(Y)[T]/(T^n-f)\). The
pullback square and the equation for that adjoined root give
`kummerRootSection_pow`.

For \(g\colon X\to Y\) and a section \(r\) with \(r^n=g^*f\), the ring map
that sends the adjoined root to \(r\) gives `kummerCoverLift` over \(g\).
The defining projections verify the base map and the root equation of the
lift. Two maps into the root scheme agree if they agree on the base and
pull back the tautological section to the same value. This follows from
pullback extensionality, the global sections–spectrum adjunction and
extensionality for maps out of the adjoined-root algebra.

The pullback of a root scheme along `g` represents the roots of `g.appTop f`.
`kummerCoverMap` sends its tautological root to the one over the pullback
base, and `isPullback_kummerCoverMap` proves the pullback property by the
lift and uniqueness above.

For a global function \(\zeta\) on \(Y\) with \(\zeta^n=1\) and a natural
number \(m\), the imported root substitution `kummerVadd ζ hζ m` is the
endomorphism of the root scheme over \(Y\) that multiplies the tautological
root by the pullback of \(\zeta^m\); this is `kummerVadd_appTop_root`. These
statements hold for every natural number \(n\). For \(n>0\) the function
\(\zeta\) is a unit and the substitutions are automorphisms of the root
scheme over \(Y\) given by multiplication by powers of \(\zeta\). The
substitutions for \(\zeta\) and for its pullback along \(g\) commute with
the base-change map (`kummerVadd_comp_kummerCoverMap`).

When two maps specify roots over the same base map, `kummerCoverMul` lifts
their product to the cover of \(fg\). The substitution exponents add because
the scalar factors on the two roots multiply (`kummerCoverMul_vadd`). For a
unit \(f\) and \(n>0\), the tautological root is a unit. `kummerCoverInv`
takes its inverse to produce a root of \(f^{-1}\). For \(n>0\) and
\(\zeta^n=1\), the substitution index changes sign in \(\mathbb Z/n\)
(`kummerCoverInv_vadd`), because inversion replaces each root of unity by
its reciprocal.

These constructions use the root algebra and translations of
`WeilConjectures.AlgebraicGeometry.FundamentalGroup.KummerTorsor`. They give
the root-scheme operations behind the Kummer character line in Laumon 1987,
Remarque (1.1.3.7), p. 140, and the change of variables in Proposition
(1.4.3.2)(iii), p. 150.
