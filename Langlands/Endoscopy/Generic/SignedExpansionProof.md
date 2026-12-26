# Fourier dilation on the fixed Lie algebra

The theorem `signedExpansion` proves `SignedExpansionStatement` at every pair of
universe levels $h$ (the acting group $H$) and $w$ (the representation space).
The geometric data of the statement do not depend on the representation; the
expansion is then derived for each admissible representation with a twisted
extension whose twisted distribution $D$ has a bounded Fourier germ on one
tensor factor.

## Data independent of the representation

Apply `signedTests` first. It supplies the continuity of the twist, the
commutation of the $H$-action with scalars, the positivity of $\delta$ and
$\tau$, the clopen conjugation-invariant neighbourhood $V$ of $1$, the
exponential chart $f$, the symmetric nondegenerate trace form $\beta$, the
scalar sequence $t_n \to 0$, the Haar scale $c > 0$, the twisted push $P$ with
its fibers, and a test $u$ of mass one. These are exactly the first clauses of
the conclusion. It also supplies, for every germ satisfying `SignedGermData`, a
positive constant $s$ and compact Whittaker tests for the germ
`normalizeSignedTerm Γ r₀ s`, which rescales the term at $r_0$ by $s$ and
divides its coefficients by $s$.

The private lemma `rescaleGroup` shows that a quotient orbital integral for
$\nu$ is also one for $c\nu$: both the group and the stabilizer Haar measures
are multiplied by $c$, and by `IsCompatible.smul_smul` the quotient measure is
multiplied by $c/c = 1$, so the integrals and the distribution are unchanged.
Hence the hypothesis on quotient orbital integrals holds for $c\nu$, and
`signedCone` applied to $c\nu$ gives an invariant map, a character germ
$\Gamma$ with `SignedGermData (c • ν) i z Γ r₀`, and `Γ.InvariantFiber`.

## The expansion for one representation

Fix an admissible representation with twisted extension, a neighbourhood $Z$
of $0$ whose annihilator lattice is Howe finite, and a mass-one test $v$ for
which $D \circ P(v)$ has a bounded Fourier germ: an orbitally supported
distribution $Q$ with compact support set, agreeing with $D \circ P(v)$ in the
chart near $0$. Since $t_n^2 \to 0$, `HoweGerm.bounded` places the restrictions
of the square dilates of $Q$ to the lattice-invariant tests in one
finite-dimensional space. The twisted distribution vanishes on twisted
conjugation differences by `twistedDifferences_le_ker`, and the twist fixes the
image of $\iota$. Therefore `twistedHowe` gives coefficients $a$, $d$ such that
`Γ.withCoefficients a d` is a twisted germ expansion of $D$ on every
normalized lift.

## Normalization

Changing coefficients does not change the orbits or the distributions, so
`Γ.withCoefficients a d` still satisfies `SignedGermData`. Applying the second
part of `signedTests` to it yields $s > 0$ and the normalized germ
$A$ = `normalizeSignedTerm (Γ.withCoefficients a d) r₀ s`, together with its
germ data, the two homogeneity laws, the linear independence of the Fourier
transforms of its regular terms and compact tests isolating the term at $r_0$
with factor $r = \sqrt{\tau}/\sqrt{\delta}$. The tests come with an equivalence
between expansions by $A$ and by `Γ.withCoefficients a d` on the lift of $u$,
so $A$ expands $D$ on that lift, with some neighbourhood $L$ of $0$.

Finally let $v'$ be any test of mass one. For $\varphi$ supported in $L$, apply
`twistedPush` with the group element $1$ and the scalar $1$ to the chart
transport $q$ of $\varphi$. It shows that $P(v')(q) - P(u)(q)$ is a twisted
conjugation difference, which lies in the kernel of $D$. So $D$ takes the same
value on the lifts of $\varphi$ through $v'$ and through $u$, and the expansion
by $A$ holds on every lift of mass one.
