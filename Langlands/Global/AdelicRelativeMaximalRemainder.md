# One-root decay of a relative maximal constant-term remainder

For a function automorphic on the standard parabolic quotient indexed by
`J`, take a simple root `α ∈ J`. The remainder after taking the ordinary
constant term along `removeSimpleRoot J α` gains a factor of
`relativeCharacterDecay` at `α` on the ambient Siegel chamber. The
hypothesis is the logarithmic Siegel chamber growth of every first orbit
derivative. The bound is uniform when the ambient right factor ranges
through a compact set.

The ordinary constant term agrees with the term along the ambient maximal
parabolic omitting `α`. This uses invariance under the inducing radical
and rational minimal parabolic. The constant term is automorphic along the
relative parabolic and invariant by the ambient maximal radical. Therefore
averaging the remainder along the latter radical gives zero. Its first
derivatives are differences of the first derivatives of the input and
their constant terms, by differentiation under the compact radical
integral. The torus-dependent chamber bounds pass through this integral
by enlarging the compact right factor. The ambient maximal remainder
estimate then yields the one-root gain.

The one-root gain applies
`StandardParabolicFamily.exists_siegelRootDecay_of_maximalConstantTerm_eq_zero`
(module `Langlands.Global.AdelicSiegelMaximalRemainder`). That theorem
takes a smooth function that is left invariant under the rational points
of a maximal radical and has zero constant term along it. From the chamber
growth of its first right-orbit derivatives it gains one inverse power of
the archimedean root scalar of the omitted simple root. It is a
first-derivative variant, proved in the Library, of the number-field
estimate of Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein
Series* (1995), I.2.10, pp. 30–33. The printed lemma (p. 30) bounds the
remainder `φ − φ_P` after the constant term along a maximal parabolic
with a prescribed gain `m_{P₀}(g)^{−tα}`, for any `t > 0`, from bounds on
the derivatives of `φ` by a suitable finite family of elements of the
universal enveloping algebra. Its proof (p. 33, (4)–(6)) fixes an integer
`h ≥ t` for which the series
`∑_{ξ ∈ ℤ^d ∖ {0}} (sup_{1≤ℓ≤d} |ξ_ℓ|)^{−h}` converges, where `d` is the
degree of the number field over `ℚ`. It then uses the bound (6) on the
derivatives of `φ` by the products of `h` elements of a basis of the Lie
algebra of `G_∞`. The Library theorem uses first derivatives only and
obtains the single inverse power.

In the necessity part of the proof of I.4.11, p. 76, Lemmas I.2.7 and
I.2.10 give the square integrability of the remainder `φ − φ_{P′}` on
`A_G ∖ S(α₀)`. Here `P′` is a maximal proper parabolic, `α₀` is the
corresponding simple root, and `S(α₀)` is the part of the Siegel set `S`
where `m_{P₀}(g)^{α₀}` is strictly larger than `m_{P₀}(g)^β` for every
other simple root `β`. The bound of I.4.1 by cuspidal data is not used
here. Constant terms are defined in I.2.6, p. 27, and automorphic forms on
a parabolic quotient in I.2.17, pp. 37–38.
