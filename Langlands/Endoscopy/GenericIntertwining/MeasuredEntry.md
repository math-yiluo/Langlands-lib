# Returning a measured Weyl integral to a specified parabolic

These are changes of presentation of the unnormalized operator of
AGIKMS v3, §1.7, p. 24, used when comparing representatives in
§§2.1–2.3. The source and the returned target have the same embedded
Levi. The target may be supplied in any presentation carried onto the
standard target by the given representative.

For a lift $u$ carrying the specified target $Q$ onto the final
parabolic, `entry` applies inverse left translation after the Weyl
operator. Thus the value at $g$ is the original output at $\tilde u g$.
`realizes_entry` identifies $Q$ with the pullback using both subgroup
equalities. Projecting a common coordinate measure to the two quotients
gives the pushforward identity needed for `realizes_toLeviIntegral`.

Suppose that $c$ first transports the entire source decomposition and
that $w$ is a Weyl lift from the transported source. `returnEntry`
uses the exact product $\tilde u=\tilde w\tilde c$. It applies
$L(\tilde c)$ to the input, applies the operator for $w$, aligns
the inducing representations, and pulls back the output by $\tilde u$.
The alignment has discrepancy one even if $\tilde u$ is a nonidentity
Levi element. `realizes_returnEntry` identifies $w$ with the residual
lift, uses `Conjugator.realizes_translate` and composes the projection
of the slice measure with the residual quotient map. This proves
absolute convergence and the common-Levi integral formula from the
original realization and the two specified measure projections.
