# Matching full transporters under change of restricting parabolic

`leadingReduction` proves `LeadingReduction` using the fixed-cell expansion and
the two orbit formulas as hypotheses. The argument compares the leading terms
before inducing them back to the ambient space.

## Common representatives

Write $C,R$ for the two restricting charts and $D$ for the inducing chart.
A transporter at $x$ for $C,D$ also gives one for $R,D$ because the embedding
and origin agree. Its origin relation gives
$$
z_D\alpha(x)z_R^{-1}=i_D(a^{-1})x,
$$
so the new double coset is fixed. Moreover, if two full transporters represent
the same double coset for one restriction, `leviDoubleCoset` makes them differ
by an element of the inducing Levi on the left. Thus they represent the same
double coset for the other restriction too.

Choose one full transporter for each leading fixed cell for $C,D$. Projecting
these representatives to the leading fixed cells for $R,D$ is injective by
the preceding observation. For surjectivity, take a transporter on the $R$
side and view it on the $C$ side. Its chosen representative there projects
back to the desired cell. This proves `bijective_indices`.

## Trace comparison

For the given series and parameter, `series_model` realizes the induction from
the imaginary twist of the Levi pair. In each restriction, `extend_reps` uses
the above bijection on the leading subset and chooses any representative on
the other fixed cells. Apply `Expansion` with this family. Reindex the leading
sum by the bijection and use `FullOrbit`. The representatives, transported Levi
maps and origin corrections agree for the two charts, so the resulting
transported distributions are identical. For each remaining term `ProperOrbit`
gives either zero or a generator of `Graded.lower` in the stated dimension
range. Thus `common_sum` expresses each Jacquet trace modulo that submodule
by the same sum. Subtract the two congruences to obtain `LeadingComparison`.
