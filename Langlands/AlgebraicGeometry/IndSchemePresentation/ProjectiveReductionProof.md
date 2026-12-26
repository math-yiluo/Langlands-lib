# Embedding projective truncations in the reduction

`projectiveReduction` proves `ProjectiveReductionStatement`. This
supplies the closed projective truncations used in the geometric
argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§3.4, proof of Proposition 3.4.1, p. 43.

Write $X$ for the scheme reduction and $M_n$ for a stage. A map to
$X$ and a map to $M_n$ with common source agree if their two families
in the presented functor coincide after every affine test. For two
such pairs and any two maps from a common scheme $T$ into their
sources, the two composites to $X$ are equal if and only if the two
composites to $M_n$ are equal. This follows from injectivity on affine
tests and the affine open cover of $T$.

Two maps from an affine scheme to $X$ agree in this sense with maps
to a single stage by exhaustivity, passage to the larger stage, and
naturality. Apply this comparison to two lifts in a valuative square.
Their equality after restriction to the spectrum of the fraction field
transfers to the common stage. Since that stage is projective, its
separatedness gives equality on the spectrum of the entire valuation
ring. Transfer this equality back to $X$. Local finite type
over a field gives local Noetherianity, hence quasi-separatedness, so
the valuative criterion proves separatedness.

For a stage take the closed subscheme $Z$ defined by the vanishing ideal
of its whole space. It is reduced, surjects onto the stage and is
projective. On affine opens of $Z$, the image condition defining $X$
provides lifts of the stage map. The equality comparison proves that
they glue on overlaps. For any affine test mapping into $Z$, the same
comparison on the pulled-back open cover identifies the glued map with
the lift prescribed by the image condition.

The inclusion of $Z$ into its stage is monic, so the comparison also
makes $Z \to X$ monic. This map is proper since $Z$ is proper and $X$
is separated over the field. A proper monomorphism is a closed immersion.
