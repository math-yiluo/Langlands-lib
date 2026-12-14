# Forcing the lowest compact type by translation

Write $b(λ)=λ+ρ-2ρ_K$. The predicate `ForcesBottomWeight` says that an admissible module with scalar central character at $λ$ and compact highest weights supported on positive root shifts from $b(λ)$ has the weight $b(λ)$ whenever at least one of its compact highest weights has height at most $H$ above $b(λ)$. Height means imaginary evaluation at $X₀$.

`forcesBottomWeight_of_dominant_shifts` establishes this predicate at $λ+δ$ when $λ$ is imaginary dominant, $δ$ strictly dominant and analytically integral, and $b(λ)+β$ compact dominant integral for every positive root sum $β$ of height at most $H$. Choose a minimal weight by `exists_minimalCompactWeight_of_bound`. Construct a translation factor with highest weight $-δ$ for the opposite positive system. Cyclicity and Lie irreducibility supply the weight support, lowest line, and normalized Cartan involution. Applying `eq_nil_of_minimalCompactWeight` to this factor forces the minimal displacement to vanish.

`eventually_forcesBottomWeight` applies this argument at $λ+(n+1)δ$ for every sufficiently large natural $n$, assuming dominance of $λ$ and analytic integrality of $λ-ρ$. The uniform dominance lemma in `CompactCartanBoundedRootSums` supplies the translated compact weights at $λ+nδ$.

`bottomWeight_le_range_of_forced` applies the criterion to an embedded module. The embedding pulls back admissibility, scalar central character and the support restriction. When the ambient bottom highest space has dimension one, a nonzero bottom vector in the image spans that line. These are internal consequences of the tensor and height arguments and require no irreducibility of the ambient module.
