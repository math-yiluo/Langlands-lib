# Convexity of the positions fixed by a rational point

`Chart.fixer_inf_le_of_segment` follows directly from the geometric
split bounds in `FacetBase`. It concerns the full fixer and all rational
toral points, without requiring the positions to avoid walls.

For a fixed geometric Lie vector and a depth \(d+v(\chi)\), the toral
inequalities have affine left sides in \(v\). The root inequalities have
left sides \(d+v(\chi-\alpha)\). Each is bounded by its larger endpoint
value along the segment.

Decompose a vector into the toral part and the sum of its individual
root components. The toral part satisfies the same bound everywhere.
The root vector for \(\alpha\) has depth \(v(\alpha)\). If a rational
point fixes both endpoints, its adjoint therefore preserves these bounds
at the intermediate point by the affine inequalities. Scaling the root
vectors and adding the pieces gives preservation for arbitrary vectors
by `FixesRational.splitBound_smul`, `splitBound_add` and `splitBound_sum`.
Applying the same argument to the inverse gives the reverse implication.
Height zero is already supplied by either endpoint.
