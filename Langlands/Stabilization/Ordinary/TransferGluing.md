# Evaluating ordinary transfer at a common level

This is a linear consequence of the finite transfer equations in
[`AdelicTransfer`](../../Endoscopy/Global/AdelicTransfer.md) and the
kernel criteria in [`ProjectedTransfer`](ProjectedTransfer.md).

For one fixed transfer datum \(D\), `ProjectedTransfer.Family` assigns to
each index \(i\) a set \(V_i\) containing the exceptional places and maps
\[
 r_i : \mathcal H_{V_i} \longrightarrow X,\qquad
 v_i : \mathcal H'_{V_i} \longrightarrow Y .
\]
Here the domains are the source and target tensor spaces. Each pair of
maps satisfies `Compatible` for its own selected regular rows. The lemma
`Compatible.embed` allows an injective map into the common space \(X\)
after a local realization.

`Enlarges i j` means \(V_i\subseteq V_j\) and says that extending by the
source and target units preserves \(r_i\) and \(v_i\), respectively.
`Directed` requires a common such enlargement for each pair. `Covers`
requires only that the union of the images of the \(r_i\) be \(X\).
This allows each individual range to be a proper subspace.

Assume `TransferData.Hypotheses`, including local transfer and the unit
fundamental lemma. In `pull_enlarge`, take a matching target by `existsAt`.
The two extended tests still match by `TransferData.enlarge`, so
`Compatible.pull_match` and the equality of target evaluations give the
same pullback. In `agree`, two source representatives of the same vector
have equal realizations at a common enlargement. There `Compatible.pull_eq`
applies.

`Family.glue` takes the pullback at any chosen representative. The preceding
agreement lets us check additivity at a common enlargement and scalar
multiplication at one level. For every matching pair \((f,g)\),
`glue_match` gives
\[
 \operatorname{glue}(r_i f)=v_i g .
\]
This determines the map uniquely by coverage and existence of matches
(`glue_unique`). The construction leaves the geometric verification of
the kernel conditions, coverage and the enlargement laws as hypotheses.
