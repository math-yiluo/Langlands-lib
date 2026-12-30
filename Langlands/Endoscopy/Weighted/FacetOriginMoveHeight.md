# Character heights for shifts of both endpoints

The bounds in `FacetOriginMove` depend only on roots. To recover the
height in `Chart.CarriesTo`, this module keeps track of how a shift
evaluates on the whole weight lattice.

`Chart.PowerShift` prescribes the chosen powers of a uniformizer on all
weights. For a tame position $v$, the power law gives a homomorphism from
the weight lattice to the units of the separable closure. Transport it to
the pinned torus and apply `exists_characterValue_eq` to obtain
`Chart.exists_powerShift`. This is the construction of `FacetShiftProof`
with the original position retained. Restricting to roots gives the
ordinary shift at any position having the same root values.

`OriginMove.coeff_sections` compares the base change equivalence for
coefficient points with the one used by the origin model. Hence
`eval_base` identifies the evaluation of a base-changed rational
character with its evaluation on the geometric point. On a power shift,
`Chart.character_point` and the normalization of the chosen powers give
the prescribed valuation. On an integral section, evaluation of any
geometric character has valuation zero, since both the section and its
inverse have integral character values.

Let $H$ be a power shift at $v$ and $J$ one at $w_0$, where $w_0$ and
$w$ agree on roots and restrictions of rational characters. If the
generic point of a section is $Jg^{-1}n_KH^{-1}$, then for any rational
character $\chi$ with restriction $\lambda$ the preceding calculation
gives
$$
0=w_0(\lambda)-\nu(\chi(g))+\nu(\chi(n_K))-v(\lambda).
$$
The height of $n$ is the negative of the third term. Rearrangement
therefore gives the height clause of `OriginMove.carriesTo`. The bounds
clause follows from the description of integral sections in the origin
model and `OriginMove.bounds_iff`.
