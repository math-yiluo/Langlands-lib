# Localization of the distinguished finite class

`FiniteLocalComparisonStatement` states the finite-index identity used in
the proof of Corollary 3.3.8 in T. Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations* (2018),
`kaletha-global-rigid-inner-forms-2018`, §3.3 (PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`).
The corollary compares two classes with values in the inverse-limit band
over a local field. Its proof compares the projections to the finite
bands, the step isolated here. See also the use of this comparison before
Lemma 3.5.3 in §3.5.

Fix lifts of the places of $F$, an admissible finite index $i$, and a
continuous normalized cocycle $c$ representing a distinguished class
in $H^2(F,P_i)$. At a place $v$ let $D_v$ be the absolute Galois group
of $F_v$, and $j_v$ its decomposition homomorphism. For any canonical
local extension $W$ and normalized continuous section $s$, put
$$
 d_v(\sigma,\tau)=p_i\operatorname{loc}_v^P(s(\sigma)s(\tau)s(\sigma\tau)^{-1}),
$$
where the factor set is read in the local band. The assertion is that
there is a continuous $b:D_v\to P_i(\bar F)$ such that
$$
 c(j_v\sigma,j_v\tau)b(\sigma\tau)
 = b(\sigma)\,{}^{j_v\sigma}b(\tau)\,d_v(\sigma,\tau).
$$
Thus the two restrictions agree as cohomology classes. The chosen
embedding identifies finite geometric band points over $\bar F$ with
those over $\overline{F_v}$ by `LevelPoints.extendEquiv`. The map
`geometricLocalization` transports the local image back along this
identification. The equation includes the places outside the finite set,
where `proj_geometricLocalization_outside` makes $d_v$ trivial.
The canonical extension uses `placeInvariant` at $v$. This file states
the comparison without proving it.
