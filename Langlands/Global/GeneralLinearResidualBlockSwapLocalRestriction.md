# Local parabolic restriction of a twisted two-block section

Fix a section $\varphi$ spherical outside $S$ in the sense of `IsSphericalSectionOutside` and an adele $g$ with trivial component at a finite place $v$. For a complex parameter $s$, `exists_blockSwapLocalCoefficient` expresses the value of the twist at $g$ times a local upper parabolic point with diagonal blocks $a,d$ as

$$
  \operatorname{levFactor}_s(\iota_v(a,d))\,
  \operatorname{levFactor}_s(M)\,p(M\iota_v(a,d)).
$$

Here $\iota_v$ places the two blocks at $v$ and uses the identity elsewhere. The last two factors form `blockSwapLocalCoefficient`. Both the adelic Levi element $M$ and the function $p$ in `sphericalPairSpan` can be chosen independently of the local argument.

The proof uses `exists_parabolic_compact_away` to factor $g$ while retaining a trivial component at $v$ in each factor. The inserted matrix commutes with the compact factor. `twoBlockShape_eq` identifies the two block conventions, and `adelicAt_twoBlockLevi` compares the Levi embeddings by the formula for the block diagonal matrix. Invariance under the unipotent radical removes the two unipotent factors, using conjugation by the Levi for the local one. Evaluating the twist at the resulting Levi translate of the compact element gives the formula by multiplicativity of `levFactor`.

At a place outside $S$ and the exceptional sets of spectral presentations of the first realization and the dual of the second, `blockSwapLocalCoefficient_hecke` gives their two Hecke equations separately, assuming irreducible admissible local components. This follows by writing out the two blocks of the Levi product and applying `sphericalPairSpan_localHecke`.
