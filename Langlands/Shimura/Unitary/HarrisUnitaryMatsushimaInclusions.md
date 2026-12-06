# Spectral inclusions in compact quotient cohomology

`HarrisUnitaryMatsushimaSummand.inclusion` is the inclusion of the compact-finite coefficient module of a spectral summand into the smooth functions on the quotient. It intertwines the compact and Lie algebra actions by their defining restriction identities.

`exists_harrisUnitaryMatsushimaInclusions` identifies the surjection in Matsushima's decomposition for the compact quotient. It applies for `1 < n` and a discrete subgroup with compact quotient, and uses the differential of smooth right translation. For each degree and finite-dimensional coefficient representation with its differential, the sum of the maps induced by the spectral inclusions surjects onto the relative cohomology of smooth functions.

The proof uses the discrete Hilbert decomposition and the smooth projection, finiteness and separation results of `HarrisUnitaryMatsushimaSpectrumProof`. The equivalence from the cohomology of each compact-finite constituent to the cohomology of its smooth part is induced by inclusion. The inverse of the smooth cohomology decomposition sums the smooth-part inclusions. On each direct-sum generator, functoriality identifies the composite with the map induced by the corresponding compact-finite inclusion. The coefficient maps in that composition agree on pure tensors.

`HarrisUnitaryMatsushimaSummand.exists_monic_squareSum` gives a polynomial in the sum of squares of the real right derivatives that kills a given vector in a compact-finite summand. Compact finiteness places that vector in a finite-dimensional compact-stable space in the constituent. The preservation result in `HarrisUnitaryConstituentClosure` lets the square-sum operator restrict to this space, so its characteristic polynomial supplies the monic annihilator.

The identification of the cohomology map follows the sum of inclusions in Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, second edition, VII.5.1–5.2, pp. 147–148. The polynomial statement is a consequence of the compact-stable preservation lemma and Cayley–Hamilton.
