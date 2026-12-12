# Fixed vectors in the absence of elliptic regular elements

`nonEllipticFixedVector` proves `NonEllipticFixedVectorStatement` for the
whole linear real reductive class. For `k ∈ K⁰`,
`subset_expUnit_image_of_isCompact` gives `k = exp Y`, with `Y ∈ 𝔨`, in the
linear realization.
The proof takes a maximal commutative subspace in the centralizer of `Y` in
`𝔨`. This subspace contains `Y` and is also maximal commutative in `𝔨`.

If its centralizer in `𝔭` vanished, the Lie centralizer decomposition would
make the subspace a compact Cartan subalgebra `𝔱` of `𝔤`. By
`exists_regular_exp_fixedSubalgebra_eq_cartan`, an exponential from `𝔱` is
regular with fixed Lie subalgebra `𝔱`. Since `𝔱 ∩ 𝔭 = 0`, the Cartan
coordinates of the group centralizer have zero `𝔭`-coordinate. The centralizer
is therefore compact by `isCompact_centralizer_of_fixed_pSpace_eq_zero`.
Intersecting it with the closed zero group gives the compact centralizer
required by `IsEllipticRegular`, a contradiction. A nonzero vector in the
centralizer in `𝔭` commutes with `Y`, hence is fixed by `Ad(k)`.

The proof uses the fundamental Cartan construction in Wallach, *Real Reductive
Groups I* (1988), §2.3.4, printed pp. 57–58, and the Cartan decomposition in
Lemma 2.1.5, printed p. 44, and Theorem 2.1.8(1), printed p. 46. Harish-Chandra,
*Discrete Series for Semisimple Lie Groups II* (1966), printed p. 77, describes
elliptic elements by membership in compact Cartan subgroups.
