# Complex principal series for the selected slice span

Fix a complex place and a product splitting $C$ of its cover that preserves the coefficients and induces the given matrix coordinates. Suppose the adelic projection is a local homeomorphism and the coefficients have exponent dividing $n$. For a continuous inducing character and its root-power Hecke character, `kpComplexSelectedSliceRealization` supplies diagonal parameters $k,e$ and a complex presentation $d$ of the local root character with
$$d.\mathrm{weight}=n(k_i-k_j),\qquad d.\mathrm{exponent}=n(e_i-e_j).$$

These choices work simultaneously for all genuine, smooth induced, compact-finite functions with a joint selected factor and normalized tails. When the place is selected, each member $\psi$ of its slice span admits a complex flat family $F$ of weight $k$ with $F(e)$ compact-finite. For every $\nu$ and local lift $y$, writing $C(y)=(a,x)$ gives
$$H_\nu(y)\psi(y)=\varepsilon(a)F(\nu+e)(x),$$
where $H$ is the local height character.

The proof uses the adelic embedding of $C^{-1}(1,x)$. Its projection is the single-place inclusion, so `continuous_lift_of_isLocalHomeomorph` gives continuity using openness of powers near the identity in the complex linear group. `kpComplexPlaceFlatRestriction` supplies the diagonal parameters and `kpComplexPlaceRootWeights` computes the root data.

The image under local restriction of the submodule of genuine induced functions contains the slice span by `kpSelectedSliceSpan_le`, since right translation preserves both properties. Choose such a lift of $\psi$, twist its inducing law by `flatBorelFamily_inducedLaw_iff` and apply the flat restriction at the identity. The height there is one. At $e$ this family is the split pullback of $\psi$, which is compact-finite by `kpArchimedeanSelectedSlices` applied to the original factored function. Finally $y$ is the product of the coefficient $a$ and the split lift of $x$. Genuineness gives the coefficient in the displayed formula and the height depends only on the projection.
