# Fixed spaces in the compact picture

These lemmas give the compact realization needed in the fixed-vector Fourier image reduction (compare Silberger, *Introduction to Harmonic Analysis on Reductive p-adic Groups*, 1979, §5.5.3, pp. 348–349). They use the Iwasawa decomposition and the extension of a compact section from `CompactSections.extend`.

For an open subgroup $H$ contained in the level $K$, let `Fixed H χ` be the $H$-fixed subspace. Evaluations on $K$ separate vectors by Iwasawa decomposition. In finite dimension they therefore span the dual, by taking the double annihilator.

`exists_flat` identifies two such fixed spaces by equating their functions on $K$. An extension to a new inducing character with the same restriction is automatically fixed by $H$, since right multiplication by $H$ stays in $K$. Uniqueness from evaluations gives inverse maps and linearity.

`eval_section` allows the input vector in a reference fixed space to vary with the parameter. If every level evaluation varies as a Laurent row, so does evaluation at any group element after transport to the corresponding principal series. Indeed, writing the element as $pk$ with $p$ in the Borel and $k$ in the level, the additional factors are the fixed half modulus and evaluation of the inducing character on the torus projection of $p$.
