# Spherical convolution from separating Levi coefficients

Let $P$ be the standard parabolic of $\mathrm{GL}_{r+1}(F)$ with block sizes $d_j+1$ over a nonarchimedean local field. Write $m$ for the image of $p\in P$ in its Levi subgroup. For nonzero complex $z_j$, `blockUnramifiedCharacter` is the product $\chi_z(m)$ of the unramified determinant characters with uniformizer values $z_j$. Given a Levi representation $\rho$ on $V$, `twistedSectionAction` sends $p$ to
$$\delta_P^{1/2}(p)\,\chi_z(m)\,\rho(m).$$

Suppose the intertwining maps from $\rho$ to the external tensor of the given local representations separate vectors, and that those local representations have spherical spectra $s_j$. Let $f$ be right spherical with the displayed left covariance. Then `standard_integral_twistedSection` gives, for any algebraic linear functional $L$ on $V$, any point $x$ and standard Hecke element $T_i$,
$$
 \int T_i(g)L(f(xg))\,dg = c_i\left(\bigsqcup_j z_j s_j\right)L(f(x)).
$$
Here $c_i$ is `standardHeckeScalar` and the integral uses `sphericalHaar`.

This is derived from `cornerAction_of_isSubquotientOf_twistedProductInduced_eq_twistedBlockSpectrum` applied to the full normalized induced representation as a subquotient of itself. On pure tensors the blockwise twists contribute the product character, so the separating maps intertwine the two parabolic actions after twisting. Postcomposition with these maps separates induced sections by evaluation at each argument. The section $f$ is a smooth vector because its right stabilizer contains the spherical open subgroup. By `integratedAction_intertwiner` the difference between the Hecke action and the required scalar action maps to zero under every induced map, hence vanishes. Composing evaluation at $x$ with $L$ gives `inducedValueFunctional`, and `integratedAction_dual` gives the stated integral without continuity assumptions on $L$.

`separating_blockTensor_of_multiplicity` supplies the separation hypothesis when each source block is equivalent to the chosen local representation tensored with a trivial multiplicity space. It specializes `hasSeparatingIntertwiners_external_of_multiplicity` to the block Levi.
