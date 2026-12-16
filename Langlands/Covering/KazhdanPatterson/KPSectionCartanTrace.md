# Compact Cartan traces on the tame cover

Take a weakly decreasing integral exponent tuple $b$ with last entry zero, and put $a_i=\varpi^{b_i}$. Write $d$ for `kpDiagonalHalfModulus`. For a tuple of parameter values $z$, `kpSectionCartanValue` is $d(a)$ times the linear Cartan sum at the product of the character of $z$ and the linear lattice modulus. The scalar character in the model is `kpTupleCentralCharacter` for the given identification with a $p$-adic field. `kpSectionCartanSpectrum` chooses an ordering of a given unordered parameter to compute this number, and takes value zero at `none`.

`kpSectionCoverCartanTest` starts with the characteristic function of the double coset of the section of $\operatorname{diag}(a^n)$ for the lifted integral group $\widetilde K$. It multiplies by $d(a^n)$ and applies the anti-genuine projection multiplied by the order of the covering kernel.

Under the tame Hilbert pairing, normalized splitting, field identification and standard generator hypotheses of `KPSectionSpectrum`, `kpSectionCoverCartanTrace` computes its trace on a genuine irreducible admissible representation. For Haar measure $\nu$ this is

$$
 |\mu_n(F)|\,\nu(\widetilde K)\,\texttt{kpSectionCartanSpectrum}(t),
$$

where $t$ is `kpSectionSpectrum` with the given data. Indeed the projection preserves genuine traces. The unscaled double coset indicator has trace zero when there are no integral fixed vectors, and otherwise its trace is the mass of the subgroup times the corner character on the normalized double coset.

For a fixed line, `kpSectionCoverCartanValue` gives the comparison for every ordering of the parameter. Use the central character compatibility in `KPSectionSpectrum` to construct a canonical tame principal series with the same central character and that tuple. The fixed-centre standard parameter formula and the comparison of corner characters identify the two actions on the integral lines. In the principal series the normalized fixed vector evaluated at the identity gives the spherical vector formula of `KPTameSeriesVector`. As in the standard test calculation, `CoverSphericalModel.cornerCharacter_eq_cartanSum` now computes the covered corner character. Apply `kpTame_cartanSum_eq` at the full exponent tuple $b$ and multiply by $d(a)$ to obtain the stated linear value. This calculation uses the scalar action of the centre on the principal series and works also for a reducible series.
