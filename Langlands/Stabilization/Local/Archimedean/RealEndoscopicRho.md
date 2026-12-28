# The spectral coefficient of the endoscopic rational map

`RealEndoscopicRhoStatement` gives the transfer construction in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.6.8, pp. 1096–1099.
The coefficient in the displayed height formula on p. 1097 is read with the
endoscopic superscript, as in the lemma's declaration and the concluding sum
on p. 1098. Its equality to the ordinary coefficient is the separate IX.6.9.

Fix the real height space `E` and identify it with the height spaces of the
relevant elliptic Levi data `e : J`. The spaces `C.Q`, `M`, `V` model the
ambient invariant tests, Levi tests and almost compact Levi classes. `D`
models the direct sum of normalized tempered distributions on the Levi
components, with measure factors understood. `I` evaluates a distribution on
a Levi test as a Schwartz function of the imaginary twist, `R` takes constant
terms, and `Y` evaluates a distribution at a height. The Fourier convention is
that of `RhoSpectrum`. The spaces and maps are parameters.

For each `e`, `F e` specifies the stable subtraction and the first map of
IX.6.6 for rational theta. `FirstSpectrum` supplies its bottom Levi spectral
data. In particular `A₀ ≤ A` models the stable tempered subspace. All
multipliers are already viewed in the common space `U` on the imaginary
axis, taking the inclusion IX.6.8 (1) as input. Each multiplier has moderate
growth with its derivatives in the sense of `Function.HasTemperateGrowth`.
For each parameter $s$, the condition `Stable` from IX.6.4 puts the recursive
`stableSigma` in the image of $U\otimes A_0$. The linear lift `sigma` allows
one to form the sum (2)

$$
\rho_e=\sum_s i_s(1\otimes\mathrm{transfer}_e)\sigma_s
$$

with the `EndoscopicFamily.coeff` indices of the same first map.

The hypotheses include the stable Fourier formula IX.6.3, compatibility of
twisted character evaluation on transferred constant terms (`Matches`),
assembly of `Θ` with these first maps, compatibility of `Y` with transfer,
and the possibility of writing every element of `D` as a sum of transfers.
The IX.5.7 separation argument is supplied by `RhoSpectrumStatement` with
its zero-twist separation, twist realization and dense interpolation hypotheses.
The statement assumes these inputs on the indicated spaces.

It gives (3) for each `e` and a unique linear map $\rho:D\to U\otimes D$
satisfying the endoscopic height formula

$$
Y(\pi,X,\Theta(f))=\mathcal F\bigl(\mathrm{rhoPairing}(R f,\rho(\pi))\bigr)(X).
$$

For every decomposition $\pi=\sum_e\mathrm{transfer}_e(q_e)$ it gives
$\rho(\pi)=\sum_e\rho_e(q_e)$.
