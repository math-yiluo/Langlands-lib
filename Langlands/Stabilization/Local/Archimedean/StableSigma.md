# Stable spectral coefficient of rational theta

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.6.3, printed p. 1093, lemma and (1). The recursion for the test functions
is IX.6.1, pp. 1091–1092. Fix the bottom Levi $\tilde M$ in the quasi-split
inner case. Write $D$ for $D_{\mathrm{temp},0}(\tilde M(\mathbb R))$ with
the dual measure line and $D_0$ for its stable subspace. Realize the
coefficient spaces of the groups under consideration in a common space
$U$ of temperate multipliers on the imaginary axis, using the inclusions
implicit in the sum on p. 1093. For the top group this is intended to be
$U^{\tilde G}_{\tilde M}$. These spaces and inclusions are inputs.

`stableSigma` constructs a linear map $D_0\to U\otimes D$ by
\[
 \sigma_G=\rho_G|_{D_0}-
   \sum_{s\ne 1} i_{\tilde M}(\tilde G,G'(s))\,\sigma_{G'(s)} .
\]
`StableSystem` supplies the proper elliptic parameters, their strictly
smaller groups, and the Levi coefficients computed from endoscopic data.
Lean adds the summands with negated coefficients.

`StableSigmaStatement` asserts that this is the unique linear map satisfying
\[
 S^{\tilde M}(\pi,X,S\theta_{\mathrm{rat},\tilde M}^{\tilde G}(f))
 = \int_{i\mathcal A_{\tilde M}^*}
    I^{\tilde M}(\sigma_G(\pi;\lambda),f_{\tilde M})
          e^{-\langle\lambda,X\rangle}\,d\lambda .
\]
Here $f$ runs through the ordinary orbital classes (in the application,
the $K$-finite classes), $\pi\in D_0$, and $X$ runs over the height space
`E`. `θ` is the ordinary rational row and the left side uses the
`StableSystem.stableTheta` recursion with stable height evaluations `Y`.
`R G f` is the bottom constant term. `rhoPairing` sends $u\otimes d$ to
$t\mapsto u(t) I(d,R_G f)(t)$, a Schwartz function. `heightCoefficient`
uses Euclidean volume and $\lambda=2\pi i\,t^\flat$.

The ordinary Fourier identity for `J` and `ρ` and separation by `rhoHeights`
are hypotheses from IX.5.7, as in `RhoSpectrumStatement`. The stable
evaluation pulled back by `pst` must agree with `J` on $D_0$.
The descent hypothesis is IX.6.1 at the proper endoscopic groups.
The identity $(f^{G'(s)})_M=f_{\tilde M}$ used in IX.6.3 is required
for some ordinary representative of each transferred class, under the
identification of the maximal datum with the bottom Levi.

For (1), any subspace $L\subset D$ taken by all ordinary coefficients into
the image of $U\otimes L$ has $D_0\cap L$ taken into the same image by
$\sigma_G$. Apply this to the induced elliptic blocks of IX.5.7 (7)
with fixed $\mu,\lambda$, using `RhoBlocksStatement` for the ordinary
inclusions. The stable induced block lies in the intersection. The stronger
inclusion of the whole image in $U\otimes D_0$ is IX.6.4 and is separate.
