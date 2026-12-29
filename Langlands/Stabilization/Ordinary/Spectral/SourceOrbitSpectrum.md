# Orbital spectra on ordinary source tests

In Arthur, *A stable trace formula III*, §5, Lemma 5.1 (pp. 63–70), the orbital side on a fixed parabolic component and height uses a finite family of unipotent forms with spectral densities. See especially pp. 64–65 and 69–70 for the central translates. `SourceOrbitExpansion.orbitalSpectrum` derives the orbital input of `SampledSpectrum` for the geometric space `SourceCentre.doubleZeroTests`. The proof requires Fourier densities at at most one central representative.

## Hypotheses

Let $X$ be an ordinary nonarchimedean `SourceSpace` with identity twist, $C$ a `SourceCentre`, $Z$ its group of periods, and $D$ the valuation chart on the full central group. Supply `CentralTranslation.Measures` at every central point and a basis $b$ of `sourceOver X {1}` with label type $J$. Write $J_{z,j}$ for `sourceOrbitForm` and $q$ for a valuation class modulo the heights of $Z$. Consider a subspace $A$ of `C.compactTests`, a linear transform $\varphi$ on $A$ with spectral variable in $Y$, and a measured parameter space $(T,dt)$ with map $e:T\to Y$.

`SourceOrbitExpansion` has four requirements.

1. Every $f\in A$ is supported on the class $q$.
2. For $k\in\ker D$, the pullback $g(x)=f(kx)$ belongs to $A$.
3. There are functions $\omega$ and $\tau$ such that $\varphi(g)(e(t))=\omega(k)\tau_t(\ell(k))\varphi(f)(e(t))$, with $\tau_t(0)=1$. Here $\ell$ is the linear part of a second height chart $L$ on the centre, with torsion-free target.
4. If $q$ contains the height class of a central point, some such $z_0$ admits densities for all $J_{z_0,j}$. `ComponentDensity` is `FourierDensity` restricted to $A$. For each label, the product $\rho_j(t)\varphi(f)(e(t))$ must be integrable and its integral equal to $J_{z_0,j}(f)$ for every $f\in A$.

## Propagation and finite reduction

For a central point $z$ outside the class, `sourceOrbitForm_support` gives the zero density. This settles the whole comparison of densities if the class misses the centre. Otherwise, for $z$ in the class, choose $u\in Z$ so that $uz_0$ has the same valuation height as $z$. Write $z=kuz_0$ with $k\in\ker D$. Central pullback and the period relation from `SourceOrbitForms` give
\[
 J_{z,j}(f)=\zeta(u)^{-1}J_{z_0,j}(g).
\]
The kernel of $D$ is compact by `sourceCentralChart_compact`, so `zero_on_compact_height_kernel` gives $\ell(k)=0$. Substituting the spectral action in the integral for $g$ proves `all_densities`, with density $\zeta(u)^{-1}\omega(k)\rho_j$ at $z$. Multiplication by this constant preserves integrability.

`slice` combines these densities with compactness, support, period equivariance and `sourceOrbitForm_pull` to construct `CentralOrbitSlice`. A `SourceHeight` now gives finiteness of $J$ via the germ quotient at the identity. Under the topological group, Haar measure, affine character and invariant multiplier hypotheses of `CentralOrbitSlice.orbitalSpectrum`, this yields `OrbitalSpectrum`. The common kernel here is exactly `C.doubleZeroTests` for the translated basis by `sourceOrbitForm_doubleZero`, for any specified parabolic subset of labels. A finite sampling description of the discrete side is still needed to use `OrbitalSpectrum.localSpectrum`.
