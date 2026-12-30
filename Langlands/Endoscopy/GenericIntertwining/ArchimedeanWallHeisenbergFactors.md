# Two compact factorizations on the reflected Heisenberg chart

These internal factorizations concern the group in `SU21.Coordinates` over ℂ/ℝ. They explain the choice of reflected plane coordinate for the inverse kernel of the same-Levi integral in AGIKMS, arXiv 2410.13504v3, Appendix A.6, p. 151.

Take $x=(z,\theta)$ with $0<\theta<\pi$, $\delta=\theta-\pi/2$ and $s=\mathrm{logScale}(x)$. Write $(\xi,t)=\mathrm{coordinates}(\mathrm{reflection},x)$, so $\xi=2e^{-2i\delta}\bar z$ and $t=(1+|z|^2)\cot\theta$. The first diagonal entry of the phase times the split element is

$$ d=\mathrm{torusScalar}(x)=e^{-i\delta} e^s=1+|z|^2+it. $$

Here $e^s=(1+|z|^2)/\sin\theta$ and $e^{-i\delta}=\sin\theta+i\cos\theta$. For $h=\mathrm{entry}(x)$, cancellation and addition of Fourier modes give $hd=2$ and $\overline{hz}\,d=\xi$. Also $|\xi|^2/4=|z|^2$ by the isometry of the reflection.

`chart_column` uses these identities to show that the first column of the inverse lower representative equals the first column of $K(\mathrm{chart}(x))\,m(e^{-i\delta})\,m(e^s)$, where $K$ is `compactBlock`. Both are $(1,-\xi/\sqrt 2,d-1)^{\mathsf T}$. Hence `lower_factor` obtains the inverse lower representative by multiplying that product on the right by some upper representative. This uses `factor_of_column` and surjectivity of the plane and center coordinates onto the upper subgroup.

Conjugating this equation by the pinned Weyl element exchanges the two radicals, fixes the compact block and phase and sends $s$ to $-s$. Thus `upper_factor` expresses the inverse upper representative with these factors and a final lower representative. Mapping into an ambient group and evaluating the phase in the inducing representation are separate steps.
