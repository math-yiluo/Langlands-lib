# Constant terms of rank-two cutoff periods

For a family $P(R,l)$ and a discrete trace $T(l)$, `SpectralAsymptotic V T P` asks for one `SpectralCorrection` $t$ such that, for every word $l$, there is a complex slope $a_l$ with

$$P(R,l)-R a_l\longrightarrow T(l)+t(l) \qquad (R\to+\infty).$$

The definition extends the affine limits in `KPLinearCutoffLimit` by keeping the fixed Hecke pairs from `KPJointSpectralCorrection`. It is stable under subtraction and constant scaling. Scaling acts on the line densities and on all fixed coefficients.

`SpectralAsymptotic.of_expansion` takes an exact decomposition of the cutoff period into a part tending to $T$, a `LineAsymptotic` term, and a summable fixed family of bounded Hecke pairs. It adds the three limits after subtracting the slope of the line term and collects the fixed terms by their outside parameters.

`SpectralAsymptotic.compare` takes two such asymptotics and assumes the difference of the periods has a spectral asymptotic with zero discrete part. Subtracting the two formulas for this difference gives a convergent linear function of $R$. Multiplication by $1/R$ forces its coefficient to vanish. The difference of the discrete traces is therefore a spectral correction.
