# Archimedean Euler ratios at a simple-root divisor

`KPArchimedeanEulerRatioStatement` gives the scalar Gamma-factor calculation in the simple-root normalization of Kazhdan and Patterson, *Metaplectic forms*, § I.6. For \(n>0\), the real factor \(\Gamma_{\mathbb R}(nu+1)/\Gamma_{\mathbb R}(nu)\) divided by \(u\) tends to \(n/2\) as \(u\) tends to zero from above. Over the complex numbers the corresponding quotient is \(n/(2\pi)\) for every \(u>0\). The Gamma factors use the conventions of `Complex.Gammaℝ` and `Complex.Gammaℂ`.

The proof uses the step-two recurrence for \(\Gamma_{\mathbb R}\) and rewrites the real expression as \(n/(2\pi)\) times the quotient of the reciprocal factors at \(nu+2\) and \(nu+1\). These reciprocal factors are continuous, and the denominator at zero is \(1\). The real doubling identity at \(1\) gives \(\Gamma_{\mathbb R}(2)=1/\pi\). For the complex factor, the step-one recurrence cancels \(\Gamma_{\mathbb C}(nu)\), which is nonzero for positive \(nu\).
