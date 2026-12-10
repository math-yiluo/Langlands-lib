# Euler-normalized archimedean tails at radius one

`KPArchimedeanUnitBallTailStatement` gives the archimedean masses in the simple-root limit of Kazhdan and Patterson, *Metaplectic forms*, § I.6. For \(u>0\), the tail multiplier is \(\Gamma(nu+1)/\Gamma(nu)\), using \(\Gamma_{\mathbb R}\) at a real place and \(\Gamma_{\mathbb C}\) at a complex place. The two real tails lie outside \([-1,1]\). The complex tail lies outside the closed unit disc and uses twice plane Lebesgue measure.

The proof applies `kpArchimedeanPowerTailConcentration` to each tail at radius one. The inverse measures with multiplier \(u\) concentrate at zero with mass \(1\) on each real ray and \(2\pi\) on the complex tail. The quotient of the Euler multiplier by \(u\) has real part tending to \(n/2\) or \(n/(2\pi)\), respectively, by `kpArchimedeanEulerRatio`. The real parts are eventually positive, so forming positive measure scalars preserves these limits. The resulting masses are \(n/2\) and \(n\). Multiplying the quotient by \(u\) shows that the multiplier tends to zero, which gives zero limiting mass on a compact piece by applying the scalar limit to its fixed restricted Haar measure.

`tendsto_kpRealEulerFullTail` handles a single class containing both real rays. Their union is disjoint, and restriction, weighting, and pushforward give the sum of the two finite measures. Its limiting mass is \(n\).
