# The character factors in the quasi-split part

This local comparison is motivated by the use of the exponential map and character expansion in AGIKMS Appendix D.3–D.4. It concerns the product `deltaQuasiSplitPart` in `TransferFactor.InnerForm`, obtained from the Langlands–Shelstad relative factor in §3.7.

Work over a nonarchimedean local field \(F\) of characteristic zero with an ultrametric normed separable closure \(K\) of characteristic zero and continuous structure map. Fix the endoscopic datum, group map to the Galois group, pairing family, sections, cover and pinning appearing in the product, and fix auxiliary choices \(c\) with torus \(T\). `ChartRows.withPointData` changes only the rational point \(p\) of \(T_H\) and the \(a\)-data.

`ChartRows.ToralAuxiliary` requires continuous \(\chi\)-data on the root set, coherence of both \(\chi\)-embeddings, existence of a value of \(\Delta_{III_2}\) at the original image, and a comparison cocycle whose pairing pulls back to a continuous character on \(T(F)\). Continuity here is an explicit condition on the chosen pairing.

Under these conditions take \(Z\) sufficiently near zero in the Lie algebra of \(T\). Let \(t\) be an exponential of \(Z\), let the image of \(p\) equal \(t\), and let the \(a\)-data satisfy \(a_\alpha=d\alpha(Z)\) on the roots. Then \(\Delta_{II}=1\) and \(1\) is a value of \(\Delta_{III_2}\). For every absolute value used in \(\Delta_{IV}\), the quasi-split part of the relative factor at these choices equals
\[
   \Delta_I(a,s_T)\,\Delta_{IV}(p).
\]
The neighborhood is for the fixed auxiliary choices. This calculation leaves the relative inner-twist term \(\Delta_{III_1}\) separate.
