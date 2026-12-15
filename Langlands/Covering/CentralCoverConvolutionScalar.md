# Central derivatives of test operators on a finite central cover

Let $E$ be a finite central cover of the adelic points of a connected reductive group. For a central enveloping operator $Z$, `derivativeTest` sends a test $k$ to its derivative kernel $D_Z k$ for right convolution. For a continuous unitary action $\rho$, `integratedCoverTest` is the bounded operator obtained by integrating $k(g)\rho(g)$ against the cover Haar measure.

`exists_integratedCoverTest_scalar` proves that on each closed irreducible summand $X$ there is a scalar $a$ depending on $Z$ and the summand such that

$$T_{D_Z k}x=a T_k x \qquad(k\text{ a test},\ x\in X).$$

The argument combines `CentralCoverConvolutionCenterCommutation` and `CentralCoverSmoothRightTranslation` with the closed relation in `ConvolutionSchur`. Write $R_k$ for right convolution by $k$. For smooth $f$, differentiating the kernel and commuting the center with convolution give $R_{D_Z k}f=R_k(Zf)$. Apply this to a translate of $R_l f$ for continuous $f$. Centrality allows the derivative to pass through the translation and onto the kernel $l$. For a matrix coefficient $f(g)=\langle y,\rho(g)x\rangle$, right convolution replaces $x$ by the integrated vector. Thus the translated identity gives $T_{D_Z k}\rho(b)T_l=T_k\rho(b)T_{D_Z l}$. The closed subspace $X$ contains the integrated vectors of its members, so the Schur lemma for convolutions applies.

The companion result `coverEnvelopingValue_of_derivativeTest` concerns an arbitrary smooth function on the cover. If $R_{D_Z k}f=a R_k f$ for all tests, the convolutions of $Zf$ and $af$ agree. At each point, a common test can approximate both continuous functions to arbitrary accuracy by `CentralCoverLocalizedConvolution`. The triangle inequality yields $Zf=af$ pointwise.
