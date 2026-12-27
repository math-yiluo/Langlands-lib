# Transport of the positive directions and their graded factors

AGIKMS v3, §1.7 and Theorem 1.8.1, uses the Weyl action on the inducing parameter and allows an identification with twisted data. The product along the maximal steps in §§2.1–2.3 requires moving these data from one chamber to another. This module gives the geometric reindexing in the reduced arrangement and sufficient conditions for `RootSpectrum.StableAt` from [ArchimedeanChamberScalar](ArchimedeanChamberScalar.md).

## The direction bijection

For real split spaces of two parabolic pairs $S,T$ and a linear equivalence $e$ from the first to the second, `mapDirection` sends a covector $\alpha$ to the normalized ray of $\alpha\circ e^{-1}$ at the regular element of $T$. Normalizing at $S$ first gives the same result for roots since that normalization multiplies by a positive number. If the image covector is also a root, applying the construction with $e^{-1}$ returns the original normalized direction.

Let $a:S\to P$ and $b:T\to Q$ be Weyl lifts. Suppose that $\alpha$ is a root positive at $a.\mathrm{split}(X_P)$ if and only if $\alpha\circ e^{-1}$ is a root positive at $b.\mathrm{split}(X_Q)$, with $X_P,X_Q$ the regular elements. `bijOn_mapDirection` gives a bijection on the two sets of positive directions. The inverse identity proves injectivity and pulling back a representative root proves surjectivity. This argument does not require the underlying system of restricted roots to be reduced.

For any lift $a:S\to P$, `pullRay_bijOn` takes the equivalence $a.\mathrm{split}$ from the split part of $P$ to that of $S$. Root preservation in both directions follows from `isRoot_split` for $a$ and its inverse. Evaluation after transport at $a.\mathrm{split}(X_P)$ gives the original evaluation at $X_P$. Thus the bijection from the positive system of $P$ to the chamber of $a$ on $S$ needs no additional hypothesis.

## The spectral hypotheses

`GradedTransport` for a map $f$ on the split dual of $S$ requires, on each base positive direction $\alpha$, a permutation between the lists of pairs consisting of a grade and its `RegularL` at $f(\alpha)$ and at $\alpha$. It retains multiplicities and discards the epsilon factors. `stable_of_graded` also assumes that $f$ bijects the base positives with the target chamber and $t(H_{f(\alpha)})=t(H_\alpha)$. Mapping the two lists to the reciprocal factors at $1+n t(H_\alpha)$ and taking products proves stability.

* For a compact self-lift $a$, `stable_of_self` uses $f$ from `pullRay_bijOn`, $a.\mathrm{parameter}(t)=t$, graded transport and $H_{f(\alpha)}=a.\mathrm{split}(H_\alpha)$.
* For a compact label $j$ and an equivalence $\theta$ from the split part of $S$ to that of $j$'s pair, `stable_of_twist` assumes the positive-root equivalence above at the two identity lifts. It takes $f$ to be transport by $\theta$ followed by transport by $j.\mathrm{lift}.\mathrm{split}$. It assumes graded transport, $j.\mathrm{lift}.\mathrm{parameter}(t)(\theta X)=t(X)$, and $D.\mathrm{axisAt}(j,f(\alpha))=\theta H_\alpha$.

These stability criteria hold at any parameter. Cancellation of the spectral ratios using nonvanishing in `StableAt.splitWeight_prod` additionally requires a purely imaginary parameter. The criteria do not construct the graded data of an inducing representation.
