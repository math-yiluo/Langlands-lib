# Real elliptic transfer with fixed regular stable orbital integrals

Fix Haar measures on $\mathrm{SL}_2(\mathbb R)$ and the norm-one torus for $d<0$. Let $T$ denote `realTransfer a μ dt t`, with nonzero real additive-character parameter $a$ and pinning parameter $t$. For any smooth compactly supported group test $f_0$, `exists_realTransfer_fixed_regular_iff` proves that a smooth torus test $g$ can be realized as $Tf$ with the same regular stable integrals as $f_0$ exactly when $g(z^{-1})=g(z)$ everywhere. This is a consequence of the image calculation in `RealImage` and the orbit difference in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, §2.2 and (2.5.1), pp. 52–53 and 58–59.

`SameRealRegularIntegrals μ f f₀` compares the two geometric stable sums on each regular elliptic class, allowing every nonsquare defining parameter, non-norm representative, algebraic closure and pair of compatible quotients. It also compares individual orbital integrals on every class of trace $r+r^{-1}$ with $r\ne r^{-1}$ for all compatible quotients by its centralizer with the specified Haar and right invariance hypotheses. These are the regular split classes. The predicate imposes no condition at singular elements.

The map $R$ in `realReflection` pulls back along conjugation by $\operatorname{diag}(-1,1)$. It is an involution. The conjugation is a homeomorphism and acts on each pair of ambient smooth coordinates by negating the second entry. It therefore preserves compact support and smoothness.

By `ellipticSum_dilate` the sum of the two group integrals is unchanged under $R$. Compatibility identifies its quotient by the torus mass with the geometric stable sum. By `orbitalIntegral_dilate_split` every regular split integral is also unchanged. Integrability on each side permits addition under the integral sign. Thus if $f+Rk=f_0+k$, cancellation proves `sameRealRegularIntegrals_of_reflection`.

In contrast, the regular transfer changes sign because $-1$ is a non-norm. Continuity and density of regular points give $T(Rk)=-Tk$ on the whole torus in `realTransfer_reflection`. Every transfer is invariant under inversion. Given such a $g$, choose $w$ with $Tw=g$ by `mem_range_realTransfer` and set
$$
k=(w-f_0)/2,\qquad f=f_0+k-Rk.
$$
Then $Tf=Tf_0+2Tk=g$, and the cancellation argument fixes all the stated integrals.
