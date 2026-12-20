# Connected families in the localized comparison

`SelectedTraceStatement` computes the two distributions of a localized simultaneous comparison in connected packet coordinates. The normalization follows AGIKMS Remark D.2.2. The hypotheses give a sufficient test for passing to the selected families of `ClassicalRemovalStatement`. This calculation is independent of how the local scalar is obtained.

Fix a `TablePlace` $P$, a simultaneous place $D$ and an index $k$. Write $H_0$ for the identity subgroup of $P$, with the comap of the ambient Haar measure. Let $q$ be the index prescribed by the kind of the source and $q'$ the product of the indices prescribed by the kinds of the two ordered factors. Thus each factor contributes two for the even orthogonal kind and one otherwise.

## Local descriptions

* Assume `BlocksAt` for a source map $\varphi$ on Schwartz–Bruhat tests of $H_0$. This realizes the localized operator using the paired residual occurrences and the zero extension of the averaged test. Require the prescribed averaging automorphism to be implemented by ambient conjugation and to preserve the measure. Resolve the restricted occurrences by `BlockResolution` with tags in an admissible family $Y_d$ on $H_0$ and diagonal operators $T_d$. Exchanged blocks contribute zero. Require that each tag occur the same positive number $n$ of times.
* On a connected target group with Haar measure $\nu$, fix an irreducible admissible family $\sigma$ with weights $w_a$. Use a map $\psi$ from its test space to the localized target tests. `StableBlocks` requires a finite-rank model of the stable value on this map. Its test action on each occurrence $j$ is the integrated action of $\sigma_{t(j)}$. The operator on that diagonal block is $c_j/q'$ times the identity. Assume that for a positive integer $m$ the sum of the $c_j$ over each fiber of $t$ is $m w_a$. This allows several occurrences with the same connected tag.

These are hypotheses on the two realizations. In particular the uniform source multiplicity and the grouping of the target coefficients must be verified for a given selection. The statement does not assert that every choice of orbit representatives works.

## Formulas

Write $O$ for `operatorSum` of the $T_d$ on $Y_d$ and $S$ for `CharacterFamily.weighted` of $\sigma$ with weights $w$. For example $Y_d$ may be the normalized inductions of the selected fixed Levi classes and $T_d$ the paired self-maps. The local terms satisfy

$$
  (D_k)_{\mathrm{op}}(\varphi f)= A O(f),\qquad
  (D_k)_{\mathrm{stable}}(\psi h)= B S(h),\qquad
  A=n/q,\quad B=m/q'.
$$

Both constants are nonzero. For any matching relation carried into the localized matching relation by these maps, a scalar $e$ comparing the localized terms gives `Proportional` for the scaled connected distributions with the same $e$, and for the unscaled distributions with $B^{-1}eA$. If the multiplicities absorb the indices then this last scalar is also $e$.

## Source

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6 and Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
