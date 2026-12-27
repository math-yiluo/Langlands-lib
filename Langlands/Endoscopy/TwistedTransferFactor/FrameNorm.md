# Independence of the root norms from the splitting frame

`FrameNormStatement` asserts that for a fixed twisted maximal torus inclusion in a connected reductive group, two splitting frames give the same restricted roots, root sums, coroot sums and evaluated root values. The pullback relation between a family on the restricted characters and a family on the absolute characters is also the same for both frames.

Work over a separable closure. The automorphisms of the ambient group and of the torus, and the inclusion of the latter, are fixed. The [frames](SplittingPath.md) may use different pinnings, with different absolute root index types, and different auxiliary data. The norm sums in [FoldedNorm](FoldedNorm.md) and [CorootFibre](CorootFibre.md) are functions on the common character group of the fixed subgroup. The assertion about [root values](RootFamily.md) is for every geometric point and dual point, without a rationality condition on these points.

`X.PullsBack b A` means $b(\alpha)=A(\alpha_{\rm res})$ for the roots $\alpha$ transported using $X$. It imposes no condition away from roots. This comparison is a consequence of transporting both pinned root data to the root datum of the same maximal torus, as in [ConjugatingIsoRoots](../TransferFactor/ConjugatingIsoRoots.md). It makes the orbit norms and the restriction of auxiliary data used by Kottwitz–Shelstad independent of their presentation. It makes no comparison of the splitting invariants for different pinnings.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 pp. 15–16 on the restricted root system and its norms and §4.3 pp. 35–37 on evaluation of the norms.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§3.1–3.2 pp. 5–6, Theorem 3.1.1(4) and comparison of twisted and restricted auxiliary data.
