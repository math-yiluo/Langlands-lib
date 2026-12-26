# The improved splitting term on the canonical fixed torus

`CanonicalFirstStatement` gives the improved splitting term of Kottwitz and Shelstad for a splitting frame in a simply connected group over a nonarchimedean local field of characteristic zero. The term exists uniquely exactly when the twisted conjugacy class of the dual torus coordinate is Galois-stable. The defining relation is unchanged under change of frame and twisted conjugation of that coordinate. If the class has a Galois-fixed representative, its pairing with an ordinary splitting invariant gives the same value.

## Definition and scope

Let $T$ be the torus of the frame, $S=\ker(\theta-1)$, $j:S\to T$ its inclusion, and $s$ a complex dual point of $T$. The relation `SplittingFrame.IsFirst` requires a fixed torus model on this inclusion, a Galois-fixed point of the dual of $S$ with character $s\circ j_*$, and a cohomology class in $H^1(F,S)$ represented by a lift of the diagonal splitting cocycle. The term records this torus, dual point and class. Its `value` is the Tate–Nakayama pairing. The relation is for the splitting term before the inversions in the different transfer factor conventions.

A change of frame keeps the twisted pinning, torus automorphism, inclusion and absolute $a$-data fixed. The dual representative changes by multiplication by $v\circ\theta_*/v$. The comparison allows any Galois-fixed character restricting as $s$ does. It concerns the ordinary splitting invariant in $T$ for the same $a$-data. The hypotheses here supply a frame and a dual torus point. Construction of the frame and verification of Galois stability for an endoscopic datum are separate issues.

## Origin

This is a consequence of the refined splitting construction and the dual identification in Kottwitz–Shelstad. `PinnedFixedStatement` supplies the torus structure on the kernel. `FixedDualStatement` describes the possible restricted coordinates. The unique refined class and the comparison of pairings come from `RefinedSplittingStatement` and `ImprovedFirstStatement`.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§2.2 and 3.3–3.4, pp. 4–5 and 7, Proposition 2.2.3, the dual identification and the improved first factor.
