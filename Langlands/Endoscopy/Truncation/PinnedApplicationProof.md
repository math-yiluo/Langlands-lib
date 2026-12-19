# Pinned and ordinary truncation on the automorphic quotient for GL: proof

`pinnedApplication` proves `PinnedApplicationStatement`. It applies `pinnedApplication_of`, which derives the statement from four general results, to their proofs in the Library:

| Hypothesis of `pinnedApplication_of` | Proof used | Module |
| --- | --- | --- |
| `PinnedTransportStatement` (universe `0`) | `pinnedTransport` | `Langlands.Endoscopy.Truncation.PinnedEquivarianceProof` |
| `EquivarianceStatement` (universe `0`) | `equivariance` | `Langlands.Endoscopy.Truncation.EquivarianceProof` |
| `SplitCentreStatement` | `splitCentre` | `Langlands.Endoscopy.Truncation.SplitCentreProof` |
| `KernelComparisonStatement` | `kernelComparison` | `Langlands.Endoscopy.Truncation.KernelComparisonProof` |

## Proof of `pinnedApplication_of`

Fix a number field $F$ in `Type` and $n\in\mathbb N$. Let $G$ be `groupScheme (Fin n) (CommRingCat.of F)` with the diagonal torus $i$. The statement fixes the proofs that $G$ is connected reductive, that $i$ is a maximal split torus, that `standardCompactPoints F n` is an Iwasawa compact for the minimal standard parabolic of the upper cocharacter, and that restriction to the torus is bijective there. The proof uses these same terms. It makes two instances available: smoothness of $G$, which gives local finite type, and affineness of the total space, from `isAffine_of_isAffineHom` over the affine base. Both are propositions, so they agree with the instances fixed in the statement. `upperCocharacter_generic F n` supplies the generic cocharacter hypothesis required by the general results.

1. **Reflection data.** `relativeRootReflectionExistence` for $G$ and the diagonal torus gives a `RelativeRootReflectionData`, so the first conjunct holds.
2. **The pinned involution.** `pinnedBlocks (CommRingCat.of F) n` gives $e:G\cong G$ with `IsPinned e` and `ReversesBlocks e`. This $e$ is the witness of the existential.
3. **The twisted conclusions.** Fix any reflection datum $D$ and put $b=$ `adelicPointsIso F e`, $w=$ `reverseParameter F n`.
   * `Compatible … e (reverseCharacter F n) w` is the first component of `PinnedTransportStatement` at $(F,n,e)$.
   * `Equivariant … b w` is its second component.
   * `CentreAction … b` is `SplitCentreStatement` at $e$, with the generic upper cocharacter.
   * `KernelComparison … b w` is `KernelComparisonStatement` at $e$, `reverseCharacter F n` and $w$, applied to the compatibility above.
4. **The identity conclusions.**
   * `Equivariant … (ContinuousMulEquiv.refl _) (LinearEquiv.refl ℝ _)` is the second component of `EquivarianceStatement`.
   * For `CentreAction` and `KernelComparison` the proof applies `SplitCentreStatement` and `KernelComparisonStatement` to `Iso.refl G`, with the identity maps of the character lattice and of the real cocharacter space. The required compatibility is `compatible_refl`. It holds because the image of a set under the identity is the set, the inverse image of a subgroup functor under the identity is the functor, and the identity acts trivially on heights. Finally `adelicPointsIso_refl` rewrites `adelicPointsIso F (Iso.refl G)` as `ContinuousMulEquiv.refl _`. That lemma is proved by extensionality and `adelicPointsIso_apply`.

The module `EquivarianceProof` contains `compatible_refl` and `adelicPointsIso_refl`. The proof has no analytic content beyond the four general results. All of the mathematics, with its sources, is described on the page of `PinnedApplicationStatement` and on the pages of these results.
