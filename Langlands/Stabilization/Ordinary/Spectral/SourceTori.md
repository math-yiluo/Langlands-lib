# Spectral support for a family of complex tori

The component restriction in Arthur, *A stable trace formula III*, §5, pp. 71–73 (conditions (sa) and (sb)) uses the local image description on pp. 67–68 and the component spaces on p. 62. Here the support can be any set of indices, and only a specified subset $P$ of the indices needs to be separated. In the application $P$ indexes the parabolic components.

`sourceSupported` imposes vanishing against all full source rows on the complement, without fixing the height. Intersecting two support conditions gives the condition for the intersection. The full index set imposes no condition. A window at one free height is contained in the corresponding space of supported tests.

`SourceTori` assigns a complex torus and a finite group action to each index. The hypotheses require each row to belong to a virtual character span with the specified central action and require compatibility of torus twists with exponential twists of distributions. For indices in $P$ one needs `SourceCosetImage` and finiteness at compact open levels. The double-coset criterion gives the component image theorem. With the additional rank, affine action and commutation hypotheses, `family` gives a `SourceLaurentFamily` for a single such component.

For `partition`, level finiteness bounds the active components of a test. The transform of its compact representative is invariant Laurent by `SourceCosetImage.forward`. Exponential twisting stays on the same component, so the span of rows outside any set of components is stable. The component image theorem and `SourcePaleyWiener.localize` therefore give individual lifts at the prescribed free height.

For `cover`, first split by free height using that twist stability. At each height, apply `SourcePartition.split` and retain the part supported on $s\setminus P$ inside the target $K$, as assumed. Each remaining window lies in the indicated family of parabolic spaces and is contained in the original supported space. This gives `ComponentCover` without a height restriction. The identification of the remainder with tests satisfying a particular geometric vanishing condition is a separate input.
