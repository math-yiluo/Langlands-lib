# Signed compact tests with a self-dual lattice normalization

`SignedMeasuredFamilyStatement` is a refinement of `SignedFamilyStatement` for the signed transpose twist of the general linear group of size $n+1$. It uses a finite extension $E/F$ of nonarchimedean local fields of characteristic zero, an involution of $E$ over $F$, an additive character of $F$, and the given matrix realizations of the fixed group $H$ and its Lie algebra $T$. The realization sends $z$ to the opposite unit shift and intertwines the action with conjugation. The hypotheses include two-sided Haar measures and the indicated topology and continuity conditions.

The assertion chooses a chart, twisted push, trace pairing $\beta$ and **self-dual** ambient Haar measure for that pairing and character. It gives a common nilpotent fiber, a germ family with a distinguished label represented by $z$, and compact types approximating the standard Whittaker character. The square homogeneity and independence, compact isolation with factor $\sqrt{\tau}/\sqrt{\delta}$, and existence of the stated twisted germ expansions for irreducible admissible lifts persist for every positive rescaling of the regular terms fixing the distinguished one. The expansion coefficients may depend on the lift and rescaling.

The assertion also chooses the bracket $d=[z,-]$ and a compact open additive subgroup $L$ of $T$ with

$$
\{y\mid \psi(\beta(v,dy))=1\text{ for every }v\in L\}=L+\ker d.
$$

For any orbit term representing the distinguished distribution at $z$, any injective linear coordinates $C$ onto the centralizer, and any coordinate Haar measure $db$, every `FrameMass` coefficient in the chosen chart equals

$$
\frac{\operatorname{vol}_{\psi,\beta}(L)}{db(C^{-1}L)}.
$$

This last assertion is conditional on the frame mass relation. It does not require the coordinates to arise from powers or assume a discriminant identity.

The refinement comes from the annihilator and volume identities in `SignedFiltrationStatement`. They permit the same patch to be used in `NormalizedPatchStatement` for isolation and in `PatchFrameMassStatement` for the stabilizer mass. The nilpotent cone and shell construction is the one underlying `SignedFamilyStatement`.
