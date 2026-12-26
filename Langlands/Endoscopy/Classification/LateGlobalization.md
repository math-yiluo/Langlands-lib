# Global data for the late local step

`LateGlobalizationStatement` isolates a conditional component and character calculation from Arthur, *The Endoscopic Classification of Representations*, Proposition 7.2.1 (pp. 396–400), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Proposition 8.3.1 (pp. 236–238). Its intended application is `LocalSystem.GlobalCase`, where `LocalSystem.EarlierInput` asks for a fibre. That range requires positive degree, non-temperedness and `PacketTable.DistinctGood` (no paired remainder and an injective good block list). This module states four implications. It does not assert existence of the arithmetic data.

## Conventions

`GlobalPacket.Blocks c` consists of distinct pairs of a unitary cuspidal class over the coefficient number field $E$, fixed by duality after pullback by $c$, and an Arthur length. As in `Tempered.WeakAssembly.Simple.atU`, `Components (fixedData c) nonarchimedean W` is a supplied rank-indexed function on cuspidal classes for the Weil-type group `W`. `GlobalPacket.Blocks.localLabel s f i` pairs the degree $m_in_i$ of block $i$ with `blockClass n_i` applied to its component under `f`. `PacketTable.blockLabel B x j` gives the dimension and class of block $j$ of the table at $x$, forgetting boundedness.

`Late.familyComponents F k` is the subgroup used by `Late.components` for an arbitrary good family `F`. For kinds `.symplectic` and `.evenO` (odd and even orthogonal duals respectively) it is the image of the determinant kernel $A^+$ in the common quotient `Full`. For `.oddSO` and `.unitary` it is the whole quotient. `Late.components_eq` identifies `Late.components s k` with `Late.familyComponents s.family k`. In particular the packet pairing still lives on `Full` in the even orthogonal case, while the connected calculation uses its restriction.

## The distinguished place

`PacketTable.PlaceMatch B x s f` corresponds to Arthur 7.2.1(i) and Mok 8.3.1 at the place $u$. It consists of

* `presents`, requiring `B.Presents x`, the trace comparison with a representative of `x.ψ` and the table criterion for temperedness
* a bijection `parent` from the good occurrences of the key onto the global blocks
* `bad`, excluding a paired remainder
* `label`, identifying each dimension and class with that of the parent localized through `f`
* `arthur`, preserving the Arthur length of each parent.

`PlaceMatch.localization` is the resulting `GlobalPacket.Localization`. Its map `full` on the common component quotients replicates each global coordinate on the occurrence with that parent.

## Auxiliary places

`AuxiliaryPlace s k N` carries a local packet table, a key of kind `k` and degree `N` satisfying `Presents`, and a supplied component function `comp`. Each good occurrence has a global parent of the same Arthur length. There is no paired remainder. `splits` identifies, by traces, the localization through `comp` of each global block with the sum of the blocks of the key having that parent. The set `positive` of packet occurrences is supplied. Its intended interpretation is the subset $\tilde\Pi^{G}_{\dot\psi_v}$ of Arthur (7.1.8)–(7.1.9) defined using duality and the positive sign, or $\Pi^{\dot G_v}_{\dot\psi_v}$ of Mok (8.3.3). Identification with those subsets is independent input.

`AuxiliaryPlace.Conditions` requires the following local properties.

* `dimensions` requires the sum of the local dimensions above each parent to be its degree. This ensures compatibility of determinant kernels.
* `generates` and `trivial` require the restrictions `AuxiliaryPlace.character` of the positive pairings to generate the dual of `AuxiliaryPlace.components` and to include its trivial character. When the connected subgroup is proper, neither condition demands a particular lift on `Full`.

These last two hypotheses model the conclusions of Arthur, Lemma 7.1.2(a), for a tamely ramified quadratic parameter dual to a generic one (Weil constituents of dimension at most two), and Mok, Proposition 8.2.4(a), for a tamely ramified linear parameter dual to a generic one (tame extension and one-dimensional tame Weil constituents). The ramification and duality hypotheses themselves are outside `Conditions`.

Arthur 7.2.1(iii)(a) specifies discreteness for each $\dot\mu_{i,v}$ separately. Mok 8.3.1(ii)(b) specifies distinct characters within each such summand. Coincidences across parents are allowed here, including coincidences of rank-one constituents as can occur with Arthur (7.2.6). Archimedean general position and the endoscopic datum conditions in (iii)(b) are separate issues.

## Globalizations

`PacketTable.Globalization B x` bundles the following data.

* a number field with an involutive automorphism $c$, trivial exactly for the families other than unitary
* a finite place $u$ of this field
* global blocks of total degree the degree of the key
* a component function for $u$ and a `PlaceMatch`
* a finite type `V` embedded injectively among the finite places away from $u$, each with an `AuxiliaryPlace` satisfying `Conditions`
* `large`, a quantitative separation hypothesis on this collection.

Write $S$ for `Late.components`. For every nonconstant vector $a$ of global block coordinates over $\mathbf F_2$, at least $|S|-1$ places must satisfy `Detects a`. At such a place some linear test has equal coefficients on isomorphic occurrences, kills the all-ones vector, and is nonzero on the replication of $a$. For example, one can add two coordinates with different parent values if both occurrences are singletons in their isomorphism classes. Other occurrences may repeat. The detecting places can vary with $a$. A trivial $S$ permits empty $V$.

This is an additional sufficient bound inspired by the use of several places and a large $V$ on pp. 399–400 of Arthur. The cited propositions do not state this bound. Verifying it for arithmetic choices, in particular in rank-one cases, is separate. Its purpose is to force growth of the product of the restricted positive sets until the whole dual is obtained.

`Globalization.auxiliaryPairing π y` is $\prod_{v\in V}\langle \lambda_v(y),\pi_v\rangle$ for $y$ in `Late.components` and members $\pi_v$ of the local packets. Here $\lambda_v$ is the localization map `full` of the auxiliary place. `Globalization.Realizes R embed` says that a `Late.Slice` on the same blocks has, for positive members $\pi_V$, auxiliary coefficient $A_{\mathrm{embed}(\pi_V)}(y)$ equal to this product. Places outside $V$ are absorbed in `embed`. This is the form of the coefficients in Arthur (7.4.11)–(7.4.13) and Mok (8.4.5)–(8.4.8). `Globalization.fibre R` is the `PacketTable.Transfers.Fibre` with these blocks and the slice `R`. `Late.Slice.withChosen R chosen` replaces the selected labels of a slice.

## The statement

`LateGlobalizationStatement` is the conjunction of four assertions.

1. For a `PlaceMatch` of a key with injective block list, the localization `full` is bijective. It maps `Late.components s k` onto `Late.familyComponents` of the key's family. The global determinant orbit count `s.evenOrbitCount` equals the local determinant index. This models the component isomorphism of Arthur 7.2.1(i) and Mok 8.3.1(i).
2. For a globalization and characters $\varepsilon,\xi$ of `Late.components`, there are positive members $\pi_v$ at all auxiliary places with $\prod_v\langle\lambda_v(y),\pi_v\rangle=\varepsilon(y)^{-1}\xi(y)$ for all $y$. This gives the character prescription of Arthur 7.2.1(iii)(a) and Mok (8.3.3) under the stated local and quantitative hypotheses.
3. If a slice `R` realizes the auxiliary pairings through `embed`, then some choice of labels makes `R.withChosen chosen` satisfy `Late.Slice.Prescribed`. Each chosen label is `embed` of positive members.
4. For a local system whose table has distinct good blocks at the degree-four sum `Index.mixedPlane W` of the two planes, `LocalSystem.GlobalCase` holds there.

## Scope

Clauses 2 and 3 do not require injectivity at the distinguished key. The component functions have no place argument. Their arithmetic realization at the registered places, identification of completions and Weil groups, global group and ellipticity conditions, and Mok's extension and embedding choices require independent input. `Presents` and the block comparisons concern the supplied tables and functions. No assertion is made here about Arthur 7.2.1(ii), (iii)(b)–(c), Mok 8.3.1(ii), (iii)(b)–(c), the Levi versions of (i) and (iii)(a), or the stable evaluation of Arthur Lemma 7.3.2 and Mok (8.4.1).
