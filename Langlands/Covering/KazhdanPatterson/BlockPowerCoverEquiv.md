# The two covers of the blockwise determinant-power subgroup

This module constructs the isomorphism \(\iota_\beta\) of Kaplan, Lapid and Zou, §4.2, between two covers of the subgroup of a standard Levi whose blocks have determinants in \(F^{\times e}\). The first part works for any group: two central cocycles that agree on pairs of elements of a subgroup \(K\) have isomorphic full inverse images of \(K\). The second part applies this to the block cocycles of a standard Levi of \(\mathrm{GL}_r(F)\). Its only hypothesis is `hexp`: the coefficient group \(A\) satisfies \(a^e=1\) for every \(a\in A\).

Extensions use the module `CocycleExtension`. An element of the extension of a cocycle is a pair of a coefficient (`left`) and a base element (`right`). `inl` is the coefficient inclusion and `projection` the map to the base group. The coefficient action is trivial.

## Cocycles that agree on a subgroup

Let \(\sigma,\sigma'\) be central cocycles on a group \(G\) with values in a commutative group \(A\), and let \(K\le G\) satisfy \(\sigma(x,y)=\sigma'(x,y)\) for all \(x,y\in K\) (`h`).

- `CentralTwoCocycle.preimageEquivOfEqOn σ σ' K h`: the isomorphism between the full inverse images of \(K\) in the two extensions that keeps the coefficient and the base element of every pair. In both extensions the product of two pairs over \(K\) has coefficient \(a\,b\,\sigma(x,y)\), respectively \(a\,b\,\sigma'(x,y)\). These agree by `h`, so the identity on pairs is multiplicative. Its inverse is again the identity on pairs.
- `preimageEquivOfEqOn_left`, `preimageEquivOfEqOn_right`, `preimageEquivOfEqOn_symm_left`, `preimageEquivOfEqOn_symm_right`: the isomorphism and its inverse keep both coordinates.
- `projection_preimageEquivOfEqOn`: the isomorphism lies over the identity of \(G\).
- `preimageEquivOfEqOn_inl`: the isomorphism sends \(\mathrm{inl}_\sigma(a)\) to \(\mathrm{inl}_{\sigma'}(a)\).
- `mem_comap_preimageEquivOfEqOn_iff`: for every subgroup \(N\le G\), an element lies in the full inverse image of \(N\) exactly when its image does.

## The blockwise determinant-power subgroup

Let \(F\) be a field, \(B\) a block shape of \(r\) with block sizes \(r_1,\dots,r_k\), \(\kappa_i\) a central cocycle on \(\mathrm{GL}_{r_i}(F)\) with values in \(A\), \(H\colon F^\times\times F^\times\to A\) bimultiplicative and \(c\in\mathbb Z\). Write \(\tau_i\) for \(\kappa_i\) multiplied by its determinant twist `determinantTwist H c`, the cocycle \((g,h)\mapsto \kappa_i(g,h)\,H(\det g,\det h)^c\). The two cocycles on the Levi \(\prod_i\mathrm{GL}_{r_i}(F)\) are:

- `blockInternalCocycle B τ` (module `BlockCocycle`), the product \(\prod_i\tau_i(x_i,y_i)\) of the block values;
- `blockLeviCocycle B κ H c` (module `BlockCocycle`), the product \(\prod_i\kappa_i(x_i,y_i)\) times `torusPairing H c` of the tuples of block determinants.

The subgroup \(K\) is the product over \(i\) of `determinantPowerSubgroup e r_i F` (Mathlib's `Subgroup.pi`), the block-diagonal matrices whose blocks have determinants in \(F^{\times e}\).

- `blockInternalCocycle_eq_blockLeviCocycle` (`hexp`): the two cocycles agree on pairs of elements of \(K\). By `blockPowerLeviCocycle_apply` and `blockPowerFactorCocycle_apply` (module `DeterminantPowerProduct`), both equal \(\prod_i\kappa_i(x_i,y_i)\) there. Every symbol \(H(\det x_i,\,\cdot\,)\) is trivial because \(\det x_i\) is an \(e\)-th power and \(A\) is killed by \(e\).
- `blockPowerCoverEquiv B e κ H c hexp`: the isomorphism `preimageEquivOfEqOn` for these two cocycles and \(K\), from the full inverse image of \(K\) in the extension of `blockInternalCocycle B τ` to its full inverse image in the extension of `blockLeviCocycle B κ H c`.
- `mem_comap_blockPowerCoverEquiv_iff`, `projection_blockPowerCoverEquiv`, `blockPowerCoverEquiv_inl`: it preserves membership in the full inverse image of every subgroup of the Levi, for instance its centre. It lies over the identity of the Levi and is the identity on coefficients.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, §4.2, printed pp. 1064–1065 (PDF pp. 24–25). There \(F\) is non-archimedean local, \(A=\mu_n\), \(e=n\), \(H\) is the \(n\)-th Hilbert symbol, and \(G_{r_i}\) is the Kazhdan–Patterson cover of \(\mathrm{GL}_{r_i}(F)\). KLZ compare the Kazhdan–Patterson cover \(G_\beta\) of the Levi with \((G_{r_1}\times\cdots\times G_{r_k})/\Xi\), where \(\Xi\) is the group of tuples in \(\mu_n^k\) with product \(1\). For the inverse images \(H_\beta\) and \(H_\beta^\beta\) of \(\underline H_\beta=\prod_i\{g\in\mathrm{GL}_{r_i}(F)\mid\det g\in F^{\times n}\}\), they obtain an isomorphism \(\iota_\beta\colon H_\beta\to H_\beta^\beta\) of covering groups of \(\underline H_\beta\). `blockPowerCoverEquiv` goes in the opposite direction, so it plays the role of \(\iota_\beta^{-1}\).

The module models the two covers by cocycles. KLZ Lemma 4.1 (2), (4.3a), printed p. 1062 (PDF p. 22), gives the restriction of the Kazhdan–Patterson cocycle to the Levi. It has the shape of `blockLeviCocycle B κ H c` when every \(\tau_i\) is the cocycle of \(G_{r_i}\). The cocycle of \((G_{r_1}\times\cdots\times G_{r_k})/\Xi\) for the section \((g_i)_i\mapsto\) the class of the tuple of lifts with trivial coefficients is the product of the block cocycles, `blockInternalCocycle B τ`. This module states neither identification as a Lean result.

KLZ obtain \(\iota_\beta\) from the fact that the images of the \(H_{r_i}\) in \(G_\beta\) commute pairwise, by their (4.3d). The module takes a derived route. It shows that the two cocycles agree on \(\underline H_\beta\), so the identity on pairs is already an isomorphism. [Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
