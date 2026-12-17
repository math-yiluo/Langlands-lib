# Passing smooth Hecke scalars to a Hilbert representation

`IsKPGeneratedBy π ρ` means that a closed linear subspace of the space of $\pi$ which contains all images of intertwining maps from $\rho$ must be the whole space. This is a dense span condition. Neither the source nor the target has to be irreducible. The purpose is to obtain the scalar action needed by `KPDiffuseWordExpansion.of_corner_series` from smooth models that may occur with multiplicity.

`of_split` gives a sufficient condition. Suppose a group acts irreducibly by bounded operators $\sigma(a)$, with irreducibility taken for closed subspaces. Each $\sigma(a)$ must be a product $T\pi(g)$ with $T$ a linear map commuting with the local action. Given a nonzero intertwiner $J$ and a closed subspace $Q$ containing the images of all intertwiners, the subspace

$$P=\bigcap_a \sigma(a)^{-1}Q$$

is closed and invariant. It contains the image of $J$, since $\sigma(a)J=TJ\rho(g)$ and $TJ$ is again an intertwiner. Hence $P$ and therefore $Q$ are the whole space.

For the Hecke results, assume the local unitary representation $\pi$ has continuous orbits on a complex Hilbert space, the group is second countable with Borel Haar measure, and $\rho$ is smooth. Let $f$ in the Hecke corner of a compact open subgroup $U$ act by $z$ on the $U$-fixed vectors of $\rho$.

* `operator` proves $\pi(f)=z\pi(e_U)$, with $e_U$ the corner unit. The kernel of the difference is closed. On each image, `IsotypicTrace.map_integratedAction` translates the two integrals to the algebraic Hecke actions. Inserting $f=f e_U$ puts the input to $f$ in the fixed space. Thus the kernel contains all images and generation gives the equality.
* `scalar` restricts the identity to smooth fixed vectors using `kpUnitaryCorner_fixed` and the unital corner action. This gives `HasKPCornerScalar π f z`.
