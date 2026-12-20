# Projecting a kernel diagonal through a central extension

Let $p:G\to H$ be a homomorphism with $p(\Gamma)=\Delta$.
`kpPeriodProjection` sends the class of $x$ in $\Gamma\backslash G$ to
that of $p(x)$ in $\Delta\backslash H$. Surjectivity of $p$ implies
surjectivity on the quotients. Continuity passes to the quotient map.
If $H$ is locally compact, $\Delta$ is closed and $p$ is proper, the
map on quotients is proper as well. Indeed, lift a compact set in
$\Delta\backslash H$ to a compact set in $H$ by
`leftQuotient_exists_isCompact_image`. Its preimage upstairs projects
onto the desired preimage on the quotients, since every left multiplier
in $\Delta$ lifts to one in $\Gamma$.

For a surjection with central kernel, `kpProjectedDiagonal` evaluates
the untwisted instance of `twistedKernelDiagonal` at a chosen lift.
`kpProjectedDiagonal.apply` proves independence of the lift for every
complex function. Representatives of two lifts differ by left
multiplication by a member of $\Gamma$ and right multiplication by a
central element. The former leaves the kernel unchanged by the two
translation identities for `twistedKernel`, and the latter leaves each
conjugate unchanged. For a compactly supported continuous test and a
discrete $\Gamma$ in a locally compact Hausdorff group $G$, continuity
follows from `continuous_uncurry_twistedKernel` on the diagonal when
$p$ is an open quotient map. This construction isolates the change of
variables needed for cutoff periods on a covering group.
