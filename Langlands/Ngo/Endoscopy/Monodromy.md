# Geometric frames and endoscopic monodromy

The passage between Definitions 1.8.1 and 1.8.2 in Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), pp. 17–18, uses geometric frames of discrete étale torsors. `Langlands.Ngo.EtaleRightTorsor.MonodromyStatement` specifies the comparison needed here. The formulation with a finite étale cover records the meaning of monodromy independently of any correspondence between sheaves and representations.

Fix a geometric point $x$ with algebraically closed field. A `Frame` of $P$ at $x$ is a section over that point. `HasMonodromy P x p ρ` requires a locally constant homomorphism $\rho$ from the étale fundamental group, a finite étale object $Y$ over the base, a point $y$ above $x$, and a section $s$ of $P$ over $Y$ such that

$$s(y)=p,\qquad s(\gamma y)=p\rho(\gamma).$$

Here `transport` evaluates the automorphism of the fibre functor on $Y$. A finite étale object with a point over $x$ covers the base when the latter is connected.

For a connected locally noetherian scheme the statement asks for realization of each locally constant homomorphism, uniqueness of the homomorphism for a fixed frame, and unique equivariant maps preserving frames when the homomorphisms agree after change of group. On a normal base, expressed by the local rings being integrally closed domains, it further asks that every torsor have geometric frames and that each frame have monodromy in the stated sense. This last clause allows infinite discrete groups while singling out the normal case for the converse.

The module proves three compatibilities directly from witnesses. A change of structure group applies the given map to the witnessing section. Translating the frame by $d$ on the right replaces $\rho$ by $d^{-1}\rho d$. Under pullback to a pointed scheme the section restricts along the first projection of the pulled-back finite étale cover. The equivariance of `pullbackFiberEquiv` then gives precomposition by the map of fundamental groups.
