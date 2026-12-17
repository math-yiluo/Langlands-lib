# The cameral quotient on geometric loops

Let $K$ be algebraically closed and put $R=K[[t]]$ and $F=K((t))$. Fix a based datum in good characteristic, a cameral arc with finite cameral algebra and nonzero discriminant on the generic fibre, and a geometric lift with free Weyl orbit. Write $\pi$ for its monodromy and $Y$ for the cocharacter lattice.

`Langlands.Ngo.Local.CameralLoopQuotientStatement` chooses a branch of the normalized cover over the lift, with residue invariant under the image of $\pi$. It supplies `CameralCentreFormula` on this branch and a homomorphism $f$ from generic equivariant characters to the coinvariants $Y_{\pi}$. The predicate `HasCameralClass` specifies its value by the tame formula for every compatible choice of coordinates, primitive root and generator.

Let $G$ be an affine group scheme over $R$ with comparison $j$ to the fixed Weil functor of the original cover, an isomorphism over $F$. The comparison on geometric loops is bijective and $v=f\circ\operatorname{weilLoop}(j)$ is surjective. Suppose $H$ is a smooth affine model presented by the fixed Weil functor of the normalized cover. Then $v(u)=1$ exactly when the normalized comparison sends $u$ to the loop of an $R$-section of $H$ whose reduction belongs to the identity component.

This is the kernel calculation used to pass from generic characters to the geometric component quotient in Ngô §3.9.3. The same branch is used for the centre formula and the quotient so that one can compute the image of the boundary in that quotient.
