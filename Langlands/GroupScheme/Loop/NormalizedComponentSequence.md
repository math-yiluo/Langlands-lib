# Component groups from normalization of the cover

Let $K$ be algebraically closed, $R=K[[t]]$ and $F=K((t))$. A finite group $W$ of order invertible in $K$ acts on a finite free $R$-algebra $C$ and a finite free character lattice $X$. Suppose the generic cover is étale of rank $|W|$ and has a point with free orbit over a finite extension of $F$. Let $G$ be a smooth commutative affine group scheme over $R$ with a comparison $j$ to the fixed Weil functor of $(C,X)$ that is an isomorphism over $F$.

`Langlands.GroupScheme.Loop.NormalizedComponentSequenceStatement` assumes a surjective homomorphism $v$ on the geometric loops of $G$. For every smooth affine presentation of the fixed Weil functor of the normalization, the kernel must consist exactly of loops mapping to sections with neutral reduction.

The conclusion `HasNormalizedComponents` gives connectedness of the generic fibre, surjectivity of $v$ and a presentation of the normalized functor by a smooth commutative affine $H$. The corresponding integral model is a finite type Néron model with greatest bounded points. Its generic identification is inverse to the normalized comparison. Its Grassmannian admits a presentation with finite type stages and discrete geometric points. `HasPicardComponentSequence` holds for this very comparison and $v$, including the isomorphism from the quotient by the integral points of the relative identity component of $H$.

This specializes the geometric component argument of Ngô §3.9.3 to normalized covers. It isolates the hypotheses on the generic orbit and the integral kernel needed from a cameral calculation.
