# Recognizing a local Gram class from matching frames

For a commutative rational algebra $R$ put $V=R\otimes_{\mathbb Q} A$. `VirtualForms.FrameEquation` expresses matching in coordinates on $V$. A unit $u$ satisfies $\delta u=ug$ and, with a scalar unit $s$, satisfies

$$f(s B(xu,yu b))=f(H(x,y))$$

for all $x,y$, where $g,b$ are extended from rational units and $f:R\to F$ is a homomorphism of commutative rational algebras. The form equation is imposed only after evaluation by $f$.

`FrameEquation.gramRelatedAt` assumes the division and regularity hypotheses for the rational similitude with underlying unit $g$, that $b$ commutes with $g$, and that $B$ is perfect with prescribed right adjoints on the Frobenius field. For two solutions $(u,s,b)$ and $(v,t,c)$ it proves `GramRelatedAt` for $b,c$ over $F$.

Indeed $z=v^{-1}u$ centralizes $g$. The centralizer description in `HarrisKottwitzVirtualFormCentralizer` lifts $z$ to the scalar extension of the generated field. Tensor induction then identifies its adjoint with the extended involution $\sigma(z)$. Compare the frame equations on $xv^{-1},v^{-1}$ and move $z$ across $B$. Commutativity in the regular centralizer gives

$$f(B(x,c))=f(B(x,t^{-1}s\, b z\sigma(z))).$$

By perfectness, each basis coordinate functional is $B(x,-)$ for some $x$. Thus these equations identify the two vectors after changing coefficients to $F$, as required for the Gram relation. This argument works even when evaluation has a kernel.

`fixed_of_gram` treats a nonzero coefficient algebra. If $c$ centralizes $g$ and is fixed by the involution, the Gram relation forces $b$ to be fixed. Use symmetry of the relation, commutativity in the centralizer, self-adjointness of the Gram factor, and injectivity of scalar extension from the rational field.
