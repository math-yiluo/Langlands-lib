# Proof of descent by the inertia orbit criterion

The map `TameFrame.geometricPoint` is injective by evaluation on
characters and injectivity of subfield inclusion. If two images are
in one Levi orbit, the same Weyl element relates their preimages,
proving injectivity on the quotient.

For a regular representative $X$, the fixed orbit test at $g$ in
inertia has trivial pinned component because $\pi$ kills inertia.
It gives a Levi Weyl element $w$ taking the point $gX$ to $X$.
Evaluation at $wx$ gives $X(wx)=g(X(x))$. Two solutions $a,b$ give
$X(ab^{-1}x)=X(x)$, whence $a=b$ by `toralRegular_free`. Both the
identity and product laws now follow by checking the same evaluation
formula. This constructs the unique homomorphism in
`RegularParameter.inertiaHom`.

`RegularParameter.inertia_dvd` expresses an arbitrary representative
as a Weyl translate of a regular one. For the latter, the kernel of
the homomorphism is contained in the stabilizer of each character
value. By the orbit and stabilizer formula the orbit size divides
the kernel index, the order of the image. This divides the order
of the Levi Weyl subgroup on characters, which in turn divides the
order of the image of the full Weyl group on characters and hence
the order of the full Weyl group.

Under the extra hypotheses of the descent clause, every character
value now lies in the tame field. `TameFrame.liftPoint` restricts
the codomain of the linear map to this subfield. Applying it to a
regular representative gives the required regular orbit since zero
root values remain zero on inclusion. The two injectivity assertions
give uniqueness for points and for orbits.
