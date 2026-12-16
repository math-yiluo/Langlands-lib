# The centre in the tame quotient

`TameCentreImageStatement` relates the maps of tori in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§3.9.4–7, pp. 51–53, to the
lattice calculation in `CyclicCentreImage`. It works on points in the
coordinates of `TameTorusQuotient`.

Let $K$ be algebraically closed. Take a finite extension $L/K((t))$ with
tame Laurent coordinates, an automorphism $\sigma$ rotating its parameter
by a primitive $[L:K((t))]$th root of unity $\zeta$, and a Weyl action
$w:I\to W$ generated in its image by $s$ with $s^{[L:K((t))]}=1$.
Write $X,Y,Q$ for the characters, cocharacters and root lattice of the
based datum. A point $p$ of the tame torus is a homomorphism
$X\to L^\times$ with $p(sx)=\sigma(p(x))$. Write $A=Y_I$ and
$B=X_I$.

`IsTameQuotient` specializes the quotient specification to this datum.
The homomorphism $f$ onto $A$ has kernel the integral units whose residue
kills torsion in $B$, and $f(p)=[y]$ exactly when the valuation and
leading character agree with `tameRepresents` for the functional paired
with $y$. The statement gives existence and uniqueness for this quotient
and for the analogous auxiliary quotient $g$.

The map `tameCentre` sends a central point $\chi:X/Q\to K^\times$ to
$x\mapsto\chi(x+Q)$ viewed in $L^\times$. The map `tameAuxiliary` sends
$p$ to its composite with $r:Q\times X\to X$, $(q,x)\mapsto q+x$. For
the induced map $F$ from $A$ to the auxiliary coinvariants the conclusions
are

* $\ker F$ is exactly the image of $f\circ\mathrm{tameCentre}$.
* A central point maps to zero by this composite exactly when
  $\chi(x+Q)=1$ for all $x$ whose class in $B$ is torsion.
* $g(p\circ r)=F(f(p))$ for every tame point $p$.

The comparison concerns the torus quotient. Relating this quotient to
components of the local Picard functor also requires the geometric
comparison with the connected Néron model.
