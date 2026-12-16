# Augmented tangent maps for two frame orbits

Let $A$ be a finite dimensional real algebra with involution $\tau$.
Write $U$ for left multiplication by the inverse of a unit $a$ and
$T b=-\tau(b)a$. The following linear calculations arise by adding
a normal coordinate to a tangent parametrization as in `HermitianFrameLift`.
Write $w$ for the sum of the skew and normal coordinates. In the geometric
application $S$ recovers the skew part of $w$. The calculation works for
any real linear endomorphism $S$ of $A$.

For the null orbit `frameNullJacobian` sends $(w,b,c)$ to

$$ (c+P(Sw),\ b+c+Q(Sw),\ w). $$

For the coefficient orbit `frameUnitJacobian` sends it to

$$ (U(Sw)-U(Tc),\ Tb+U(Sw)+Q(Tc),\ Tc+w-Sw). $$

Here $P,Q$ are real linear maps. The second formula uses $P=-U$.
These formulas apply the shift $(x,y,z)\mapsto(x+Pz,y+x+Qz,z)$ to the
respective triples $(c,b,Sw)$ and $(U(Sw),Tb,Tc)$, then add $w-Sw$ to
the last coordinate.

The null map has absolute determinant one. It factors into a coordinate
interchange and shears. The coefficient map factors through the block
diagonal map with blocks $U,T,T$. From the first output $Uw$ one recovers
$h=w-Sw$, so a shear can subtract $Uh+Qh$ from the second output and add
$h$ to the third. The final shift gives the displayed expression. Each
shear is a product of linear involutions, whose absolute determinants are
one. If right and left multiplication by $a$ have equal determinants, the
absolute determinant of the coefficient map is therefore
$|\det(L_a)|$, where $L_a$ denotes left multiplication. Indeed $-\tau$
is involutive and the factor from $U$ cancels one of the two multiplication
factors. `det_mulRight_eq_mulLeft` supplies the determinant hypothesis for
scalar extensions of finite dimensional simple algebras in characteristic zero.
