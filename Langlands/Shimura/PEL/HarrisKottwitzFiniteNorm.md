# Quadratic norms over finite rings

`CrystalPeriod.quadraticNorm d x y` is the product of $x+ty$ and $x+(1-t)y$ when $t(1-t)=d$. This polynomial arises in changing a lattice frame by an element and its adjoint. The trace-one choice avoids division by two.

`quadraticNorm_finite` solves $s(x^2+xy+dy^2)=1$ over every finite commutative ring in which $s$ and $4d-1$ are units. In residue characteristic two every element of a finite field is a square. In odd characteristic the substitution $(x,y)=(a-b,2b)$ gives $a^2+(4d-1)b^2$, which represents every field element by `FiniteField.exists_root_sum_quadratic`. The Chinese remainder theorem lifts the two coordinates simultaneously over the maximal ideals. The error $z=1-s(x^2+xy+dy^2)$ then lies in the nilradical by `IsArtinianRing.nilradical_eq_iInf`. Multiplication by $1+tz$ changes the error to $z^2(1-d+dz)$. Induction on a nilpotence bound gives an exact solution.
