# The sharp group for twisted general linear groups

`GLSharpStatement` gives the local construction of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.8.3, p. 1244. It works over a field \(k\) of characteristic zero, including each completion of a number field. `GLChart` supplies Galois-equivariant geometric matrix coordinates of positive rank for the group and identifies the twist with `Shimura.KottwitzDual.twist`, namely
\[
 \theta_n(g)=J\,{}^t g^{-1}J^{-1}
\]
for the signed antidiagonal \(J\). The example in MW uses inverse transpose. The extra inner automorphism fixes all scalar matrices.

The fixed centre is \(\{\pm 1\}\). `Sharp.Points` takes Galois-fixed points after this division. `Root z a` says that \(a\) is the class of a scalar square root of \(z\in k^\times\) in the algebraic closure. The statement supplies this sharp point uniquely and gives an ordinary rational scalar \(b\) with value \(z\). Every sharp point is a product of such a root and the image of a rational point. In the chart for twisted conjugation, the root takes \(p\) to \(b^{-1}p\).

For a character \(\mu\) of \(k^\times\) of order dividing two, `Corresponds` requires \(\xi(z^{1/2})=\mu(z)\) for all \(z\). The statement gives existence and uniqueness of a corresponding character trivial on the rational image. This is the algebraic character calculation. Local continuity and adelic automorphy are separate conditions.
