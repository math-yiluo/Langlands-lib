# From a power section to a product of character lattices

This construction supplies the lattice maps used to compare compact torus
orders for the covering groups of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §4.4, pp. 144–146. It is a consequence of the two power
identities on the underlying schemes.

Let \(f:A\to T\) be a morphism of commutative group schemes. Suppose that a
scheme map \(s:T\to A\) has composites with \(f\) equal to the \(n\)-th
power on the respective groups. For generalized points \(x,y\) of \(T\),
\(s(xy)\) and \(s(x)s(y)\) have the same image under \(f\), since the
\(n\)-th power is multiplicative on \(T\). Applying \(s\) to this equality
and using commutativity of \(A\) gives
\[
 s(xy)^n=s(x)^n s(y)^n.
\]
Thus `PowerSection.returnMap` is a group homomorphism and both composites
with \(f\) are multiplication by \(n^2\). This argument only requires a
scheme map for the original section.

For \(A=Z\times W\) over a field \(F\) and \(n>0\), `TorusIndex.ofPowerSection`
pulls back characters over an extension field \(K\) along both homomorphisms.
The product character equivalence restricts characters to the two factors,
with inverse given by summing the pullbacks along the projections. Naturality
of character transport and equivariance of this equivalence give
\(\operatorname{Aut}(K/F)\)-equivariance in each direction. Additivity of
base change and composition turns the two composite identities into
multiplication by the positive integer \(n^2\) on both sides. Taking \(K\)
to be a separable closure gives the maps for the inertia calculation.
