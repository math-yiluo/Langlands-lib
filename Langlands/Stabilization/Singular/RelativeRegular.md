# Relative regularity on a common torus

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §3.1, pp. 377–378, chooses a maximal torus containing the semisimple element of $H$ and identifies it with a torus of $G$ using an admissible embedding. Use the same geometric torus $T$ on both sides, with maps $i:T\to G$ and $j:T\to H$. Let $x\in T(k)$ represent the point being matched. In the notation of `GroupScheme.roots`, write $R_G$ and $R_H$ for the sets of nonzero characters occurring in the respective adjoint actions.

`IsRelativelyRegular i j x` means that $\alpha(x)\ne 1$ for all $\alpha\in R_G\setminus R_H$. The character value uses the pullback of the section to the affine test for $k$ and the identification of the multiplicative group's points with $k^\times$.

For the endoscopic definition, take $k$ algebraically closed and use the chosen geometric match. The Lean predicate also makes sense for arbitrary affine groups and a pair of homomorphisms from a common commutative group scheme. In this generality it tests just the indicated weights. It does not itself assert admissibility, maximality, or independence of these choices.
