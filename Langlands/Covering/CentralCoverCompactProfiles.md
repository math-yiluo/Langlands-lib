# Compact profiles and reproducing weights on a finite central covering

The profile of \(f\) at \(x\) is the function \(k\mapsto f(xk)\) on the full preimage of the infinite compact subgroup. A continuous function with finitely many compact types has a finite-dimensional profile space of continuous functions, invariant under left translations of the lifted subgroup. Conversely, containment of all profiles in a finite-dimensional coefficient space implies compact-type finiteness. If the image of the lifted subgroup lies in the Iwasawa compact used to define the twist, the twist preserves the profile condition. Its height power is a nonzero scalar on each set \(x\widetilde K_\infty\).

`CoverCompactProfileWeightsStatement` constructs two continuous weights of finite compact type when the lifted subgroup is compact. Both weighted averages reproduce every function with the prescribed profiles. Direct averaging sends any continuous function into the profile condition. The proof represents evaluation at the identity by Haar integration against a vector of the profile space. Left invariance of the space transports the evaluation formula to every point, and inversion gives the second weight.

These are the compact projections for the finite convolution model used in Bernstein–Lapid (8.2a). The linear construction is in `AdelicCompactProfileProjection`.
