# Sign of the geometric Frobenius class

Fix an ordinary chart $A$ and a class $c$ of the Levi parameter. The positive Galois class `galoisClass` uses the chosen Levi transporter and the specified identification of its centralizer with $T$. Under the ambient inclusion, the image of this transporter determines the same class. Indeed `cocycle_eq` identifies every cocycle with the prescribed image, and `classInvariant_repr` evaluates its class on the chosen representative.

Suppose over a second field that $g^{-1}$ takes the ambient base vector to the given representative and $a\in T(L)$ has ambient image $g/\tau(g)$. Assume a projection $\varphi$ and comparisons satisfying `AgreesOnTransporters` and `IsTwistCharacterComparison`. Then `defect_index` identifies the cocharacter coinvariant of the twist represented by $\varphi(a)$ with **the negative of** `A.index c`.

To see the sign, the forward transporter is $q=g^{-1}$, hence $q^{-1}\tau(q)=g/\tau(g)$. The coefficient-point equivalence preserves this equation. The Lie transporter comparison identifies the resulting twist class with the comparison image of the positive Galois class. Geometric Frobenius gives the inverse of the cup class in `IsTwistCharacterComparison`. Uniqueness in torus duality identifies its cup map with the one in $A$, which yields the displayed sign in additive notation.
