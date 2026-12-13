# The intrinsic Weil comparison on the abelian tower

Let $B$ be an abelian scheme over a field with a dual witness. For any supplied `VirtualDieudonne` data, `VirtualDatum.weilTowerIso` gives the isomorphism

$$
B^\vee[p^\infty] \simeq B[p^\infty]^D
$$

with the Cartier dual constructed using those data. `isWeilDual_weilTowerIso` verifies `IsWeilDual` on every test scheme. This is the intrinsic pairing input to the crystalline comparison of virtual objects in Kottwitz, *Points on some Shimura varieties over finite fields* (1992), §§15 and 18, pp. 423–429 and 439–440.

Multiplication by $p^m$ is an isogeny. By `relativeDualKernelCharacterBijective`, its dual kernel therefore represents the characters of the primal kernel. Identify that dual kernel with the $p^m$-torsion of the dual abelian scheme and use `schemeDualCharacters` to obtain a natural multiplicative equivalence on points. The resulting group scheme isomorphism `weilLevelIso` has exactly the intrinsic character `dualTorsionCharacter`. This argument also applies when $p$ vanishes in the base field.

For $m\le n$, factor multiplication by $p^n$ as multiplication by $p^{n-m}$ followed by multiplication by $p^m$. The composition law `dualKernelCharacter_evaluation_comp` identifies evaluation at level $n$ on the inclusion of a dual point with evaluation at level $m$ on the transfer of a primal point. Restricting to every test scheme and using the precomposition formula for Cartier dual maps proves that the finite isomorphisms respect inclusions of the two towers. Their natural isomorphism of inclusion diagrams induces the stated isomorphism of $p$-divisible groups.
