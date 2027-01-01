# Subobject and quotient estimates from affine étale tests

`WeightAmplification.oneSided_of_tests` proves `OneSided` from two geometric propositions. For the Weil realization $K$ of a middle perverse object on a separated scheme of finite type over the finite field and for its Weil dual, `OnTests` tests the Weil sheaf
$$
 H^i(Ra_! j^* K)
$$
on the base point. Here $j:U\to X$ runs over étale maps from affine schemes of finite type over the field and $a$ is the structure map of $U$. The threshold uses a fixed complex embedding.

* `TestVanishing` asks for vanishing in degree $-1$. This is the compact support Artin estimate, dual to Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), Theorem 4.1.1, pp. 102–103.
* `TestDetection` asks that, for a mixed complex of one of the two indicated forms, an upper weight bound $w$ on the degree-zero test sheaves imply the same upper bound on the complex. This is the sufficiency direction dual to Theorem 5.2.1, pp. 129–134, with real thresholds and mixed weight bounds on the point. There is no integrality hypothesis on weights. The two propositions are hypotheses of this reduction.

For necessity, pullback and compact direct image preserve the upper bound, so degree zero has the required weights. In a distinguished triangle $A\to B\to C\to A[1]$, vanishing of the degree $-1$ tests on $C$ makes the degree-zero test of $A$ a subobject of that of $B$ by exactness. The upper bound on the latter passes to the former by the ordinary Weil sheaf subobject theorem.

For a monomorphism in the heart, apply this argument to the realization of its cokernel triangle. `ArithmeticMixed.of_mono` supplies mixedness for the detection step. For an epimorphism, apply it to the Weil dual of the realized kernel triangle, reversing the order and using threshold $-w$. Transfer mixedness through duality by `mixedDual` before and after applying `ArithmeticMixed.of_epi`. This argument uses the duality of Weil complexes directly.
