# Weyl weights of unitary conjugacy classes

`Langlands.Representation.RealReductive.UnitaryCartan.WeylWeights` proves the finite counting identity for the stable-class sum in Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for real groups*, manuscript p. 2.20.

Let \(C\) be `unitaryComplexStabilizer` at the base torus point and let \(B\) be `signatureWeylSubgroup`. For a Weyl permutation \(w\), the classification in `WeylClasses` identifies the permutations producing the same real class as \(w\) with the double coset \(CwB\). The action \((a,b)\cdot w=awb^{-1}\) of \(C\times B\) has this double coset as its orbit. Projection to \(b\) identifies the stabilizer with the signature-preserving permutations fixing the permuted torus point. Its inverse sends \(b\) to \((wbw^{-1},b)\). Orbit–stabilizer gives `card_unitaryWeylClass_mul_realStabilizer`.

The order of the complex stabilizer stays constant under Weyl permutations because these conjugate the stabilizers. The real stabilizer order is constant within each real class because the double-coset cardinal is constant there and is positive. Thus the sum of `weylRatio` over one double coset equals \(|B|\). `sum_unitaryWeyl_weighted` groups a finite Weyl sum by any complete list of distinct real classes that have Weyl representatives. At regular angles, each complex stabilizer is trivial and the ratio is one.

The noncompact collision count is constant on real-conjugate torus points. A signature-preserving permutation carries a colliding pair across the signature blocks to another such pair. The inverse permutation gives the inverse bijection, and equality of the circle coordinates preserves the collision test.
