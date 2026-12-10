# Jacquet table pieces of the cyclic Steinberg induction

Each source row of length \(d+1\) carries a centered Steinberg representation with unramified phase \(\zeta^i\). A cell of length \(k\) with prefix length \(b\) in that row has centered Steinberg coefficient of rank \(k\), with determinant exponent \(((d+1)-k)/2-b\) and the original row phase. The target block inductions use these cells after inverse permutation conjugation.

This specializes the geometric-lemma calculation in Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires. Un lemme fondamental*, Canadian Journal of Mathematics 43 (1991), III.5, pp. 861–862. In Lean, `cyclicJacquetSteinbergTwist` supplies the normalized source Jacquet equivalence for each row. `tableGeometricPieceEquiv` transports the resulting factors and induces them in their target blocks.
