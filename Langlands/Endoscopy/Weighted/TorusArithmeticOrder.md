# Arithmetic formula for a compact torus order

Let \(T\) be a torus over a nonarchimedean local field \(F\), \(X=X^*(T_{F^{\mathrm{sep}}})\), \(I\) the inertia group, \(q\) the residue cardinality and \(\phi\) any lift of arithmetic Frobenius. `TorusIndex.compactOrder_eq` proves

\[
 [T(F)_{\mathrm{cpt}}:T(F)^+]
  = \left| X\big/\left(\sum_{i\in I}(i-1)X+(\phi-q)X\right)\right|.
\]

Here the compact subgroup is the common norm kernel and the positive subgroup consists of the topologically unipotent points. This formula is derived for the torus normalization in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146.

The proof uses the finite splitting field of the torus to obtain a positive period \(m\) for the action of \(\phi\) on \(X\). Finite generation of \(X\) follows from splitting over a separable closure. Thus `arithmetic_finite` follows from the quotient calculation in `TorusResidueQuotient`.

`character_iff` compares characters annihilating the relations with Galois-equivariant residue characters of bounded prime-to-residue-characteristic exponent. Equivariance immediately implies the relations. Conversely the relations give the common bound \(q^m-1\). For a given Galois element \(g\) and character lattice element \(x\), the set of elements sending \(x\) to \(gx\) is open. Choose \(\phi^r i\) in this set, with \(i\in I\), agreeing with \(g\) on all roots of unity of that bound. The agreement descends to the residue field. Inertia invariance and the Frobenius relation now imply equivariance at \(g,x\).

Finally `index_eq_card` counts the residue characters. Finite abelian duality gives the cardinality of `ArithmeticQuotient`. A tame frame is chosen inside the proof for the residue comparison. There is no hypothesis that \(T\) splits over a tame extension.
