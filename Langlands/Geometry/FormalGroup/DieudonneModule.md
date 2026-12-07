# Integral Dieudonné modules over a perfect field

For a perfect field \(k\) of characteristic \(p\), `DieudonneModule p k` consists of a finite free \(W(k)\)-module \(M\), a \(\sigma\)-semilinear Frobenius \(F\), and a \(\sigma^{-1}\)-semilinear Verschiebung \(V\), where \(\sigma\) is Witt Frobenius and \(FV=VF=p\). This is the operator description of the modules of \(p\)-divisible groups in Waterhouse, *Abelian varieties over finite fields*, §1.2, pp. 524–525 (PDF pp. 5–6).

`DieudonneModule.Hom` consists of \(W(k)\)-linear maps commuting with both operators. The \(\mathbb Z_p\)-action is through the canonical map \(\mathbb Z_p=W(\mathbb F_p)\to W(k)\). Its image is fixed by \(\sigma\) and its inverse, so these scalars preserve the two commutation relations.

The dual is \(\operatorname{Hom}_{W(k)}(M,W(k))\) with \((Ff)(x)=\sigma(f(Vx))\) and \((Vf)(x)=\sigma^{-1}(f(Fx))\). These are the adjoint operator formulas for Dieudonné duality, as in Demazure–Gabriel, *Groupes algébriques*, tome I, chapter V, §4, n°5, pp. 621–623 (PDF pp. 651–653).
