# The nonnegative Levi reduction formula

Let \(H\) be the Cartan subgroup of a \(\theta\)-stable Cartan subalgebra and \(P=MAN\) a parabolic pair whose split part is the split part of that Cartan subalgebra. Let \(T\) be the corresponding Cartan subgroup of \({}^0L\), the zero group of the Levi factor. Equip the left coset spaces \(H\backslash{}^0G\) and \(T\backslash{}^0L\) with compatible quotient measures, \(N\) with a Haar measure, and \(K\) with probability Haar measure.

`InvariantIntegralLeviReductionNormStatement` says that there is a positive constant \(c\), fixed by the measure data before \(f,h,t,Y\) are chosen, such that for every continuous \(f:{}^0G\to\mathbb C\) and every \(h=t\exp(Y)\) for which the positive root characters of \(H\) differ from \(1\),
\[
  \int_{H\backslash{}^0G} |f(y^{-1}hy)|\,d\nu(y)
  =\frac{c}{|\det(\operatorname{Ad}(h)-1)|_{\mathfrak n}|}
     \int_{T\backslash{}^0L}\int_N\int_K
       |f(k n m^{-1}t m\exp(Y) k^{-1})|\,dk\,dn\,d\nu_L(m).
\]
Here \(t\in T\), \(Y\in\mathfrak a\cap{}^0\mathfrak g\), and each side is an extended nonnegative real. In Lean the integrands use the extended norm of `centralizingOrbitFunction`, with the zero function convention when the Cartan subgroup fails to centralize the element. The denominator is `nilradicalLangJacobian` at the Levi element representing \(h^{-1}\).

The statement combines the nilradical substitution and the quotient coordinate calculation of Wallach, *Real Reductive Groups I* (1988), Lemma 7.4.9 and 7.4.10 (1), printed pp. 249–250. Knapp, *Representation Theory of Semisimple Groups* (1986), Lemma 10.16, printed p. 351, gives the change of variables for nonnegative functions.
