# Proof of the coefficient and component calculation

`descentScalar` computes the term of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.5.8, pp. 827–830 with the auxiliary distribution of VII.3.2, p. 789.

`read_coefficient` splits the index into a proper datum and a principal term. In the proper case `Coefficient.mwArthurCoefficient` gives positivity of the Kottwitz–Shelstad coefficient and its equality to the determinant times the MW coefficient. These imply that the determinant, child Tamagawa number and outer order are nonzero. Write $d$ for the determinant, $\tau,\tau_H$ for the ambient and child Tamagawa numbers, and $n,s$ for the component orders of `centralQuotient` and `overlap`. Expanding `ksAmbient` and cancelling the outer order gives

$$
  i\,|\mathrm{Out}|=d^{-1}\tau\tau_H^{-1}n^{-1}s.
$$

For a principal term $i=|\mathrm{Out}|=d=n=s=1$, and `Regular` ensures that the two equal Tamagawa numbers cancel.

Let $k$ count the rational central translations preserving the stable class, $l$ the fixed components upstairs and $m$ the chamber stabilizer downstairs. `lifts` uses the fixed component product of `DescentXiLiftStatement` and the chamber count. Since the finite group of fixed components contains the identity, its order $m=kl$ is positive. The two inverse orders multiply to $m^{-1}$. The positive upstairs power gives $l^2m^{-1}$. For nonzero common value $b$, comparing $mb$ with $k^{-1}lb$ cancels $lb$ and forces $k^2=1$, hence $k=1$ by divisibility.

An admissible triple supplies both normalization of the pair and the ellipticity and level conditions for `DescentXiStatement`. The covering identity and the identification of the child Tamagawa number with `D.model.ambient.tau` give `DescentXi.base` evaluated on the transfer as $b=\tau_H v^{-1}r_2$, with $v$ the common covolume and $r_2$ the second nonstandard evaluation. Applying the distribution identities to this test gives the square factor and the equality criterion. `weighted` unfolds the transfer on the two kinds of indices. `multiply` casts the rational coefficient formula into the complex numbers and cancels the child Tamagawa number. The result is

$$
  i\,|\mathrm{Out}|\cdot |W^{\bar H}|\,m\cdot mb
    =m^2\,C\,|W^{\bar H}|\,r_2,\qquad C=d^{-1}\tau v^{-1}n^{-1}s.
$$

One power of $m$ comes from the source pair weight in VII.5.1(5), p. 813, and one from the auxiliary distribution. Finally, when $m=1$ or $b=0$, the equality criterion gives the reciprocal evaluation. Together with the rational formula cast into the reals and the given Weyl identification, this supplies `DescentIndividual.Factors`.
