# Estimating the conjugation integral of the constant term

`regularOrbitalIntegralTemperedReduction` proves the conditional statement
`RegularOrbitalIntegralTemperedReductionStatement`. The proof uses the
order-zero case of constant term continuity and the compact conjugation
average as in Wallach, *Real Reductive Groups I* (1988), §7.2.1, printed
p. 231, and §7.4.4, printed p. 245.

The assumed orbital integral formula gives $P,t,Y$ before any choice of
orbital measures. Choose Iwasawa coordinates and Haar measure for the zero
group of the Levi, and Haar measure on the nilradical. The elliptic weight
estimate gives $r\ge 0$ such that

$$
B=\int_{{}^0L}\Xi_L(m^{-1}tm)(1+\sigma_L(m^{-1}tm))^{-r}\,dm
$$

is finite. The empty derivative words give precisely the order-zero weighted
seminorm $\nu_r$. For a Levi Schwartz function $\varphi$, the pointwise
bound `HarishChandraSchwartz.norm_le_of_nu` therefore bounds the conjugation
integral of its norm by $B\nu_r(\varphi)$.

Apply clause (c) of constant term continuity with derivative order zero and
empty words to obtain the ambient family and scalar $C$. Its extra weight
in $Y$ is at least one by nonnegativity of the length and of $r$. This fixes
the entire family before the orbital measures enter the argument.

For the given nonnegative test function $f$, smoothness in exponential
charts implies continuity of its complex inclusion and thus of $f$. Apply
the orbital integral formula with its scalar $c$. Clause (b) at order zero
makes the slice of the averaged constant term a Levi Schwartz function. The
two estimates apply to this slice and give the desired constant $cBC$, which
is finite and hence can be represented as a nonnegative real number.
