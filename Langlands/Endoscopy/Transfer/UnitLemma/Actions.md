# The unit premise and the two spherical actions

`UnitActionsStatement` separates the premise in Theorem 1 of Lemaire–
Mœglin–Waldspurger §2.8 from the full matching relation of Theorem 2.
It uses the auxiliary version of the functions from Mœglin–Waldspurger
I.6.4. It applies separately at every source and auxiliary level in
characteristic zero, including a level inherited by a twisted Levi.

For the source twist $\alpha$, the unique right action applied to $h$
takes the value
$$
 \omega(\alpha^{-1}y)^{-1} h(\alpha^{-1}y)
$$
at $y$. At the unit it is `U.test 1`. The two convolutions of the
auxiliary unit with the upstairs Hecke unit both give `A.unit`.
The value at $i(c)z$ with $z\in L$ is $\chi(c)^{-1}$. If the rational
central kernel has trivial image, the auxiliary unit is the indicator
of $L$. Thus `UnitMatches` is exactly `PairMatches` at $(1,1)$.

Assume convergence on both sides and choose source representatives.
The normalized equation for the unit pair, together with compatible
measures, is equivalent to `UnitMatches`. For any two unital complex
algebra maps $i,j$ to a common commutative algebra, `Compatible` is
equivalent to the conjunction of

* `UnitMatches` and
* `PairMatches` for every pair with $i(h)=j(k)$ and `U.test h 1 = 0`.

The second condition still includes $h=0$ with arbitrary $k$ in the
kernel of $j$. The decomposition follows by subtracting the same
scalar multiple of the unit from both tests and using linearity of
the normalized rows. No Satake surjectivity or spherical transfer
theorem is assumed.
