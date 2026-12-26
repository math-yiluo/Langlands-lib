# Unitary trace distributions on height slices

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3, printed
pp. 56–57, expands a local unitary character in virtual characters, drops
the properly induced terms on a cuspidal function, and retains tempered
elliptic terms by unitarity of the central character. The unnumbered sums
at the bottom of p. 56 and top of p. 57 motivate the following sufficient
criterion for this step.

`virtualFamily O Ind temp` is a set of distributions on compact tests.
Here `temp` is a supplied family of forms on compact orbital classes,
intended for the tempered elliptic terms. Its generators in the first
alternative are the pullbacks of members of `temp` with unitary central
character, twisted by multiplication of tests by $\exp(l(H(g)))$ for
an additive real form $l$ on the height group. In the second alternative
the generator has a central character and factors through a map $C$ on
orbital classes whose every orbital evaluation belongs to the indicated
induced germs. This condition expresses the needed property of a constant
term. The definition imposes no independence or uniqueness of expansion.

`descent_of_virtualFamily` applies `span_inf_centralSpace` to the expansion
on compact tests. Each generator has a central character by
`virtualFamily_central`. For a fixed unitary character, the remaining
real twists can be removed by `realHeightTwist_eq_of_unitary` provided
every group height has a positive multiple in the image of the centre.
The other terms descend to forms annihilating `inducedKernel`, by
`comp_mem_annihilator`. Closure of the image of the resulting submodule
under linear combinations gives a single form on compact orbital classes
whose pullback is the original distribution. No action of the centre on
orbital classes is required.

`rapid_unitary` uses `distribution_unitary` for an irreducible admissible
unitarizable representation $\pi$ with the specified Haar measure. For an
almost compact representative $\varphi$ the resulting coefficient at $X$
is the trace distribution of $\pi$ applied to `D.slice X φ`. If the
orbital class is cuspidal on the indicated germs and Schwartz for `temp`,
`rapid_mod_induced` bounds the absolute value of this coefficient times
$(1+\lVert X\rVert)^k$ uniformly in $X$ for every natural $k$. This uses
the locally constant height on the class parameter space compatible with
`O.ht`. The expansion in the span of `virtualFamily`, the central height
condition and the two properties of the orbital class are hypotheses.
The result does not construct the virtual character basis or identify
these data for a specific reductive group.
