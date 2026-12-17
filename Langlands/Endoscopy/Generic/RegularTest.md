# A normalized regular test

AGIKMS, *Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, Appendix D.3, pp. 182–188 compares two weighted
character distributions for a nonidentity component element. The
weights on the original group are the character values $c_a$ at that
element. The stable weights $t_b$ on the endoscopic group are the
values at the identity. `RegularTestStatement` isolates this calculation
for one pair of distributions.

`RegularTest` lists the local analytic inputs on the two
`CharacterFamily` objects with their Haar measures. They include
normalized local expansions with contracting charts, matching on the
group and Lie algebra test spaces, Fourier transfer with the ratio of
Weil indices, transfer of the regular orbital integrals, and linear
independence of the original regular Fourier transforms. The fields
`whittaker` and `whittaker'` give the coefficient identifications on
p. 184. The former is needed only at the distinguished orbit $r_0$,
the latter at every regular orbit on the endoscopic side. They use
nonzero equivariant linear forms on the representations themselves.

The local field, forms and additive character are shared with `WeilData`.
The transfer weight at $r_0$ is the quotient of the Whittaker and
opposite-splitting factors with trivial orbit pairing, as on p. 186.
The rescalings, splitting comparisons and both Kottwitz formulas are
inputs. In applications the charts, Fourier transforms, measures and
matching relations must be realized with these normalizations.

Given these data, suppose that for each endoscopic regular orbit the
corresponding Whittaker datum satisfies `SmoothStrong`, with a pairing
$d_r$ such that $d_r(b,1)=t_b$. Assume equality of the two weighted
character distributions on every matching pair of tests. Then

$$
\sum_a {\bf 1}_{\operatorname{Hom}_U(\pi_a,\chi)\ne 0}\,c_a=1.
$$

Indeed the unique generic member for each $r$ has stable weight one.
The regular coefficient comparison on pp. 183–185 gives the product of
the Fourier transfer factor and the regular orbital transfer weight at
$r_0$. Lemmas D.3.1–2 reduce this product to one. The statement is
conditional on the listed analytic data. It is the single-element
calculation used in (†), before the finite component-group argument.
