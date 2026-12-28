# Stable expansion in coordinates at the inner Levi datum

Let $M$ be a Levi of $X$ over a nonarchimedean local field of
characteristic zero, let $D,U$ be the germ centres on $M,X$, and take the
inner data `S : StableInputs t L` and a local system $Z$. Write $E$ for
`S.integral Z`. Work on the filter $N$ of distributions near $D.c$ in
`stableEquisingularSupport L S.levi`.

`StableGermCoordinatesStatement` assumes the invariant expansion with
top term $g$ and intermediate arguments $k_l$, target locality
`TargetGermLocality` for the nonidentity entries with proper sums $R_j$
and projected top terms $h_j$, and `ReindexedStableGerms` for the
regrouping including the identity column. The upper comparison inputs
belong to the indicated system domain and have the prescribed inner
rows. The three local induction hypotheses are comparison for that
system domain, stability of the upper rows and stability of the lower
germs in the indicated domains.

The stable integral has an expansion with top term
$s=\mathrm{stableWeighted}(g,h)$, obtained by subtracting the weighted
transfers of $h_j$ from $g$. For intermediate Levi $l$ write $E_l$ for
its upper stable integral and $u_l$ for the lower germ `(m l).g`.
Put $d=D.\mathrm{ordinary}$. The coordinate conclusion
`StableGermCoordinateLaw` uses arbitrary finite bases

* $a$ of the **full** geometric space `U.distributions`,
* $b$ of the stable geometric space over $D.c$, and
* $c_l$ of the stable geometric space at the intermediate centre for
  the Levi of the upper row $E_l$.

Writing $[x]^a_i$ for a basis coordinate, for every test class $f$ we
have eventually in $N$
$$
 E(\delta)(f)
 = \sum_i[s\delta]^a_i a_i(f)
   + \sum_j[d\delta]^b_j E(b_j)(f)
   + \sum_l\sum_k[u_l\delta]^{c_l}_k E_l(c_{lk})(f).
$$
`rowGermCoord` extends coordinates by zero outside the relevant space.
All arguments in this formula belong to their respective spaces
eventually.

The top germ takes stable values eventually in $N$ if and only if, for
every $f$ in the stable kernel on $X$, eventually in $N$
$$ E(\delta)(f)=E(d\delta)(f). $$
The neighbourhood on the right may depend on $f$.

## Origin

This is the inner case of the coordinate expansion in Arthur, *A stable
trace formula III*, §3, (3.5)–(3.6), p. 35, with the proper sums regrouped
by Levi as in Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.2.4–5, pp. 265–267. The criterion follows by
testing this expansion on the stable kernel and using finite dimensionality
at the ambient centre. The result leaves the geometric hypotheses and
the proof of stability of the ambient germ separate. It does not cover
an arbitrary auxiliary endoscopic Levi datum.
