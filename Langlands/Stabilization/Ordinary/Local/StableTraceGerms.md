# Stable orbital germs at a trace fiber of a rational Levi

Take the local test space $H$ at a finite place of a number field.
On each component $M_i$ fix a rational Levi embedding $j_i:M_i\to G_i$.
Use convergent coherent orbital measures and choose representatives
of the rational orbits in every strongly regular stable class as in
`LocalTestData.Representatives`. Write $A$ and $B$ for the ordinary
and stable orbital test spaces. The projection $T:A.Q\to B.Q$ sends
the ordinary class of a function to its stable class. Its matching
rows are `stableRows`, with the ratios of discriminant weights.

For each $i$ take a family of matrix representations indexed by the
same set $J$, each trivial on the prescribed central subgroup. Let $p$
record the traces and let $L$ be the filter obtained by pulling back
neighborhoods of any $c\in F_v^J$ along $p$. Write $R$ for the indices
$(i,x)$ with $j_i(x)$ strongly regular in $G_i$. Let $D_A(L)$ denote
`geometricAt A L`, the annihilator of ordinary test classes vanishing
along $L$, and use the analogous notation for $B$.

`StableTraceGermsStatement` asserts existence of the projection with
two properties for every $c$.

* For an ordinary test class $f$, the evaluations of $Tf$ on $R$ vanish
  over some neighborhood of $c$ if and only if there is a single test
  function $g$ with zero stable class such that $f$ and the ordinary
  class of $g$ agree on every distribution in $D_A(L)$.
* The stable distributions in $D_A(L)$ come from the corresponding
  local stable dual. More precisely,
  $$D_A(L)\cap (\ker T)^\perp = T^*(D_B(L)).$$

This is a local support calculation for the stable comparison of Arthur,
*A stable trace formula III*, §3, (3.5)–(3.7). The proof combines detection
by strongly regular points with localization of central-character functions
and duality. The trace parameters are constant on semisimple parts and may
group several classes together. Neither $J$ nor the local dual has to be
finite. The statement concerns ordinary and stable orbital quotients.
Weighted expansions and transfer from other endoscopic groups require
additional arguments.
