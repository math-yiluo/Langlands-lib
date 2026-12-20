# The conductor on an affine open

`Patch` gathers the geometric hypotheses used in the comparison of the
normalization kernel with units modulo the conductor. The morphism
$\xi:Z\to Y$ is affine and injective on functions, is an isomorphism near
every point outside the affine open $V$, and carries a `Reduces` square on
$V$. Write $f$ for pullback on $V$, $i:A\to B$ for the lower to upper
conductor map and $\beta$ for the residue of an upstairs function.

The comparison uses two observations about principal opens of $V$.

* If $\beta(f(c))=0$, then $f(c)d$ descends for every upstairs function
  $d$, by the detection property. Thus the map localized at $c$ is onto.
  It is injective by hypothesis, so the restricted morphism of affine
  schemes is an isomorphism.
* If $\beta(f(c))=1$, functions agreeing over $D(c)$ have equal residues,
  since they agree after multiplication by a power of $f(c)$. If $d$
  descends over $D(c)$, clear a power of $c$ from the downstairs function.
  Its resulting numerator pulls back to a function with residue $\beta(d)$,
  so that residue belongs to the image of $i$.

These are localization arguments for the conductor square on the parameter
scheme. They require no reducedness assumption on its rings.
