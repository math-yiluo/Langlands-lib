# Proof of the pinned product law for even orthogonal groups

`Langlands.Endoscopy.ClassicalTits.Even.application` proves
`Langlands.Endoscopy.ClassicalTits.Even.ApplicationStatement` of
[TitsEvenApplication](TitsEvenApplication.md) by applying `application_of`
to four results. Fix a p-adic field $F$, a dimension $2m+2$ and a root $r$
of the discriminant parameter $d$ in a characteristic zero extension of $F$.

- In the split coordinates given by $r$, [geometry](TitsEvenGeometryProof.md)
  proves `Even.GeometryStatement` for $\mathrm{SO}_{2m+2}$. The frame
  realizes each standard level with its standard parabolic. For each
  allowed relative signed permutation between two levels, the prescribed
  matrix gives a rational representative carrying the connected source
  Levi to the connected target Levi.
- [fullGeometry](TitsEvenFullGeometryProof.md) proves
  `Even.FullGeometryStatement` for $\mathrm O_{2m+2}$, allowing either
  parity and every parabolic with the specified Levi.
- [based](TitsEvenBasedProof.md) proves `Even.BasedStatement`, supplying the
  descriptions of both the connected Levi transporter and the Borel pair
  transporter in `Frame.WeylRange` for each ordered pair of flags in each group.
- [fullParabolicStatement](TitsEvenFullParabolicProof.md) gives the
  parabolic decomposition with subgroups `fullP s`, `fullM s` and
  `fullN s` in $\mathrm O_{2m+2}$.

## The three clauses

**Special group.** Fix standard flags $s,t,q$. The general theorem
`Frame.path` of [TitsPathProof](TitsPathProof.md) proves `Frame.Path` for a
triple of levels in one frame from the realization of the source, the
`Standard` property of the middle and final levels, and `Transport` and
`WeylRange` for the ordered pairs $(s,t)$, $(t,q)$ and $(s,q)$.
`Even.GeometryStatement` at $s$ gives the realization of `level s r` and
transport to `level t r` and `level q r`. At $t$ it gives transport to
`level q r`. Realization includes `Standard`, so the statement at $t$ and
at $q$ also gives the two `Standard` hypotheses. The first part of
`Even.BasedStatement` gives the three `WeylRange` hypotheses.

**Parabolic data in the full group.** The map
$s\mapsto$ `fullParabolic h F s` built from a proof $h$ of
`Even.FullParabolicStatement` has parabolic, Levi and unipotent subgroups
`fullP s`, `fullM s` and `fullN s` by definition.

**Full group.** Let $D,E,H$ be any parabolics of $\mathrm O_{2m+2}$ with
Levis `fullM s`, `fullM t` and `fullM q`. `Even.FullGeometryStatement` for
$D$, $E$ and $H$ gives the realization of `fullLevel s r` with $D$, the
`Standard` property of `fullLevel t r` and `fullLevel q r`, and transport
along the pairs $(D,E)$, $(E,H)$ and $(D,H)$. The second part of
`Even.BasedStatement` gives `WeylRange` for the same three pairs, and
`Frame.path` gives the product law for $D,E,H$. Nothing beyond their Levis
is used, so the conclusion holds for every choice of $D,E,H$.

## The mathematics behind `Frame.path`

Let $a,b$ be allowed relative signed permutations for the two consecutive
steps. Their composite $ba$ is allowed and relative for the third pair.
For each of $a,b,ba$, `Transport` and `WeylRange` give representatives
with the same prescribed matrix. Faithfulness of the matrix coordinates
identifies the two representatives. This gives pinned elements $g,f,j$
for the three pairs. The product law of [TitsProductProof](TitsProductProof.md)
and `Coroot.defect_eq_sum_counterpart` then give

$$
fg=j\,x(-1),\qquad
x=\sum_{\alpha>0,\ a\alpha<0,\ ba\alpha>0}\alpha^\vee ,
$$

with $x(-1)$ central in the whole source Levi and of square one. This is
AGIKMS Lemma 1.7.1 with the factor of A.6, p. 153, and the source version of
Langlands–Shelstad, *On the definition of transfer factors*, Lemma 2.1.A.
When both steps satisfy `Levi.FullRelative`, so does their composite.
The three representatives therefore give intertwining lifts. Rewriting
the product as $j=fg\,x(-1)^{-1}$ gives the `LiftProduct` with
$p.z=x(-1)^{-1}$, hence $p.z^{-1}=x(-1)$ and $p.z^2=1$.
