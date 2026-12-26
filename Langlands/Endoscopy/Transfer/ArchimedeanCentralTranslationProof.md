# Proof of simultaneous central translation

The theorem `Transfer.Archimedean.centralTranslation` proves
`Transfer.Archimedean.CentralTranslationStatement` from the module
`Langlands.Endoscopy.Transfer.ArchimedeanCentralTranslation`. It gives
three results for an archimedean test $f$ on the source group matched by an
auxiliary test $g$ in the sense of `Transfer.Archimedean.Matches`:

1. the raw equality $SO_\delta(g_w)=a\sum_p\Delta(\delta,p)\,O_p(f_z)$,
   which keeps the local multiplier $a$;
2. the corrected matching of $f_z$ with $a^{-1}g_w$;
3. for an indexed family of translations that contains $(1,1,1)$, the
   equivalence between a match for $f$ and a single common witness for
   every member of the family.

A private helper `together` proves a conjunction $P\wedge Q$ from $P$ and
$P\to Q$. The proof uses it twice, so that part 2 is derived from part 1
and part 3 from parts 1 and 2.

## The raw equality

The lemma `GeometricTransfer.ArchIntegrals.aux_eq` identifies the space
`auxiliaryTests S W` with the space of tests `(aux S W).tests` on which
the central pullback `Central.pullAux` acts. The proof uses it to view
$g$ as an element of the second space. Fix a strong row $\delta$, source
representatives $R$ and stable representatives $T$. The calculation has
three steps:

- `GeometricTransfer.ArchIntegrals.Central.raw_stable_pull`, with the
  alignment of the stable measures under $w$, moves the translation from
  the test $g_w$ to the translated row and the translated stable
  representatives `Central.translateReps w T`.
- The original matching equality for $f$ and $g$ applies on the
  translated row, which is again strong by the compatibility hypothesis,
  with the translated source and stable representatives.
- `GeometricTransfer.ArchIntegrals.Central.Compatible.transferSum_pull`,
  with the alignment of the source measures under $z$, returns to the row
  $\delta$, the original representatives and the translated source test
  $f_z$. This step introduces the multiplier $a$.

## The corrected matching

Restriction of a test to a weighted orbit is linear. The proof moves a
scalar $c$ through the orbit integral with `integral_const_mul`, and then
through the finite sum over stable representatives with
`Finset.mul_sum`. This gives
$SO_\delta(c\,k)=c\,SO_\delta(k)$ for every auxiliary test $k$. With
$c=a^{-1}$ and the raw equality, $a^{-1}a=1$ cancels the multiplier. The
compatibility of the measures and the existence of source and stable
representatives on every strong row are the corresponding parts of the
original match.

## A family of translations

Suppose that $g$ matches $f$. The corrected matching, applied to the same
$g$ at every index $i$, gives a common witness for the whole family.

For the converse, take a common witness $g$ and an index $i$ with
$z_i=1$, $w_i=1$ and $a_i=1$. Evaluation at each point shows that
`Central.pull V 1 f = f` and `translatedAux S W 1 g = g`, because
$1\cdot x=x$. After rewriting with these equalities and with
$1^{-1}=1$ and $1\cdot g=g$, the witness condition at $i$ is the original
match of $f$ with $g$.
