# Proportional nonstandard triples on the same groups

`NonstandardProportionalStatement` gives a fixed-chamber version of the
homothety reduction in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VI.5.6–7, pp. 697–703. It compares two given
triples on the same pinned groups. The maps in the two stable evaluations
on p. 700 are those of the comparison in VI.5.6, even though the lemma
there refers to 5.5. The statement combines the signed coroot criterion
with the change of variables on the second group. It does not treat a
change of pinning or of the underlying groups.

Let $T,T'$ have the same diagram pinnings $A,B$ over a field with a
specified extension. For $q\in\mathbf Q$, `Scaled T T' q` means agreement
of the signed root matching, multiplication of every root factor by $q$,
and multiplication of both rational linear maps by $q$. Each of the
following conditions suffices and is necessary.

* The cocharacter maps satisfy $j'_* = q j_*$.
* The signed root bijections agree and $b'(i)=q b(i)$ for every signed
  root $i$ of $B$.

At $q=1$ this is equality of the triples. These are derived criteria,
using the simple connectedness and fixed chambers in `Triple`.

Over a number field assume the cocharacter equality. The induction bounds
agree. Take a finite set $V$ good for both triples. If $B$ has a root,
$q$ is positive and a unit at every finite place outside $V$. There is no
such assertion on $q$ in empty type, where the triples agree anyway.

Let $R$ be a presentation for $T$. A `Parallel` family for $T'$ specifies
local triples on the same local pins. At each place in $V$ there must be
specializations of both triples with a common embedding of the geometric
fields and the same two ambient group identifications, those of the charts
of $R$. No agreement of their torus isomorphisms is assumed. Then the
local triples are scaled by $q$, the new `Local.Data` exist for the old
Haar measures, and every such choice gives `LocalConditions`. This defines
a replacement presentation with the same two ordinary systems and charts.

For the last assertion, whenever $T'\ne T$, require `Geometric` for every
rescaling of $R$ with multiplier $q$. This includes paired tests on the
second group, lower stability, transfer at $q^{-1}$, the two expansions
and compatibility with the exponential extensions. The inverse comes from
$g(Y)\mapsto g(q^{-1}Y)$ on p. 700. Under this hypothesis
`Presentation.Conclusion` holds for $R$ if and only if it holds for the
replacement. This compares the realizing tensors, uniqueness, finiteness
of slices and evaluation on germ pairs. No separate local scaling,
dimension or new row hypotheses enter this implication.
