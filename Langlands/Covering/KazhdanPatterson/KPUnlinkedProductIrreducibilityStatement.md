# Irreducibility of products of pairwise weakly unlinked segments

This file states one proposition, `KPUnlinkedProductIrreducibilityStatement`, and does not prove
it. It says that an ordered product of the representations \(Z(\Delta_i)\), or of the
representations \(L(\Delta_i)\), attached to pairwise weakly unlinked segments of a
Kazhdan–Patterson cover is irreducible.

## Setting

The setting is that of `KPMultisegmentClassificationStatement` (module
`KPMultisegmentClassificationStatement`). \(F\) is a nonarchimedean local field, \(n > 0\) is
invertible in \(F\) and \(F\) contains a primitive \(n\)-th root of unity. \(H\) is the Hilbert
pairing `KTheory.hilbertNormResiduePairing` or its inverse, \(c\) is an integer, and for every
\(s\) the cover \(\widetilde G_s\) of \(\mathrm{GL}_s(F)\) is given by the cocycle

```text
G s = (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c),
```

where `ψ s` is a character of the kernel of the Steinberg projection with
`ψ s (typeASteinbergDefect α x y) = H⁻¹ x y`. `D s` is a local splitting giving \(\widetilde G_s\)
its topology and \(\varepsilon\) is a faithful character of the \(n\)-th roots of unity; all
representations are genuine for \(\varepsilon\).

## The statement

Let \(d\) be a `KPMultisegmentOrdering` of degree \(r\): a list of segments
\(\Delta_1, \dots, \Delta_k\) (`d.segments`) whose degrees add up to \(r\). Assume that for all
\(i \ne j\) the segments \(\Delta_i\) and \(\Delta_j\) are not weakly linked
(`KPCuspidalSegment.IsWeaklyLinked`): no segment weakly equivalent to \(\Delta_i\)
(`KPCuspidalSegment.IsWeaklyEquivalent`, Kaplan–Lapid–Zou Definition 7.3) is linked with
\(\Delta_j\) (`KPCuspidalSegment.IsLinked`: the union of the supports is the support of a segment
and neither support contains the other). Let \(\omega\) be a character of the centre of
\(\widetilde G_r\) and \(P\) a genuine representation of \(\widetilde G_r\) such that

- `d.IsSocleProduct ω P`: \(P\) is isomorphic to the normalized induction along the block shape
  `d.shape` of a metaplectic tensor product, for \(\omega\), of representations \(Z(\Delta_i)\)
  (`IsKPSegmentSocle`), that is \(P \cong (Z(\Delta_1)\times\cdots\times Z(\Delta_k))_\omega\);
  for \(k = 0\) it says that \(P\) is one-dimensional with central character \(\omega\); or
- `d.IsCosocleProduct ω P`: the same with the representations \(L(\Delta_i)\)
  (`IsKPSegmentHead`), that is \(P \cong (L(\Delta_1)\times\cdots\times L(\Delta_k))_\omega\).

Then \(P\) is irreducible.

In rank \(0\) the product is one-dimensional, and for one segment it is isomorphic to
\(Z(\Delta_1)\) or \(L(\Delta_1)\); these cases are included.

## Origin

Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of
the general linear group over a non-archimedean local field*, Represent. Theory 27 (2023), state
in the proof of Theorem 7.5 (printed p. 1084) that an important technical step is the
irreducibility of \(\zeta(\mathfrak m)_\omega\) and \(\lambda(\mathfrak m)_\omega\) when the
segments of \(\mathfrak m\) are pairwise unlinked, and that it is proved as in Lapid–Mínguez,
*On parabolic induction on inner forms of the general linear group over a non-archimedean local
field*, Selecta Math. 22 (2016), Lemma A.7 (printed p. 49 of the manuscript), by induction on
the number of segments. Their Proposition 7.4 gives the case of two segments in terms of weak
linkage, which is why the hypothesis here is that the segments are pairwise not weakly linked.
The linear model is Mínguez–Sécherre, *Représentations banales de GL_m(D)*, Compos. Math. 149
(2013), Théorème 5.2 (printed p. 689), a case of Mínguez–Sécherre, *Représentations lisses
modulo ℓ de GL_m(D)*, Duke Math. J. 163 (2014), Corollaire 7.32 (printed p. 855).

The proposition is used for the existence and multiplicity one of the distinguished constituents
in Theorem 7.5: after grouping the segments of a multisegment by their end points
(Mínguez–Sécherre 2013, §5.3), the product of each group is a product of pairwise unlinked
segments.
