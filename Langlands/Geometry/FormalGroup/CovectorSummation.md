# Summing families of full Witt covectors

`Full.Sparse` requires a single nilpotent ideal bounding the tails of all
members from the same index on, and only finitely many nonzero entries
across the family at each position. `Full.SumsTo` means that the indicated
covector is the coordinatewise eventual value of sums over finite subsets,
ordered by inclusion. These definitions are internal to the expansion of
covectors along a field basis.

`Sparse.sumsTo` proves existence in characteristic \(p\). If the common
bound starts at \(r\) and the ideal has zero \((m+1)\)-st power, any finite
partial sum still satisfies this bound. Its sum with one more term at
position \(-j\) is computed on the window through \(-\max(r,j)-m\).
Outside a finite set of indices, the added term vanishes throughout that
window. Inserting any finite number of these terms preserves the entry by
induction. The resulting stable entries satisfy the same tail bound.

Uniqueness follows by intersecting the two eventual equalities at each
position. The same window argument proves compatibility with addition and
negation. An algebra map preserves sums by applying it to each stable entry
and carries a tail bound to the image ideal with the same exponent.

This argument derives the summation rule from `addWindow_stable` and
`negWindow_stable` in `Langlands.Algebra.WittCovectorWindows`. The underlying
nilpotent-tail construction and binary sum stabilization are in Fontaine,
*Groupes p-divisibles sur les corps locaux*, II, §1.5, Proposition 1.1,
printed pp. 74–75 (`fontaine-1977-groupes-p-divisibles`, SHA-256
`72f60fd449eb18610d105d807e7cd21b596b7035fa99ae0743b1775f266202c8`).
