# Ordering the constituents in the three critical cases

`Langlands.Endoscopy.Tempered.CriticalLabelsStatement` derives the required finite enumerations from `Signs.Pattern`. Write $r$ for the number of simple indices. Each enumeration is a bijection from `Fin r` onto the original indices. If `special = false`, the specified restriction of the enumeration satisfies `MokLabels`. Thus it is injective with image precisely the active coordinates, and the bit of the central sign is the indicated parity at each coordinate.

* In the regular case let $q$ count the double constituents. Then $1\le q\le r$ and the first $q$ positions are precisely the doubles. All entries are active. The parity `odd1 q r` is even in these positions and odd elsewhere. In particular $r=1$ forces $q=1$.
* With an opposite-type double, $r\ge 1$ and the double is in position zero. All other entries are good singles. Only the nonzero positions index determinant signs, all odd as in `odd2 r`. When $r=1$ this domain is empty. The unique constituent still occurs in the full enumeration.
* With a good triple, $r\ge 1$ and the triple is in position zero. Every other entry is a good single. All signs are indexed and have odd parity as in `odd3 r`.

This is the combinatorial step between multiplicities and the component coordinates in C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, §7.4, pp. 201–204, (7.4.1)–(7.4.3), Proposition 7.4.1 and Remark 7.4.2, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`. The statement concerns the labels alone. The choice of comparison, including the companion for a single opposite-type double, requires separate identities.
