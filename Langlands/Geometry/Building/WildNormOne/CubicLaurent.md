# A tame cubic over the field of four constants

`CubicLaurentStatement` asks for two nonarchimedean local fields $F,l$ of
characteristic two in universe zero. The data include $t\in F^\times$ and
$s\in l^\times$ of order one for their respective normalized additive
valuations, and a root $\zeta$ of $X^2+X+1$ in $F$. In characteristic two
such a root has multiplicative order three. The extension is Galois of
degree three, hence cyclic. Its valuation extends that on $F$, its normalized
order restricts to three times the order on $F$, and the residue
characteristic of $F$ does not divide three.

`CubicLaurentPair` specifies the fields and the embedding up to valued
isomorphism. For a single finite field $k$ of order four and characteristic
two, both fields admit isomorphisms to $k((X))$ preserving and reflecting
the valuation comparison. The respective parameters map to $X$. In these
coordinates every power series $a$ in the lower field maps to $a(X^3)$ in
the upper field. This determines the embedding on fractions. The equality
$t=s^3$ in $l$ also appears explicitly in `CubicLaurentStatement`.

## Origin

This is the field construction in the section “Fields and point” of the
[example of a wild norm-one torus](../../../../notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md).
Grouping Laurent exponents modulo three gives the three coordinates over
the lower field and substitution by $\zeta X$ preserves the lower field.
The use of two carriers allows different algebra structures on the two
copies of a Laurent field. The order and tameness conditions use the
conventions of `IsRamificationIndex` and `IsValuationExtension`, so the
fields can serve as inputs to `TameLiftedFieldsStatement`. The source for
the ramification convention is Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), §12.9.1, printed pp. 463–464, PDF pp. 494–495,
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The particular cubic is an example derived from these conventions.
