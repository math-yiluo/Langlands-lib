# The Whittaker product in twisted endoscopy

Arthur, *The Endoscopic Classification of Representations*, §3.2,
(3.2.1) and p. 137, passes from a common splitting to a common global
Whittaker datum. `HeckeWhittakerStatement` states this change for the
corrected twisted factors of `Endoscopy.TransferFactor.Global.Twisted`.

## The virtual representation

Kottwitz and Shelstad, *Foundations of twisted endoscopy*, §5.3,
pp. 64–65, use the virtual representation

$$
 r=(X^*(T_G)^\theta\otimes\mathbb C)
       -(X^*(T_H)\otimes\mathbb C).
$$

`HeckeWhittaker.Data` takes the tori of the splittings and a torus
`fixed` whose character lattice maps injectively and Galois-equivariantly
onto the fixed characters of the source. One can use the torus of
coinvariants for this purpose. The two lattices in the difference have
equal rank. The global additive character is nontrivial and trivial on
the field. `Data.epsilon` is the quotient of the two local root numbers
in the order displayed.

Each lattice affords a rational representation with finite image,
so that averaging a positive definite rational form gives an invariant
symmetric form. This is the orthogonal case invoked by Arthur in citing
Fröhlich–Queyrut. The arithmetic input is `HasArtinProduct` of
`Endoscopy.TransferFactor.GlobalWhittaker`, for root numbers of torus
character lattices. It gives finite product one for each term, hence
for their quotient. The statement assumes this arithmetic result and
does not construct Artin root numbers.

## The absolute normalization

Take the two global references $a,b$, their relative data and the
three localization laws of `Twisted.ProductStatement`, the form of
Kottwitz–Shelstad §7.3 used here. For a convention $n$ the structure
`Splitting` requires a family $\Delta_v$ with the prescribed ratios.
At $a$ it uses the first, second and discriminant terms of the family.
The absolute third term $c_v$ comes from a lift of the obstruction
cycle of $a$, with compatibility of localization for the pairing.
`baseValue` is the local product at $a$,

$$
 \Delta_{D,v}=I_v\,II_v^{-1}c_v\,IV_v,\qquad
 \Delta'_v=(I_v c_v)^{-1}II_v\,IV_v ,
$$

where $I_v$ denotes the corrected splitting term. Localization gives
$\prod_v c_v=B(a)$, the global obstruction pairing. The other three
terms each have product one by `Twisted.ProductStatement`. Thus the
reference weight is $B(a)$ in the renormalized convention and
$B(a)^{-1}$ in the prime convention.

In both formulas multiply by $\varepsilon_v$ to obtain $\Delta_{\psi,v}$,
as in Kottwitz and Shelstad, *On splitting invariants and sign
conventions in endoscopic transfer*, §5.5, (5.5.1)–(5.5.2). This preserves
the local ratios and the product at $a$. For any match $x$ with
finitely supported relative terms against $a$, the assertion gives

$$
 \prod_v\Delta_{\psi,v}(x)=\prod_v\Delta_v(x)
 =\Delta_{\mathbb A,n}(x;a)=\Delta_{\mathbb A,n}(x;b).
$$

All but finitely many factors in each product are one. The realization
of the tori and the local splitting formulas for a particular endoscopic
datum remain inputs to the statement.
