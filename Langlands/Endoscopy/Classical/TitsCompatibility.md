# Absolute roots and the two conventions for the discrepancy

`Langlands.Endoscopy.ClassicalTits.CompatibilityStatement` connects the
absolute-root formula of AGIKMS A.6, p. 153, with the defining matrices of
`TitsMatrix` and the target-side convention of Langlands–Shelstad,
*On the definition of transfer factors*, §2.1, Lemma 2.1.A, pp. 8–9 of the
retained PDF. It uses the coordinate bases of AGIKMS A.3, pp. 140–142.

## Root and coroot indexing

`positive k n` consists of coroots. Therefore `positive k.dual n` gives the
positive **roots** in the standard coordinates. Duality interchanges types B
and C and leaves A and D unchanged. On absolute roots, `counterpart` uses
$$
\alpha^\vee = 2\alpha/(\alpha,\alpha).
$$
The componentwise integer division is exact for these vectors. It fixes the
pair roots $e_i\pm e_j$, doubles a single axis and halves a doubled axis.
The statement asserts that the image of the positive roots is the positive
coroot set, and that on either sign the formula is involutive, has pairing
two, respects negation and commutes with signed permutations.

For valid $a,b$ the image of the returning roots is the returning coroot set.
Thus the specified integral exponent is
$$
x=\operatorname{defect}(k,a,b)=\sum_{\alpha>0,\ a\alpha<0,\ ba\alpha>0}\alpha^\vee.
$$
This is the indexing used when comparing with weights on the dual side.

## Moving the factor

In the split basis over a characteristic-zero field the statement requires
$N(a)T_y(t)=T_{ay}(t)N(a)$ for every cocharacter $y$ and every unit $t$.
For $s=ba\alpha$, the sign conditions above become $s>0$, $b^{-1}s<0$,
$a^{-1}b^{-1}s>0$. The statement identifies $ba x$ with
$\operatorname{defect}(k,b^{-1},a^{-1})$ and requires
$$
N(b)N(a)=T_{ba x}(-1)N(ba).
$$
The torus here acts on the target. The right-hand factor in `TitsMatrix`
uses $x$ in the source, as needed for `TitsProduct`.
