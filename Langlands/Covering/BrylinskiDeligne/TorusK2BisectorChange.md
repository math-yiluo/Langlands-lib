# Point coordinates and the cochain for changing the bisector of a split torus cover

The module `Langlands.Covering.BrylinskiDeligne.TorusK2BisectorChange` works with a split
torus \(T\) over a field \(F\) and a finite basis \(e=(e_i)_{i\in I}\) of its cocharacter
lattice \(Y\). It constructs two things. The first is the identification of \(T(F)\) with
tuples of units given by \(e\). The second is a cochain
\(b\colon T(F)\to K_2(F)\), built from a linear order on \(I\) and two bisectors \(D\) and
\(D'\) of the same quadratic form. This cochain is used to compare the covers
`TorusK2Cover.Extension hT D` and `TorusK2Cover.Extension hT D'` of the module
`Langlands.Covering.BrylinskiDeligne.TorusK2Cover`.

## Setting

- \(F\) is any field, with no hypothesis on its size or characteristic.
- \(T\) is a `CommGroupScheme` over \(\operatorname{Spec}F\) with `hT : IsSplitTorus T.toGrp`.
  Its group of rational points is `rationalPoints T.toGrp`, written \(T(F)\).
- \(Y\) is `cocharacterLattice T`. For \(y\in Y\) and \(a\in F^\times\), \(y(a)\) denotes
  `TorusSymbol.cocharacterPoint y a`, the cocharacter \(y\) evaluated at \(a\).
- `e : Module.Basis I ℤ Y` is a basis indexed by a finite type `I` (`[Fintype I]`). The
  coordinates also use `[DecidableEq I]`. The triangular form and the cochain use a linear
  order `[LinearOrder I]`. For \(y\in Y\), \(e_i^*(y)\) denotes its \(i\)-th coordinate
  `e.repr y i`.
- \(Q\) is any `QuadraticForm ℤ Y`. `D D' : Bisector Q` are integral bilinear forms on \(Y\)
  with \(D(y,y)=D'(y,y)=Q(y)\), as in `Langlands.Covering.BrylinskiDeligne.QuadraticForm`.
- \(\{a,b\}\) is the canonical symbol `MilnorK2.symbol F a b` in the symbolic Milnor group
  `MilnorK2 F` of `Langlands.KTheory.MilnorK2`.

## Point coordinates

`TorusK2Cover.pointCoordinates hT e : T(F) ≃* (I → Fˣ)` is a composite of three maps:

- the inverse of cocharacter evaluation \(F^\times\otimes Y\simeq T(F)\), which is
  `TorusSymbol.unitsTensorPointEquiv hT`;
- the coordinates \(Y\simeq\mathbb Z^I\) of the basis \(e\);
- the identification \(F^\times\otimes\mathbb Z^I\simeq(F^\times)^I\) given by
  `TensorProduct.piScalarRight`.

All three are linear over the lifted integers `ULift ℤ`, on which the tensor products are
formed. Write \(x_i\) for the \(i\)-th coordinate of a point \(x\). The module proves:

- `TorusK2Cover.pointCoordinates_cocharacterPoint`: \(y(a)_i=a^{e_i^*(y)}\).
- `TorusK2Cover.pointCoordinates_cocharacterPoint_basis`: \(e_i(a)\) has coordinate \(a\)
  at \(i\) and \(1\) at every other index. As an equation of tuples this is `Pi.mulSingle i a`.
- `TorusK2Cover.eq_prod_cocharacterPoint`: every point is the product of the evaluated basis
  cocharacters at its coordinates,
  \[
  x=\prod_{i\in I}e_i(x_i).
  \]

## The upper triangular part of the difference

`TorusK2Cover.bisectorDifferenceUpper e D D'` is the bilinear form \(U\) whose matrix in the
basis \(e\) is
\[
U(e_i,e_j)=\begin{cases}D'(e_i,e_j)-D(e_i,e_j)&\text{if }i<j,\\ 0&\text{otherwise}\end{cases}
\]
(`TorusK2Cover.bisectorDifferenceUpper_apply_basis`). Both bisectors have the polarization
\(B_Q\) as their symmetrization (`Bisector.polarization_eq`). Hence the difference
\(D'-D\) is alternating:

- `TorusK2Cover.bisector_sub_self`: \((D'-D)(y,y)=0\);
- `TorusK2Cover.bisector_sub_flip`: \((D'-D)(z,y)=-(D'-D)(y,z)\);
- `TorusK2Cover.bisectorDifferenceUpper_sub_flip`: \(U-U^{t}=D'-D\), where \(U^t\) is
  `(bisectorDifferenceUpper e D D').flip`.

So \(U\) keeps one entry from each off-diagonal pair of the alternating form \(D'-D\), and
\(D'-D\) can be recovered from it.

## The cochain

`TorusK2Cover.bisectorCochain hT e D D'` is the function \(b\colon T(F)\to K_2(F)\) defined by
\[
b(x)=\{x,x\}_U,
\]
the tensor symbol `TorusSymbol.symbol hT U (MilnorK2.symbol F).toPairing x x` of
`Langlands.GroupScheme.TorusSymbol`. This is the same construction that defines the cocycle
\(c_D(x,z)=\{x,z\}_D\) of `TorusK2Cover.cocycle`. Here it is applied to \(U\) and evaluated
on the diagonal. The module proves:

- `TorusK2Cover.bisectorCochain_one`: \(b(1)=1\).
- `TorusK2Cover.bisectorCochain_cocharacterPoint`: \(b(y(a))=\{a,a\}^{U(y,y)}\).
- `TorusK2Cover.bisectorCochain_eq_prod`: in the coordinates of the basis,
  \[
  b(x)=\prod_{i}\ \prod_{j>i}\{x_i,x_j\}^{D'(e_i,e_j)-D(e_i,e_j)} .
  \]
  The proof writes \(x=\prod_i e_i(x_i)\) in both arguments of the tensor symbol and expands
  by its multiplicativity in each argument. The value on a pair of evaluated basis
  cocharacters is \(\{x_i,x_j\}^{U(e_i,e_j)}\), which is \(1\) unless \(i<j\).

\(b\) depends on the ordered basis \(e\) and not only on \(D\) and \(D'\). The module states
nothing that compares the cochains of different bases or orders. The module does not prove
that \(b\) relates the cocycles \(c_D\) and \(c_{D'}\).

## Provenance

The sources do not print this cochain. It is derived from them as follows.

- Jean-Luc Brylinski and Pierre Deligne, *Central extensions of reductive groups by K2*,
  Publ. Math. IHÉS 94 (2001), literature ID `brylinski-deligne-2001-central-extensions`,
  SHA-256 `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
  Formula (3.9.3), printed p. 31 (one-based PDF p. 27), sends a bilinear form \(C\in X\otimes X\)
  on \(Y\) to the \(K_2\)-cocycle \(x_1\otimes x_2\mapsto\{\mathrm{pr}_1^*x_1,\mathrm{pr}_2^*x_2\}\).
  The computation just before it, on the same page, gives
  \(H^2=\operatorname{coker}(\wedge^2X\to X\otimes X)=\operatorname{Sym}^2(X)\), with
  \(C\mapsto C(y,y)\). It shows that the differential sends a degree-one cochain
  \(A\in\wedge^2X\) to the bilinear form \(-A\). Two bisectors of \(Q\) have the same image
  \(Q\) in \(\operatorname{Sym}^2(X)\), so they differ by an alternating form, here \(D'-D\).
  On field points, the degree-one cochain of an alternating form needs a bilinear lift.
  The module takes the lift given by the ordered basis, namely the strictly upper triangular
  part \(U\), with \(U-U^t=D'-D\) (`TorusK2Cover.bisectorDifferenceUpper_sub_flip`). It then
  evaluates the field-point symbol of \(U\) on the diagonal.
- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), literature ID `gan-gao-2018-langlands-weissman-program`,
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
  Section 2.6, printed p. 200 (PDF p. 218), defines bisectors. Printed p. 201 (PDF p. 219)
  writes a bisector as \(D=\sum_k x^k_1\otimes x^k_2\in X\otimes X\) and the group law of the
  torus of the extension as
  \((t_1,1)(t_2,1)=(t_1t_2,\prod_k\{x^k_1(t_1),x^k_2(t_2)\})\). Apply this formula to
  \(U=\sum_{i<j}\bigl(D'(e_i,e_j)-D(e_i,e_j)\bigr)\,e_i^*\otimes e_j^*\), with \(e^*\) the dual
  basis of characters, on the pair \((x,x)\). Since \(e_i^*(x)=x_i\), the result is the
  product formula `TorusK2Cover.bisectorCochain_eq_prod`. The module proves that formula
  directly from the tensor symbol and uses no characters.
- Paper remark, not formalized in the module: printed p. 200 also requires a morphism of
  bisector data \((D,\eta)\to(D',\eta')\) to include a function \(\xi\colon Y\to F^\times\) with
  \(\xi(y_1+y_2)\xi(y_1)^{-1}\xi(y_2)^{-1}=(-1)^{D(y_1,y_2)-D'(y_1,y_2)}\). The function
  \(\xi(y)=(-1)^{U(y,y)}\) satisfies this condition, because
  \(U(y_1,y_2)+U(y_2,y_1)\equiv(D'-D)(y_1,y_2)\pmod 2\). Take \(F=k((t))\). The tame
  symbol \(K_2(k((t)))\to k^\times\) of Brylinski–Deligne, Remark 3.12 (printed p. 32), sends
  \(\{t,t\}=\{t,-1\}\) to \(-1\). It therefore sends \(b(y(t))=\{t,t\}^{U(y,y)}\) to \(\xi(y)\).
