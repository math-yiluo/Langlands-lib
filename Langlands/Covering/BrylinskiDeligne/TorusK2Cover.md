# The bisector cover of a split torus by symbolic Milnor K₂

The module `Langlands.Covering.BrylinskiDeligne.TorusK2Cover` constructs, for a split torus
\(T\) over an arbitrary field \(F\) and a bisector \(D\) on the actual cocharacter lattice of
\(T\), the central extension of the rational points \(T(F)\) by \(K_2(F)\) whose cocycle on
evaluated cocharacters is \(\{a,b\}^{D(y,z)}\).

## Setting

- \(F\) is any field, with no hypothesis on its size or characteristic.
- \(T\) is a `CommGroupScheme` over \(\operatorname{Spec}F\) with `hT : IsSplitTorus T.toGrp`.
  Its group of rational points is `rationalPoints T.toGrp`, written \(T(F)\) below.
- \(Y\) is `cocharacterLattice T`, the group of morphisms \(\mathbb G_m\to T\).
- \(Q\) is any `QuadraticForm ℤ Y` and `D : Bisector Q` is an integral bilinear form
  `D.form` on \(Y\) with \(D(y,y)=Q(y)\) for all \(y\), as defined in the module
  `Langlands.Covering.BrylinskiDeligne.QuadraticForm`. No Weyl invariance or other
  hypothesis on \(Q\) is used.
- The coefficient group is `MilnorK2 F`, the symbolic presentation of Milnor §11 defined in
  `Langlands.KTheory.MilnorK2`, and \(\{a,b\}\) denotes its canonical Steinberg symbol
  `MilnorK2.symbol F a b` for units \(a,b\in F^\times\).
- For \(y\in Y\) and \(a\in F^\times\), \(y(a)\) denotes `TorusSymbol.cocharacterPoint y a`,
  the rational point obtained by evaluating the cocharacter \(y\) at \(a\).

## The Steinberg symbol as a pairing

`SteinbergSymbol.toPairing s` rewrites a Steinberg symbol \(s\) with values in a commutative
group \(A\) as the curried pairing `Fˣ →* Fˣ →* A`, using the two multiplicativity laws of
\(s\); `SteinbergSymbol.toPairing_apply` records that its values are those of \(s\). This is
the form of coefficient pairing taken by the tensor symbol construction of
`Langlands.GroupScheme.TorusSymbol`.

## The cocycle

`TorusK2Cover.cocycle hT D` is `TorusSymbol.normalizedCocycle` applied to `D.form` and the
pairing of the canonical Milnor symbol. It is a `NormalizedTwoCocycle` on \(T(F)\) with values
in `MilnorK2 F` for the trivial action `TorusSymbol.coefficientAction`. Its value at
\((x,z)\) is the tensor symbol `TorusSymbol.symbol hT D.form (MilnorK2.symbol F).toPairing x z`
(`TorusK2Cover.cocycle_apply`). That construction identifies \(F^\times\otimes Y\) with
\(T(F)\) through `TorusSymbol.unitsTensorPointEquiv` and pairs two points by \(D\) on the
lattice factors and by the symbol on the unit factors. Accordingly:

- `TorusK2Cover.cocycle_cocharacterPoint`: for \(y,z\in Y\) and \(a,b\in F^\times\),
  \[
  c_D\bigl(y(a),z(b)\bigr)=\{a,b\}^{D(y,z)} .
  \]
- `TorusK2Cover.cocycle_mul_left` and `TorusK2Cover.cocycle_mul_right`: \(c_D\) is
  multiplicative in each variable.

## The short exact sequence

`TorusK2Cover.Extension hT D` is the generic extension
`NormalizedTwoCocycle.Extension` of the module `Langlands.GroupTheory.CocycleExtension` for
this cocycle. Its elements are pairs \((\alpha,x)\) with \(\alpha\in K_2(F)\) (the field
`left`) and \(x\in T(F)\) (the field `right`), multiplied by
\[
(\alpha,x)(\beta,z)=\bigl(\alpha\beta\,c_D(x,z),\,xz\bigr),
\]
since the action is trivial. The type of the cocycle fixes the trivial action, so instance
search finds this group structure without activating `TorusSymbol.coefficientAction`.

`TorusK2Cover.groupExtension hT D` is the Mathlib `GroupExtension`
\[
1\to K_2(F)\xrightarrow{\;i\;}\widetilde T_D(F)\xrightarrow{\;p\;}T(F)\to 1,
\]
with \(i(\alpha)=(\alpha,1)\) and \(p(\alpha,x)=x\). Its three fields (injectivity of \(i\),
equality of the range of \(i\) with the kernel of \(p\), surjectivity of \(p\)) are the
corresponding results `TorusSymbol.inclusion_injective`,
`TorusSymbol.range_inclusion_eq_ker_projection` and `TorusSymbol.projection_surjective`.
`TorusK2Cover.groupExtension_inl` and `TorusK2Cover.groupExtension_rightHom` identify \(i\)
and \(p\) with `NormalizedTwoCocycle.Extension.inl` and
`NormalizedTwoCocycle.Extension.projection`.

`TorusK2Cover.central` proves that the range of \(i\) lies in the centre of the extension
group, in the form `(groupExtension hT D).inl.range ≤ Subgroup.center (Extension hT D)`.
It follows from `TorusSymbol.inclusion_central`, which uses the triviality of the action.

## The distinguished section

`TorusK2Cover.sectionMap hT D` is the `GroupExtension.Section` given by the normalized cocycle
section `NormalizedTwoCocycle.Extension.sectionMap`, \(s(x)=(1,x)\)
(`TorusK2Cover.sectionMap_apply`). It is a right inverse of \(p\)
(`TorusK2Cover.rightHom_sectionMap`), and \(s(1)\) is the identity
(`TorusK2Cover.sectionMap_one`) because the cocycle is normalized. It is in general not a
homomorphism:

- `TorusK2Cover.sectionMap_mul`: for \(x,z\in T(F)\),
  \[
  s(x)\,s(z)=i\bigl(c_D(x,z)\bigr)\,s(xz).
  \]
- `TorusK2Cover.sectionMap_cocharacterPoint_mul`: on evaluated cocharacters,
  \[
  s\bigl(y(a)\bigr)\,s\bigl(z(b)\bigr)=i\bigl(\{a,b\}^{D(y,z)}\bigr)\,s\bigl(y(a)\,z(b)\bigr),
  \]
  by rewriting the previous identity with `TorusK2Cover.cocycle_cocharacterPoint`.
- `TorusK2Cover.inl_mul_sectionMap`: every element \(e\) of the extension equals
  \(i(e_{\mathrm{left}})\,s(p(e))\).

## Sources and comparison

- Jean-Luc Brylinski and Pierre Deligne, *Central extensions of reductive groups by K2*,
  Publ. Math. IHÉS 94 (2001), literature ID `brylinski-deligne-2001-central-extensions`,
  SHA-256 `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
  Formula (3.9.3), printed p. 31 (one-based PDF p. 27), assigns to a bilinear form \(C\) on
  \(Y\), identified with \(\sum x_1\otimes x_2\in X\otimes X\), the \(K_2\)-cocycle
  \(x_1\otimes x_2\mapsto\{\mathrm{pr}_1^*x_1,\mathrm{pr}_2^*x_2\}\) on \(T\times T\), whose class
  is the quadratic form \(C(y,y)\). The proof of Proposition 3.11, printed p. 32 (PDF p. 28),
  takes for \(C\) any bilinear form with \(Q(y)=C(y,y)\), that is, a bisector of \(Q\).
- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), literature ID `gan-gao-2018-langlands-weissman-program`,
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
  Section 2.6, printed p. 200 (PDF p. 218), defines a bisector \(D\) of \(Q\) by
  \(D(y,y)=Q(y)\). Printed p. 201 (PDF p. 219) writes \(D=\sum_i x^i_1\otimes x^i_2\in
  X\otimes X\) and describes the torus of the extension as \(T\times K_2\) with
  \[
  (t_1,1)\cdot(t_2,1)=\Bigl(t_1t_2,\ \prod_i\{x^i_1(t_1),x^i_2(t_2)\}\Bigr).
  \]
- John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971),
  §11, for the symbolic presentation of the coefficient group (see
  `Langlands.KTheory.MilnorK2`).

In these terms Gan–Gao's element \((t,1)\) is \(s(t)\), and their group law is
`TorusK2Cover.sectionMap_mul` with \(c_D(t_1,t_2)=\prod_i\{x^i_1(t_1),x^i_2(t_2)\}\). For
\(t_1=y(a)\) and \(t_2=z(b)\) one has \(x(y(a))=a^{\langle x,y\rangle}\), so bimultiplicativity
of the symbol gives
\(\prod_i\{a,b\}^{\langle x^i_1,y\rangle\langle x^i_2,z\rangle}=\{a,b\}^{D(y,z)}\), the value
in `TorusK2Cover.cocycle_cocharacterPoint`. This comparison is a paper calculation: the module
has no character coordinates, and defines \(c_D\) directly from \(D\) on
\(F^\times\otimes Y\). Brylinski–Deligne state (3.9.3) for the Zariski sheaf \(K_2\) on
\(T\times T\); the module works only with the group of rational points and with the symbolic
group `MilnorK2 F` as coefficients.
