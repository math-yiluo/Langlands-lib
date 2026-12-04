# The symbolic K₂ cover over a finite field

The module `Langlands.Covering.BrylinskiDeligne.FiniteFieldK2Cover` treats
the central extensions of a group by the symbolic Milnor group \(K_2(k)\) of
a finite field \(k\). Since \(K_2(k)\) is trivial, the group itself, with the
identity projection, is such an extension, and every other one is identified
with it by its projection. The module draws the consequences for lifts and
pullbacks, and compares the pullback to the rational points of a split
maximal torus with the bisector cover of the torus. All declarations are in
the namespace `Langlands.Covering.BrylinskiDeligne.FiniteFieldK2Cover`.

## Setting

- `k : Type*` is a field with `[Finite k]`. Nothing else is assumed of it:
  no restriction on its size or characteristic.
- The coefficient group is `MilnorK2 k` (module `Langlands.KTheory.MilnorK2`),
  the group presented by the symbols \(\{a,b\}\), \(a,b\in k^\times\), with
  bimultiplicativity and \(\{a,b\}=1\) for \(a+b=1\) (Milnor, Theorem 11.1).
  `Langlands.KTheory.MilnorK2.eq_one_of_finite` (module
  `Langlands.KTheory.MilnorK2Finite`) proves that every element of
  `MilnorK2 k` is \(1\). This is the vanishing everything below rests on.
- \(G\), \(E\) and \(H\) are arbitrary groups, and extensions are Mathlib
  `GroupExtension`s: an injective `inl`, a surjective `rightHom`, and
  equality of the range of `inl` with the kernel of `rightHom`.

## The finite-field case of the cover

Brylinski and Deligne define central extensions of a reductive group
\(\mathbf G\) over a field \(k\) by the sheaf \(\mathbf K_2\), and such an
extension gives a central extension of \(\mathbf G(k)\) by \(K_2(k)\)
(Introduction, printed p. 6). Over a finite field \(K_2(k)=1\) (Milnor,
Corollary 9.13), so the extension of \(\mathbf G(k)\) is \(\mathbf G(k)\)
itself, mapped identically to \(\mathbf G(k)\). The module formalizes this at
the level of groups of points: it does not construct extensions of group
schemes by the sheaf \(\mathbf K_2\), and works with an arbitrary group \(G\),
which can be taken to be `rationalPoints J` for a group scheme \(J\) over
\(k\). No small field is excluded: the argument uses only the vanishing of
\(K_2(k)\), while the Introduction (printed p. 5) sets aside some small groups
over small finite fields when it describes Matsumoto's central extension
through the universal central extension.

## The identity extension

`groupExtension G : GroupExtension (MilnorK2 k) G G` has middle group \(G\),
the trivial homomorphism `1` as `inl` and `MonoidHom.id G` as `rightHom`.

- `inl` is injective because any two elements of `MilnorK2 k` are equal to
  \(1\) by `MilnorK2.eq_one_of_finite`.
- The range of the trivial homomorphism is \(\{1\}\), which is the kernel of
  the identity.
- The identity is surjective.

`central G` proves `(groupExtension G).inl.range ≤ Subgroup.center G`: the
range is \(\{1\}\).

## Projection identifies every extension with it

For an extension `S : GroupExtension (MilnorK2 k) E G`,
`extensionEquiv S : S.Equiv (groupExtension G)` is
`GroupExtension.Equiv.ofMonoidHom` applied to `S.rightHom`. Its two
hypotheses hold: `S.rightHom` composed with `S.inl` is the trivial
homomorphism (`S.rightHom_comp_inl`), which is the inclusion of the identity
extension, and the identity composed with `S.rightHom` is `S.rightHom`.
`GroupExtension.Equiv.ofMonoidHom` constructs the inverse map, so
`S.rightHom` is an isomorphism \(E\cong G\) commuting with the inclusions and
projections. `extensionEquiv_apply` records that the equivalence is
`S.rightHom` as a function.

## Lifts and splittings

For `S` as above and a homomorphism `f : H →* G`:

- `liftHom S f : H →* E` is the inverse of `extensionEquiv S` composed with
  `f`, and `rightHom_liftHom` proves `S.rightHom (liftHom S f x) = f x`.
- `liftHom_unique`: every `l : H →* E` with `S.rightHom.comp l = f` equals
  `liftHom S f`. Both have the same image under `S.rightHom`, which is
  injective since it underlies `extensionEquiv S`.
- `pullbackSplitting S f : (pullbackExtension S f).Splitting` is the
  homomorphism `pullbackLift S.rightHom f (liftHom S f) (MonoidHom.id H)`,
  \(h\mapsto(\mathrm{liftHom}\,S\,f\,(h),h)\), into the pullback group of
  pairs \((e,h)\) with `S.rightHom e = f h` (module
  `Langlands.GroupTheory.ExtensionPullback`). The second coordinate is the
  projection of the pullback extension, so this homomorphism is a right
  inverse of it by definition.

In particular, the pullback along the inclusion of the rational points of any
subgroup, for instance a unipotent one, splits, and the lift is unique.

## Comparison with the bisector cover of the torus

Let `J : GroupScheme (Spec (CommRingCat.of k))` with `[IsAffineHom J.X.hom]`,
and let `p : SplitPinning J` (module `Langlands.GroupScheme.Reductive.Pinning`).
It provides the commutative group scheme `p.torus`, its inclusion
`p.inclusion : p.torus.toGrp ⟶ J` as a maximal torus and the splitting
`p.isSplitTorus : IsSplitTorus p.torus.toGrp`. Write
\(T(k)\) for `rationalPoints p.torus.toGrp`, \(J(k)\) for `rationalPoints J`,
and \(\iota\) for `rationalPoints.map p.inclusion : T(k) →* J(k)`. Let `Q` be
a quadratic form on `cocharacterLattice p.torus` and `D : Bisector Q`, an
integral bilinear form with \(D(y,y)=Q(y)\).

The two extensions of \(T(k)\) by `MilnorK2 k` compared are:

1. `TorusK2Cover.groupExtension p.isSplitTorus D` (module
   `Langlands.Covering.BrylinskiDeligne.TorusK2Cover`): the extension of
   \(T(k)\) by the cocycle \(c_D\) with
   \(c_D\bigl(y(a),z(b)\bigr)=\{a,b\}^{D(y,z)}\) on evaluated cocharacters, the
   points of Brylinski–Deligne's cocycle (3.9.3);
2. `pullbackExtension (groupExtension (rationalPoints J)) ι`: the restriction
   of the identity extension of \(J(k)\) to \(T(k)\). Its middle group
   consists of the pairs \((g,t)\in J(k)\times T(k)\) with \(g=\iota(t)\).

`torusPullbackEquiv p D` is an equivalence of extensions from the first to the
second, so it commutes with the inclusions of `MilnorK2 k` and with the
projections to \(T(k)\). It is `extensionEquiv` of the first extension
followed by the inverse of `extensionEquiv` of the second: each extension is
identified with the identity extension of \(T(k)\) by its projection.
`torusPullbackEquiv_apply` gives it explicitly: an element \(e\) of the
bisector cover with projection \(t\) goes to the pair \((\iota(t),t)\). The
second coordinate is the projection, because the equivalence commutes with
projections (`GroupExtension.Equiv.rightHom_map`); the first equals
\(\iota\) of the second by the defining condition of the pullback, since the
projection of the identity extension is the identity.

In Brylinski–Deligne, a central extension by \(\mathbf K_2\) is a
\(\mathbf K_2\)-torsor with a multiplicative structure (Introduction,
printed p. 6), so its restriction to a split maximal torus is a
multiplicative \(\mathbf K_2\)-torsor on the torus. Section 3.10 (printed
p. 31) shows that every multiplicative \(\mathbf K_2\)-torsor on a split
torus is isomorphic to the trivial torsor with the multiplicative structure
given by the cocycle (3.9.3) of a bilinear form. Over a finite field all values
\(\{a,b\}^{D(y,z)}\) are \(1\), and the comparison holds for every bisector
\(D\) of every quadratic form. The proof does not compute with the cocycle: it
only uses that both extensions have the same base and the trivial coefficient
group. Of the split pinning it uses only the torus, its inclusion and its
splitting.

## Sources

- John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
  Studies 72 (1971), registered as
  `milnor-1971-introduction-algebraic-k-theory`, SHA-256
  `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
  Corollary 9.9, printed p. 75 (PDF p. 79): if \(A\) is a finite field then
  \(\{u,v\}=1\) for all units \(u\), \(v\). Corollary 9.13, printed p. 78
  (PDF p. 82): if \(A\) is a field then \(K_2A\) is generated by the symbols;
  in particular if \(A\) is a finite field then \(K_2A=1\). Theorem 11.1,
  printed p. 93 (PDF p. 97), gives the symbol presentation taken as the
  definition of `MilnorK2`. Milnor's \(K_2\) is defined through the Steinberg
  group; Matsumoto's theorem (Theorem 11.1) identifies it with the presented
  group. The Library's `MilnorK2.eq_one_of_finite` is proved for the
  presented group directly and does not use that identification.
- Jean-Luc Brylinski and Pierre Deligne, *Central extensions of reductive
  groups by K₂*, Publ. Math. IHÉS 94 (2001), registered as
  `brylinski-deligne-2001-central-extensions`, SHA-256
  `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
  Introduction, printed pp. 5–6 (PDF pp. 1–2): Matsumoto's central extension
  of \(\mathbf G(k)\) by \(K_2(k)\), and central extensions of \(\mathbf G\)
  by \(\mathbf K_2\) giving central extensions of \(\mathbf G(k)\) by
  \(K_2(k)\). Section 3.9, printed pp. 30–31 (PDF pp. 26–27), and formula
  (3.9.3), printed p. 31 (PDF p. 27): a bilinear form \(C\) on the
  cocharacter lattice, identified with \(\sum x_1\otimes x_2\), defines the
  2-cocycle \(x_1\otimes x_2\mapsto\{\mathrm{pr}_1^*x_1,\mathrm{pr}_2^*x_2\}\),
  whose class is the quadratic form \(C(y,y)\). Section 3.10, printed p. 31
  (PDF p. 27): every multiplicative \(\mathbf K_2\)-torsor on \(T\) is of this
  form.
