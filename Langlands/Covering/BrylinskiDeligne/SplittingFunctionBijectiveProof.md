# Splitting families and splitting functions of a bisector incarnation

This module proves `Langlands.Covering.BrylinskiDeligne.splittingFunctionBijective :
SplittingFunctionBijectiveStatement.{u}`. The statement is in
`Langlands.Covering.BrylinskiDeligne.DistinguishedSplitting`. Take a field `F : Type u`, an
affine group scheme `G` over `Spec F` with split pinning `p`, a Weyl-invariant quadratic form
`Q`, a bisector datum `δ = (D, η)`, `n` with `[NeZero n]` and a pairing
`h : UnitsModPow F n →* UnitsModPow F n →* ℂˣ`. The statement says that the map
`SplittingCharacterFamily.toSplittingFunction` is bijective. This map sends a splitting family
\(a\mapsto\tilde\chi_a\) of `δ.incarnation` to the splitting function
\(\chi(a,y)=\tilde\chi_a((y,1))\). This is the second step of Gan–Gao, Lemma 6.1.

The proof uses no hypotheses beyond those of the statement. Its only axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Notation

Write \(E\) for \(E_{Q,n}/s_f(Y^{sc}_{Q,n})\), the middle group of
`secondTwistLatticeExtension δ.incarnation n`. Write \(\iota\) for its inclusion `inl` of
\(F^\times/F^{\times n}\) and \(P(y)\) for `bisectorLatticePoint δ n y`, the class of
\((y,1)\) for \(y\in Y_{Q,n}\). The statement module supplies three facts about these points:

- the product formula \(P(y_1)P(y_2)=\iota([-1]^{D(y_1,y_2)})\,P(y_1+y_2)\)
  (`bisectorLatticePoint_mul`);
- the image of \(P(y)\) in \(Y_{Q,n}/Y^{sc}_{Q,n}\) is the class of \(y\)
  (`rightHom_bisectorLatticePoint`);
- \(\iota(\eta(\alpha^\vee_{Q,n}))\,P(\alpha^\vee_{Q,n})=1\) for every simple root \(\alpha\)
  (`inl_mul_bisectorLatticePoint_modifiedSimpleCoroot`).

All declarations below except the final theorem are in the namespace
`Langlands.Covering.BrylinskiDeligne.SplittingFunctionBijective`.

## The points \(\iota(z)P(y)\)

- `bisectorLatticePoint_zero`: \(P(0)=1\), by the product formula at \(y_1=y_2=0\).
- `exists_inl_mul_bisectorLatticePoint`: every \(e\in E\) is \(\iota(z)P(y)\). Choose \(y\)
  lifting the image of \(e\) in \(Y_{Q,n}/Y^{sc}_{Q,n}\). Then \(eP(y)^{-1}\) lies in the
  kernel of `rightHom`, which is the range of `inl`.
  `exists_pair_inl_mul_bisectorLatticePoint` restates this with the pair \((z,y)\) as one
  point.
- `inl_mul_bisectorLatticePoint_mul`: the product formula
  \(\iota(z)P(y)\cdot\iota(z')P(y')=\iota(zz'[-1]^{D(y,y')})\,P(y+y')\).
- `eq_of_inl_mul_bisectorLatticePoint_eq_one`: the class \(t\) with \(\iota(t)P(y)=1\) is
  unique, because `inl` is injective.
- `exists_inl_mul_bisectorLatticePoint_eq_one`: for \(y\in Y^{sc}_{Q,n}\), some
  \(\iota(t)P(y)\) is \(1\). `mem_modifiedCorootLattice_of_inl_mul_bisectorLatticePoint_eq_one`
  is the converse: \(\iota(t)P(y)=1\) forces \(y\in Y^{sc}_{Q,n}\).

## Injectivity

`toSplittingFunction_injective`. Let \(\tilde\chi\) and \(\tilde\chi'\) be two families with the same
splitting function. On \(\iota(z)P(y)\) both take the value
\(h(z,a)\,\tilde\chi_a(P(y))\), by the restriction condition `map_inl`. The two families
therefore agree on every element of \(E\) (`SplittingFamily.ext`).

## Surjectivity

Fix a splitting function \(\chi\) (`ψ : SplittingFunction δ n h` in Lean) and
\(a\in F^\times/F^{\times n}\).

1. `splittingFunction_apply_zero`: \(\chi(a,0)=1\), by condition (b) at \(y_1=y_2=0\).
2. `pairing_mul_splittingFunction_mul`: the values \(h(z,a)\chi(a,y)\) obey the product formula
   of the points \(\iota(z)P(y)\). This follows from condition (b), because
   \(h(\cdot,a)\) is a homomorphism. `pairing_mul_splittingFunction_add` deduces that these
   values multiply along pairs with \(\iota(t)P(y)=1\).
3. The defect on \(Y^{sc}_{Q,n}\). For \(w\in Y^{sc}_{Q,n}\), let \(t_w\) be the class with
   \(\iota(t_w)P(w)=1\) (the private `corootClass`). The private `corootDefect` is
   \(w\mapsto h(t_w,a)\chi(a,w)\). By step 2 it is a homomorphism on
   \(Y^{sc}_{Q,n}\). On a modified simple coroot \(\alpha^\vee_{Q,n}\), uniqueness gives
   \(t_w=\eta(\alpha^\vee_{Q,n})\), and condition (d) gives
   \(h(\eta(\alpha^\vee_{Q,n}),a)\,\chi(a,\alpha^\vee_{Q,n})=1\). These coroots form the basis
   `modifiedSimpleCorootBasis Q n` of \(Y^{sc}_{Q,n}\), so the defect is trivial (the private
   `corootDefect_eq_one`). The extension principle is `multiplicative_hom_ext_basis` from the
   module `SecondTwistLattice`: homomorphisms from a free \(\mathbb Z\)-module, written
   multiplicatively, agree when they agree on a basis.
4. `pairing_mul_splittingFunction_eq_one`: if \(\iota(t)P(y)=1\), then
   \(h(t,a)\chi(a,y)=1\). Indeed \(y\in Y^{sc}_{Q,n}\) and \(t=t_y\), so this is the
   triviality of step 3.
5. `pairing_mul_splittingFunction_congr`: if \(\iota(z)P(y)=\iota(z')P(y')\), then
   \(h(z,a)\chi(a,y)=h(z',a)\chi(a,y')\). Write the inverse of this point as
   \(\iota(z'')P(y'')\). Multiplying either side by it gives \(1\). By steps 2 and 4,
   \(h(z,a)\chi(a,y)\) and \(h(z',a)\chi(a,y')\) each give \(1\) when multiplied by
   \(h(z'',a)\chi(a,y'')\), so they are equal.
6. `familyCharacter ψ a`: the character \(\tilde\chi_a\) of \(E\) with
   \(\tilde\chi_a(\iota(z)P(y))=h(z,a)\chi(a,y)\) (`familyCharacter_inl_mul`). It is defined on
   a chosen decomposition of each element (the private `decomposition` and `familyFun`), and
   step 5 makes the value independent of the decomposition. It sends \(1=\iota(1)P(0)\) to
   \(1\) by step 1, and it is multiplicative by step 2.
7. `ofSplittingFunction ψ`: the family \(a\mapsto\tilde\chi_a\) is a splitting family.
   - Restriction: \(\tilde\chi_a(\iota(b))=\tilde\chi_a(\iota(b)P(0))=h(b,a)\), using
     \(P(0)=1\) and \(\chi(a,0)=1\).
   - Defect: the first-twist cocycle evaluated at the image of \(\iota(z)P(y)\) is
     \(h(a,a')^{Q(y)}\). Write \(X=h(a,a')^{Q(y)}\). Then
     \(\tilde\chi_{aa'}(\iota(z)P(y))=h(z,a)h(z,a')\chi(aa',y)\). Condition (c) gives
     \(\chi(aa',y)X=\chi(a,y)\chi(a',y)\), and `pairing_zpow_mul_self` from the module
     `DistinguishedSplitting` gives \(X^2=1\).
     The latter holds because \(n\) divides \(2Q(y)=B(y,y)\) on \(Y_{Q,n}\) and
     \(h(a,a')^n=1\). Hence
     \(\tilde\chi_{aa'}(\iota(z)P(y))=X\cdot\tilde\chi_a(\iota(z)P(y))\,\tilde\chi_{a'}(\iota(z)P(y))\),
     which is the multiplicativity law of a splitting family.
8. `toSplittingFunction_ofSplittingFunction`: the splitting function of this family is
   \(\chi\), since \(\tilde\chi_a(P(y))=\tilde\chi_a(\iota(1)P(y))=\chi(a,y)\).
   `toSplittingFunction_surjective` follows.

`splittingFunctionBijective` combines `toSplittingFunction_injective` and
`toSplittingFunction_surjective`.

## Comparison with Gan–Gao

Gan–Gao work with the pushout \(\tilde E_{Q,n}=Y_{Q,n}\times\mu_n\) of \(E_{Q,n}\) along
\(\chi_a\). They observe that a genuine character of \(\tilde E_{Q,n}\) is a function on
\(Y_{Q,n}\) satisfying (b). They then translate triviality on \(f\circ s^{sc}_Q\) into (d), and
the equality \(c_2=c_1\) of cocycles into (c). The Lean proof works directly on the quotient
\(E\), presented by the points \(\iota(z)P(y)\).

- Gan–Gao check (d) only on the simple coroots. The Lean proof derives triviality on all of
  \(Y^{sc}_{Q,n}\) from the basis property and the homomorphism of step 3.
- At the points \(P(y)\), the multiplicativity law of a splitting family reads
  \(\tilde\chi_{aa'}=h(a,a')^{Q(y)}\,\tilde\chi_a\tilde\chi_{a'}\). Condition (c) of
  `SplittingFunction` reads \(\chi(a,y)\chi(a',y)=\chi(aa',y)\,h(a,a')^{Q(y)}\). The two agree
  because \(h(a,a')^{2Q(y)}=1\) on \(Y_{Q,n}\), and step 7 uses exactly this. The statement
  module compares the Lean conditions (b)–(d) with the printed ones.

## Source

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), 187–275. §6.1, Lemma 6.1 and the discussion before it,
  printed pp. 218–219 (one-based PDF pp. 236–237 of the volume). Source ID
  `gan-gao-2018-langlands-weissman-program`.
