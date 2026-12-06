# Algebraic identities in the push-out along a symbol of bounded exponent

The module `Langlands.Covering.BrylinskiDeligne.SymbolSplitCoverAlgebra`
collects the group-theoretic identities in the push-out `Cover sym S` of
`Langlands.Covering.BrylinskiDeligne.SymbolSplitCover` that the construction
of the cover topology needs (`SymbolSplitCoverSigma`,
`SymbolSplitCoverLocal`). Here `sym : ExponentSymbol F A n` is a Steinberg
symbol \(s\) with values in \(A\), with \(a^n=1\) for \(a\in A\) and
\(n\neq0\) in \(F\), and `S` is a `SteinbergTorusCover`. \(\tilde x_\alpha\)
is the root lift `rootLift sym S α`. All declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne.SymbolSplitCover`. The identities in
Steinberg groups and in \(G(F)\) that are used here
(`FullSteinbergGroup.rootGenerator_mul_opposite`,
`SplitK2Cover.exists_conj_rootPoint`) are in
`Langlands.Covering.BrylinskiDeligne.LocalSplitCoverAlgebra`.

## Uniqueness of additive lifts

- `pow_eq_pow_of_rightHom_eq`: two elements over the same point of \(G(F)\)
  differ by a central element \(a\) of \(A\), and \(a^n=1\), so they have the
  same \(n\)-th power.
- `eq_of_additive`: two additive maps \(f,g:F\to\) `Cover sym S` over the same
  map to \(G(F)\) are equal. Indeed \(t=n\cdot(t/n)\), so
  \(f(t)=f(t/n)^n=g(t/n)^n=g(t)\).
- `rootLift_add`: the root lifts are additive
  (`SplitK2CoverPushout.rootLift_add`).

## Weyl conjugation

- `steinbergLift sym S`: the homomorphism from the full Steinberg group to the
  cover, over the map to \(G(F)\) (`rightHom_steinbergLift`).
  `weylLift sym S i`: the image \(\tilde n_i\) of the Weyl word \(w_i(1)\), over
  the Weyl point \(n_i\) (`rightHom_weylLift`).
- `exists_conj_rootLift`: \(\tilde n_i\,\tilde x_j(s)\,\tilde n_i^{-1}
  =\tilde x_{s_ij}(\pm s)\), with a sign independent of \(s\). Both sides are
  additive in \(s\) and lie over the same points by
  `SplitK2Cover.exists_conj_rootPoint`, so `eq_of_additive` applies.

## The torus

- `sectionLift sym S t`: the image under `torusLift` of \((1,t)\), the
  distinguished section `SymbolTorusCover.sectionMap` of the cover of \(T(F)\)
  by \(A\). It lies over \(t\) (`rightHom_sectionLift`).
  `sectionLift_mul_of_mem_left`, `sectionLift_mul_of_mem_right`: it is
  multiplicative when one factor lies in the subgroup
  `TorusSymbol.powerSubgroup p.torus n` of \(n\)-th powers
  (`SymbolTorusCover.sectionMap_mul_of_mem_left`, `..._right`).
- `torusLift_conj_rootLift`: conjugation by the image of an element \(y\) of
  the torus cover over \(t\) carries \(\tilde x_\alpha(s)\) to
  \(\tilde x_\alpha(\alpha(t)s)\). Write \(y=a\cdot\) `fromK2` \((e)\) with
  \(a\in A\) and \(e\) the distinguished section of the cover of \(T(F)\) by
  \(\mathbf K_2(F)\) at \(t\) (`SymbolTorusCover.eq_inl_mul_sectionMap`,
  `SymbolTorusCover.fromK2_sectionMap`). The factor \(a\) is central, and the
  image of \(e\) comes from the cover `S` of \(G(F)\) by \(\mathbf K_2(F)\),
  where the conjugation axiom `S.conj_steinbergHom` of `SteinbergTorusCover`
  gives the formula.
- `exists_steinbergLift_torusWord`: for a simple root \(\alpha_i\) there is a
  unit \(c\) with
  \(\tilde h_i(a)=s(c,a)\cdot\)`sectionLift`\((\alpha_i^\vee(a))\) for all
  \(a\in F^\times\). This is the torus-word axiom `S.steinbergHom_torusWord`
  pushed along the symbol: the element of \(\mathbf K_2(F)\) given by the
  bisector datum maps to \(s(c,a)\) under `MilnorK2.lift` (`MilnorK2.lift_symbol`).
  The unit \(c\) is the value of \(\eta\) of the bisector datum \(\delta\) on
  the simple coroot.
- `rootLift_mul_opposite`: for a simple root \(\alpha_i\) and \(b,c\in F\)
  with \(1+bc=z^n\) for a unit \(z\),
  \[
  \tilde x_i(c)\,\tilde x_{-i}(b)=\tilde x_{-i}(b/w)\cdot
  \mathrm{sectionLift}(\alpha_i^\vee(w))\cdot\tilde x_i(c/w),\qquad w=1+bc.
  \]
  For \(b=0\) both sides are \(\tilde x_i(c)\). Otherwise apply
  `steinbergLift` to the rank-one exchange
  `FullSteinbergGroup.rootGenerator_mul_opposite` and use
  `exists_steinbergLift_torusWord`. Since \(w/b=z^n\cdot b^{-1}\) and
  \(\alpha_i^\vee(z^n)\) is an \(n\)-th power, the section is multiplicative
  on this product. The symbol factors cancel because
  \(s(c_0,z^nb^{-1})=s(c_0,z)^n\,s(c_0,b^{-1})=s(c_0,b^{-1})\)
  (`ExponentSymbol.symbol_pow_right`), and the remaining central factor
  cancels.

## Origin

The Weyl conjugation and rank-one exchange formulas come from the Steinberg
relations used in `LocalSplitCoverAlgebra`. See Steinberg, *Lectures on
Chevalley Groups* (AMS, 2016), Lemmas 19–20 and relations (R1)–(R8), printed
pp. 22–23, and relations (A), (B), and (B′) and Theorem 8, printed p. 43.
The proof in the push-out uses the `SteinbergTorusCover` axioms, the unique
\(n\)-divisibility of the additive group of \(F\), and the bimultiplicativity
of the symbol. In `torusLift_conj_rootLift`, each element of the torus cover
by \(A\) is a product of a central element of \(A\) and the image of a torus
lift from the cover by \(\mathbf K_2(F)\). This factorization handles symbols
with arbitrary image in \(A\).
