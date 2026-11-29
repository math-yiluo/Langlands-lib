# A common finite Galois extension for two closed Weil factoring kernels

`Langlands.LocalFactor.CommonClosure.exists_finiteGalois_pairedFactoring`
proves `Langlands.LocalFactor.CommonClosure.PairedFactoringGaloisBoundStatement`
of the module `Langlands.LocalFactor.CommonClosurePairedFactoringStatement`, with
the four universes `uF`, `uE`, `uQ`, `uR` of \(F\), \(E\), \(Q\) and \(R\) kept
independent. The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Statement proved

For an embedding \(f:F\to E\) of \(p\)-adic fields over \(\mathbf Q_p\) and
group homomorphisms \(q_F:G_F\to Q\), \(q_E:G_E\to R\) to finite groups, there
is a finite Galois extension \(N/F\) inside the chosen algebraic closure of
\(F\) (a `CommonClosure.Extension F`) such that

- \(N\) contains `extensionIntermediateField F E f`, the image of \(E\) in that
  algebraic closure;
- `weilSubgroup F N`, the subgroup \(W_N\) of \(W_F\), lies in
  `factoringKernelClosure F qF`, the closure in \(W_F\) of the kernel of
  \(q_F\circ\mathrm{localProjection}_F\);
- the inverse image of \(W_N\) under `extensionWeilMap F E f` lies in
  `factoringKernelClosure E qE`.

## The proof

1. **Open normal subgroups on both sides.** `factoringKernelClosure_isOpen`
   (module `CommonClosureFactoringBrauer`) says both closed factoring kernels
   are open, and they have finite index there. `exists_open_normal_le`
   (module `CommonClosureBoundedBrauer`) then gives open normal subgroups
   \(U_F\le G_F\) and \(U_E\le G_E\) such that every element of \(W_F\)
   (resp. \(W_E\)) whose Galois projection lies in \(U_F\) (resp. \(U_E\))
   lies in the corresponding factoring kernel closure.

2. **An open subgroup of \(G_F\).** Write
   \(\iota=\) `extensionGaloisMap F E f` \(:G_E\to G_F\). It is an open
   embedding: `extensionGaloisMap_isClosedEmbedding` makes it an embedding and
   `extensionGaloisMap_range_isOpen` makes its range open. Hence
   \(H=U_F\cap\iota(U_E)\) is open in \(G_F\).

3. **Its normal core.** \(G_F\) is compact (the Krull topology on
   \(\mathrm{Gal}(\overline F/F)\)), so the open subgroup \(H\) has finite
   quotient (`Subgroup.quotient_finite_of_isOpen`) and finite index. Its normal
   core \(U=\) `H.normalCore` is closed, because \(H\) is closed
   (`Subgroup.normalCore_isClosed`), and has finite index, so it is open
   (`Subgroup.isOpen_of_isClosed_of_finiteIndex`).

4. **The fixed field.** Let \(K\) be the fixed field of \(U\) in
   \(\overline F\). Infinite Galois theory gives
   \(\mathrm{Fix}(K)=U\) (`InfiniteGalois.fixingSubgroup_fixedField`, using
   that \(U\) is closed); since \(U\) is open, \(K/F\) is finite
   (`InfiniteGalois.isOpen_iff_finite`); since \(U\) is normal, \(K/F\) is
   Galois (`IsGalois.of_fixedField_normal_subgroup`). The extension \(N\) of
   the statement is \(K\).

5. **\(K\) contains the image of \(E\).** By the Galois correspondence
   (`IntermediateField.le_iff_le`) it suffices that \(U\) lies in the fixing
   subgroup of `extensionIntermediateField F E f`, which equals the range of
   \(\iota\) by `extensionGaloisMap_range`. This holds since
   \(U\le H\le\iota(U_E)\le\iota(G_E)\).

6. **The kernel over \(F\).** An element \(w\in W_N\) has
   \(\mathrm{localProjection}_F(w)\in\mathrm{Fix}(K)=U\le U_F\), so
   \(w\) lies in `factoringKernelClosure F qF` by step 1.

7. **The kernel over \(E\).** If \(w\in W_E\) and its image under
   `extensionWeilMap F E f` lies in \(W_N\), then
   `localProjection_extensionWeilMap` rewrites the Galois projection of that
   image as \(\iota(\mathrm{localProjection}_E(w))\), which therefore lies in
   \(U\le\iota(U_E)\). Injectivity of \(\iota\)
   (`extensionGaloisMap_injective`) gives
   \(\mathrm{localProjection}_E(w)\in U_E\), so \(w\) lies in
   `factoringKernelClosure E qE` by step 1.

## Mathematical origin

This is the auxiliary bound described in the Markdown of
`CommonClosurePairedFactoringStatement`: a finite Galois extension over the
base field fine enough for the finite quotients over both fields of the
tower, as in the finite Galois extension that Henniart fixes in §3.1 of *Une
preuve simple des conjectures de Langlands pour GL(n) sur un corps p-adique*
(2000) before applying Brauer induction to its Galois group in §3.7. The
argument above is the standard one: intersect the two open subgroups inside
the base Galois group, pass to the normal core, and take the fixed field.
