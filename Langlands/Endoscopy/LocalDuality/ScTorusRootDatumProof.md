# Proof of the Galois root datum of the simply connected preimage torus

`scTorusRootDatum` proves [`ScTorusRootDatumStatement`](ScTorusRootDatum.md).

## A lattice lemma

`RootDatum.eq_zero_of_root_pairing_eq_zero`: if the roots of a root datum
$P$ on $(M,N)$ span a subgroup of finite index in $M$, then a coweight $\nu$
with $\langle\alpha_i,\nu\rangle=0$ for all roots is zero. By induction on the
span, $\langle x,\nu\rangle=0$ for every $x$ in the root span. For $\chi\in M$,
with $n$ the (positive) order of $M/\mathrm{span}(\alpha_i)$, the element
$n\chi$ lies in the root span (`card_nsmul_eq_zero'` in the quotient), so
$n\langle\chi,\nu\rangle=0$ and $\langle\chi,\nu\rangle=0$. The pairing is
perfect, so `P.flip.toLinearMap.toPerfPair` is injective and $\nu=0$.

## The Lean proof

Let $G_{\mathrm{sc}}$ be the cover of the choice `a`, $U$ its inverse image
torus and $K$ the separable closure.

1. $G_{\mathrm{sc}}$ is simply connected (`a.isCover.isSimplyConnectedCover`),
   hence semisimple, connected reductive, smooth and affine.
   `isSimplyConnectedFieldExtension` shows that its base change to $K$ is again
   simply connected, hence semisimple and connected reductive; its affineness
   is the instance returned in the statement.
2. `Choice.scInclusion_isMaximalTorus` makes $U\to G_{\mathrm{sc}}$ a maximal
   torus; `maximalTorusBaseChange` gives the same for the base change to $K$,
   and `isSplitTorus_baseChange_of_isSepClosure` shows that $U_K$ is split.
3. `rootDatumExistence` over $K$ gives the finite index type, the root datum
   $P$ with `IsRootDatumOf` and its reducedness.
4. Root separation: `IsSemisimple.finite_quotient_rootSpan` (the base change is
   semisimple and $U_K$ is a split closed torus) makes the root span of finite
   index, and the lattice lemma applies.
5. The action is `IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus`. Its
   coweight map at $\sigma$ is by definition
   `cocharacterLattice.galoisRepresentation` at $\sigma^{-1}$, which is
   `torusAction` at $\sigma^{-1}$, so the required identity holds by `rfl`.
6. Open kernel: `torusLatticeGaloisContinuity` gives a finite-dimensional
   intermediate field $L$ such that every $\sigma$ fixing $L$ acts trivially on
   $X_*(U_K)$. Its fixing subgroup is open (`fixingSubgroup_isOpen`) and closed
   under inverses, and it lies in the kernel: for $\sigma$ in it the coweight
   map of the action at $\sigma$ is the identity, and an automorphism of a root
   pairing is determined by its coweight map
   (`RootPairing.Equiv.coweightHom_injective`). A subgroup containing an open
   subgroup is open (`Subgroup.isOpen_mono`).
