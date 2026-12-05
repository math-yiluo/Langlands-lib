# The modified root datum of the type C covers

The module `Langlands.Covering.Dual.SymplecticCoverDualProof` proves
`SymplecticCoverDualStatement` of `Langlands.Covering.Dual.CoverDualInstances`: for the covers
of type \(C\) described there, the modified root datum is equivalent to `P` for odd degree and
to `P.flip` for even degree, by equivalences that are the identity on indices.

The proof checks that the hypotheses of the two general criteria of
`Langlands.Covering.Dual.CoverDualInstances` hold: the scale criterion for odd degree and the
polar criterion for even degree. The theorem `symplecticCoverDual_of_criteria` derives
`SymplecticCoverDualStatement` from `ModifiedRootDatumScaleStatement` and
`ModifiedRootDatumPolarStatement`, and the theorem `symplecticCoverDual` applies it to the
Library's proofs of these criteria, `modifiedRootDatumScale` (module
`Langlands.Covering.Dual.ModifiedRootDatumScaleProof`) and `modifiedRootDatumPolar` (module
`Langlands.Covering.Dual.ModifiedRootDatumPolarProof`).

## Setting

As in `SymplecticCoverDualStatement`: `P : RootDatum ι X Y` is reduced with `[Finite ι]`, its
coroots span `Y` (`P.corootSpan ℤ = ⊤`), `b` is a base whose support is numbered by
`e : b.support ≃ Fin (r + 1)` with `P.pairing i j = CartanMatrix.C (r + 1) (e i) (e j)`
(`hC`), `Q : QuadraticForm ℤ Y` is invariant under every coreflection (`hQ`), and \(Q=1\) at
the coroot of the simple root numbered `Fin.last r` (`hlast`). Write \(\alpha_k^\vee\) and
\(\alpha_k\) for the simple coroot and simple root numbered \(k\in\{0,\dots,r\}\) (`sc`, `sr`),
\(\langle x,y\rangle\) for `P.toLinearMap x y`, and \(B\) for `Q.polarBilin`.

The entries of Mathlib's `CartanMatrix.C (r + 1)` are (`cartanC_apply`):
\(\langle\alpha_k,\alpha_k^\vee\rangle=2\), \(\langle\alpha_k,\alpha_{k+1}^\vee\rangle=-1\),
\(\langle\alpha_{k+1},\alpha_k^\vee\rangle=-1\) for \(k+1<r\),
\(\langle\alpha_r,\alpha_{r-1}^\vee\rangle=-2\), and \(0\) otherwise. The simple root
\(\alpha_r\) is the long one.

## The basis \(f_k\)

For \(m\in\mathbb N\) let `tail m` be \(\alpha_m^\vee+\alpha_{m+1}^\vee+\dots+\alpha_r^\vee\)
(zero for \(m>r\)), and write \(f_k\) = `ftail k` for \(k\le r\). Then
\(f_m=\alpha_m^\vee+f_{m+1}\) (`tail_eq_add`), \(f_r=\alpha_r^\vee\) (`tail_last`), and from
the Cartan matrix \(\langle\alpha_k,f_m\rangle=0\) for \(m\ge k+2\) (`sr_tail_eq_zero`) and
\(\langle\alpha_m,f_{m+1}\rangle=-1\) for \(m<r\) (`sr_tail_succ`). In the usual coordinates,
with \(\alpha_k^\vee=e_k-e_{k+1}\) for \(k<r\) and \(\alpha_r^\vee=e_r\), the vector \(f_k\) is
\(e_k\).

## Values of \(Q\)

Weyl invariance gives \(B(\alpha_k^\vee,y)=Q(\alpha_k^\vee)\langle\alpha_k,y\rangle\)
(`polarBilin_sc`, from the Library's `polarBilin_coroot`; Weissman's Lemma 1.2).

- `Q_sc_of_lt`: \(Q(\alpha_k^\vee)=2\) for \(k<r\), that is, at the coroots of the short simple
  roots (these coroots are long). By descending induction on \(k\): the
  symmetry \(B(\alpha_k^\vee,\alpha_{k+1}^\vee)=B(\alpha_{k+1}^\vee,\alpha_k^\vee)\)
  (`polarBilin_comm`) reads
  \(Q(\alpha_k^\vee)\cdot(-1)=Q(\alpha_{k+1}^\vee)\cdot c\) with \(c=-2\) when \(k+1=r\) and
  \(c=-1\) otherwise, and \(Q(\alpha_r^\vee)=1\), \(Q(\alpha_{k+1}^\vee)=2\) for \(k+1<r\).
- `Q_sc`: hence \(Q\) is \(1\) or \(2\) at every simple coroot.
- `Q_coroot`: \(Q\) is \(1\) or \(2\) at every coroot. Every root is obtained from a simple
  root by simple reflections (Mathlib's `RootPairing.Base.induction_reflect`), the coroot of a
  reflected root is the coreflected coroot (`RootPairing.coroot_reflectionPerm`), and \(Q\) is
  invariant under coreflections.
- `Q_tail`: \(Q(f_m)=1\) for \(m\le r\), by descending induction: the coreflection in
  \(\alpha_m\) sends \(f_{m+1}\) to
  \(f_{m+1}-\langle\alpha_m,f_{m+1}\rangle\alpha_m^\vee=f_m\).

## Orthogonality

`polarBilin_ftail`: \(B(f_k,f_l)=2\delta_{kl}\). The diagonal case is
\(B(y,y)=2Q(y)\) (`polarBilin_tail_self`). For \(m<l\) (`polarBilin_tail_of_lt`), by induction
on \(l-m\): \(B(f_m,f_l)=B(\alpha_m^\vee,f_l)+B(f_{m+1},f_l)\); when \(l=m+1\) this is
\(2\cdot(-1)+2=0\), and when \(l\ge m+2\) the first term is
\(Q(\alpha_m^\vee)\langle\alpha_m,f_l\rangle=0\). The case \(m>l\) follows by symmetry.

`span_ftail`: the \(f_k\) span \(Y\) over \(\mathbb Z\) when the coroots do, since the coroots
are spanned by the simple coroots (Mathlib's `RootPairing.Base.span_int_coroot_support`) and
\(\alpha_k^\vee=f_k-f_{k+1}\). Hence (`exists_coord`) every \(y\in Y\) is \(\sum_k c_kf_k\)
with integers \(c_k\) satisfying \(B(y,f_k)=2c_k\).

## The two degrees

`symplecticCoverDual_of_criteria` treats the two parities.

- Odd \(n=2m+1\). If \(y=\sum_kc_kf_k\) lies in the congruence lattice
  `congruenceLattice Q.polarBilin n`, then \(n\mid B(y,f_k)=2c_k\), so \(n\mid c_k\) because
  \(n\) is odd, and \(y=n\sum_k(c_k/n)f_k\). Also \(\gcd(n,Q(\alpha_i^\vee))=1\) because
  \(Q(\alpha_i^\vee)\in\{1,2\}\). These are the hypotheses of
  `ModifiedRootDatumScaleStatement`, which gives the equivalence from `P` to the modified datum.
- Even \(n=2m\). For \(x\in X\) put \(y=\sum_k m\langle x,f_k\rangle f_k\). The linear forms
  \(B(y,\cdot)\) and \(n\langle x,\cdot\rangle\) agree on every \(f_k\), so they are equal,
  because the \(f_k\) span \(Y\). If \(y'\) also satisfies \(B(y',z)=n\langle x,z\rangle\) for
  all \(z\), then \(y'\) and \(y\) have the same coordinates \(c_k=B(\cdot,f_k)/2\), so
  \(y'=y\). Also \(Q(\alpha_i^\vee)\in\{1,2\}\) is positive and divides \(n\). These are the
  hypotheses of `ModifiedRootDatumPolarStatement`, which gives the equivalence from the
  modified datum to `P.flip`.

`symplecticCoverDual` is `symplecticCoverDual_of_criteria modifiedRootDatumScale
modifiedRootDatumPolar`.

The type \(C\) computation above uses `[Finite ι]` and `[P.IsReduced]` only in `Q_coroot`, for
Mathlib's induction over the base; `[Module.Finite ℤ Y]` is passed on to the two criteria.

## Sources

- Martin H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696
  (2014), Lemma 1.2 and Construction 1.3, printed pp. 94–95 (one-based PDF pp. 6–7).
  Registered as `weissman-2014-split-metaplectic-groups`.
  [Published article](https://doi.org/10.1515/crelle-2012-0111)
- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), §16.1.2, printed p. 265 (one-based PDF p. 283 of the
  volume). That section treats \(\mathrm{Sp}_{2r}\) with \(n=2\), numbers the short simple
  coroot first, and states \(Q=1\) there, \(Q=2\) at the other simple coroots, and that the
  simple coroots form a basis of \(Y_{Q,2}\). The computation here uses Mathlib's numbering,
  where the long simple root is last, and covers every degree \(n\). Registered as
  `gan-gao-2018-langlands-weissman-program`.
