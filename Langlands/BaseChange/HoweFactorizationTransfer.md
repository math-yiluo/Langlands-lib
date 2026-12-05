# The cyclic-induction transfer factor under Howe factorization

Let `K/F` be a finite extension of p-adic fields and `E/F` an unramified
cyclic subextension of degree `r`. Write a generator `γ` of `K/F` as `δa`,
where `a` is a principal unit and some power `δ^N` belongs to `F` for `N`
invertible in the ring of integers of `F`. Set `D = F(δ)`, `M = ED` and
`m = [K:E]`. The transfer factor of multiplication by `γ` in `F ⊆ E ⊆ K`
is the transfer factor of multiplication by `a` in `D ⊆ M ⊆ K`
multiplied by `(-1)^((r-1)m ord_D(δ))`. The statement assumes regularity of
both restricted multiplication matrices and uses the Henniart–Herb
transfer factors with norm-kernel characters and unit coefficient
eigenvectors. The cyclic generators may be chosen independently.

## Proof

`howeFactorizationTransferMagnitude` identifies the positive parts using
the spectral local-field structure on `D` over `F`. The norm identity
`TwistedLocalDescent.residueNormalizedAbsoluteValue_norm` expresses the
absolute value on `D` through the norm to `F` for either the spectral
structure or the canonical p-adic structure. In the spectral case the
normed algebra structure gives the module topology. In the canonical
case `padicTowerModuleTopology` gives it. Substituting these identities in
the two discriminant absolute values identifies the positive parts for
the canonical structures. The sign comparison
`howeFactorizationTransferSign` supplies the multiplier. Multiplying the
two comparisons gives `howeFactorizationTransfer`.

## Sources

- J.-L. Waldspurger, *Intégrales orbitales tordues sur GL(N) et lemme
  fondamental*, VII 3, printed pp. 887–889. Parts (i) and (ii) give the
  separate comparisons of the two factors.
- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  nonarchimedean fields)*, §§3.2–3.3, printed pp. 139–140, and §7.8,
  printed pp. 169–170. These passages give the transfer-factor
  normalization and its use for inert local transfer.
