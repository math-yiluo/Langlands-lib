# The dual group of a Kazhdan–Patterson cover with gcd(2cr + r − 1, n) = 1

The module `Langlands.Covering.Dual.KazhdanPattersonCoverDual` proves
`Langlands.Covering.Dual.KazhdanPattersonCoverDualStatement` of the module
`Langlands.Covering.Dual.CoverDualInstances`, as the theorem
`Langlands.Covering.Dual.kazhdanPattersonCoverDual`, for every universe level `u`.

## The statement

Let `P : RootDatum ι X Y` be a reduced root datum with `[Finite ι]` and `[Module.Finite ℤ Y]`,
let `cY : Y ≃ₗ[ℤ] (Fin r → ℤ)` be a linear equivalence carrying every coroot of `P` to some
\(e_a-e_b\) with \(a\ne b\), let \(c\in\mathbb Z\), and let
\(Q=Q_c\circ\)`cY` = `(kazhdanPattersonForm r c).comp cY`, with its Weyl invariance `hQ`.
Let \(n>0\) with \(\gcd(2cr+r-1,n)=1\). Then

1. there is an equivalence `RootPairing.Equiv P (modifiedRootDatum P Q n hn hQ)` that is the
   identity on indices, and
2. for every base `b` of `P` and every field `k`, the pinned groups
   `modifiedDualPinning P Q n hn hQ b k` (the dual group of the degree-\(n\) cover) and
   `modifiedDualPinning P Q 1 Nat.one_pos hQ b k` (the dual group of the cover of degree one,
   whose root datum is that of the dual of `P`) are isomorphic (`SplitPinning.Iso`).

For `GL_r` with its standard coordinates this is the assertion of Gan–Gao §16.2 that the dual
group of the Kazhdan–Patterson cover is \(\mathrm{GL}_r\) when \(\gcd(2cr+r-1,n)=1\).

## The proof

Write \(B_Q\) = `Q.polarBilin` and \(Y_{Q,n}\) = `congruenceLattice Q.polarBilin n`.

- `polarBilin_kazhdanPattersonForm_comp_apply`: \(B_Q(y,z)=B_{Q_c}(cY\,y,cY\,z)\). Mathlib's
  `QuadraticMap.polarBilin_comp` writes the polarization of a composite as the polarization
  composed on both sides with the linear map.
- `mem_congruenceLattice_kazhdanPattersonForm_comp_iff`: \(y\in Y_{Q,n}\) exactly when
  \(cY\,y\in Y_{Q_c,n}\). Every vector of \(\mathbb Z^r\) is \(cY\,z\) for some \(z\), so
  \(n\mid B_Q(y,z)\) for all \(z\in Y\) is the same as \(n\mid B_{Q_c}(cY\,y,w)\) for all
  \(w\in\mathbb Z^r\).
- `exists_eq_smul_of_mem_congruenceLattice_kazhdanPattersonForm_comp`: given the congruence
  description `KazhdanPattersonCongruenceStatement` and \(\gcd(2cr+r-1,n)=1\), every
  \(y\in Y_{Q,n}\) is \(n\) times an element of \(Y\). By the previous lemma and the congruence
  description, \(c_{n,r}=n/\gcd(2cr+r-1,n)=n\) divides every coordinate of \(cY\,y\); with
  \(w_i=(cY\,y)_i/n\) one has \(cY\,y=n\,w\), hence \(y=n\cdot cY^{-1}(w)\).
- `kazhdanPattersonForm_comp_apply_eq_neg_one`: if \(cY\,y=e_a-e_b\) with \(a\ne b\), then
  \(Q(y)=Q_c(e_a-e_b)=-1\) by `kazhdanPattersonForm_single_sub_single`. So
  \(\gcd(n,Q(\alpha_i^\vee))=\gcd(n,-1)=1\) at every root index.
- `kazhdanPattersonCoverDual_of` derives the target from three statements of
  `CoverDualInstances`. The two previous facts are the hypotheses of the scale criterion
  `ModifiedRootDatumScaleStatement`, which gives the equivalence from `P` to the modified root
  datum, the identity on indices (part 1). The transfer `ModifiedDualGroupOfEquivStatement`
  turns that equivalence into the pinned isomorphism of part 2, for every base and field.
- `kazhdanPattersonCoverDual` applies `kazhdanPattersonCoverDual_of` to the Library's proofs of
  the three statements: `modifiedRootDatumScale`, `modifiedDualGroupOfEquiv` and
  `kazhdanPattersonCongruence`.

## Sources

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018): §5.1, printed pp. 212–213 (one-based PDF pp. 230–231 of
  the volume), for the modified root datum \((Y_{Q,n},\Phi^\vee_{Q,n},X_{Q,n},\Phi_{Q,n})\) and
  the dual group; §16.2, printed p. 267 (PDF p. 285), for the Kazhdan–Patterson covers of
  \(\mathrm{GL}_r\): the form \(B(e_i,e_i)=2c\), \(B(e_i,e_j)=2c+1\), the value
  \(Q(\alpha_i^\vee)=-1\), the lattice \(Y_{Q,n}\) and the dual group \(\mathrm{GL}_r\) when
  \(\gcd(2cr+r-1,n)=1\). Registered as `gan-gao-2018-langlands-weissman-program`.
- Martin H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696
  (2014): §1.3, Construction 1.3, printed pp. 94–95 (one-based PDF pp. 6–7), for the modified
  root datum, and §1.4 with Construction 1.6, printed pp. 95–97 (PDF pp. 7–9), for the dual
  group. Registered as `weissman-2014-split-metaplectic-groups`.
