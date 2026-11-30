# The modified root datum of a covering

In `Langlands.Covering.Dual`, let `P : RootDatum ι X Y` be an integral root
datum with characters `X` and cocharacters `Y`, let `Q : QuadraticForm ℤ Y`
be a quadratic form, and let `n : ℕ` with `hn : 0 < n`. Write \(\alpha_i\)
for `P.root i`, \(\alpha_i^\vee\) for `P.coroot i`, \(s_i\) for
`P.coreflection i` and \(B_Q\) for `Q.polarBilin`. The hypothesis
`hQ : ∀ i y, Q (P.coreflection i y) = Q y` says that \(Q\) is invariant
under every coreflection, which is Weyl invariance of \(Q\). The construction
uses three more hypotheses: `[Finite ι]`, `[P.IsReduced]` and
`[Module.Finite ℤ Y]`.

The cocharacter lattice of the construction is the congruence lattice
\(Y_{Q,n}=\{y\in Y : n\mid B_Q(y,z)\ \text{for all}\ z\in Y\}\). In Lean this
is `congruenceLattice Q.polarBilin n`, written \(L\) below. At each root index
\(i\), `corootScale P Q n i` is
\(n_i=n/\gcd(n,Q(\alpha_i^\vee))\).

Mathlib's convention is `P.pairing i j = P.root' i (P.coroot j)`, that is,
\(\langle\alpha_i,\alpha_j^\vee\rangle\).

## The lattices

`free_of_rootDatum` shows that `Y` is a free `ℤ`-module. The perfect
pairing of `P` makes `Y` reflexive, and a finitely generated reflexive
`ℤ`-module is free. It follows that the congruence lattice is free
(`free_congruenceLattice`) and reflexive (`isReflexive_congruenceLattice`),
and that its integral dual `Module.Dual ℤ L` is finitely generated
(`finite_dual_congruenceLattice`) and free (`free_dual_congruenceLattice`).
The characters of the construction are this dual,
\(\operatorname{Hom}_{\mathbb Z}(Y_{Q,n},\mathbb Z)\).

`dvd_polarBilin_coroot_of_mem_congruenceLattice` is the membership condition
of \(L\) tested against a coroot. `scaledCoroot_mem_congruenceLattice` shows
\(n_i\alpha_i^\vee\in L\); it is the scaled-coroot divisibility
`degree_dvd_polarBilin_scaledCoroot`.

## Roots and coroots

- `modifiedRoot P Q n hn hQ i` is the functional \(\alpha_i/n_i\) on \(L\).
  It is the divided root `dividedRoot` on the submodule \(L\).
  `corootScale_mul_modifiedRoot_apply` records
  \(n_i\cdot(\alpha_i/n_i)(y)=\langle\alpha_i,y\rangle\).
- `modifiedCoroot P Q n hn hQ i` is \(n_i\alpha_i^\vee\) as an element of
  \(L\). `coe_modifiedCoroot` gives its image in `Y`.

`modifiedRoot_modifiedCoroot_self` proves
\((\alpha_i/n_i)(n_i\alpha_i^\vee)=2\).
`corootScale_mul_modifiedRoot_modifiedCoroot` proves
\(n_i\,(\alpha_i/n_i)(n_j\alpha_j^\vee)=n_j\langle\alpha_i,\alpha_j^\vee\rangle\).
Its proof multiplies through by \(n_i\) and uses linearity of \(\alpha_i\).

`modifiedRoot_injective` and `modifiedCoroot_injective` show that the new
roots and coroots are pairwise distinct; both use
`eq_of_corootScale_mul_pairing`. That lemma takes indices \(i,j\) with
\(n_i\langle\alpha_j,\alpha_i^\vee\rangle=2n_j\) and
\(n_j\langle\alpha_i,\alpha_j^\vee\rangle=2n_i\). Multiplying the two
equations gives the Coxeter weight
\(\langle\alpha_i,\alpha_j^\vee\rangle\langle\alpha_j,\alpha_i^\vee\rangle=4\).
In a finite root pairing this means \(\alpha_i\) and \(\alpha_j\) are
linearly dependent, so reducedness gives \(\alpha_j=\pm\alpha_i\). The minus
sign would make \(\langle\alpha_j,\alpha_i^\vee\rangle=-2\), which contradicts
positivity of the scales. If two new roots coincide, evaluating them on both
new coroots gives the two equations above; the same holds when two new
coroots coincide. Without reducedness this can fail: for roots \(\alpha\) and
\(2\alpha\) the scaled coroots can coincide.

## The root datum

`modifiedRootDatum P Q n hn hQ` is the `RootDatum` with index type `ι`,
characters `Module.Dual ℤ L` and cocharacters `L`, as in Weissman's
Construction 1.3 and Gan–Gao §5.1:

- the pairing is evaluation (`toLinearMap := LinearMap.id`), which is perfect
  because \(L\) is reflexive;
- the root at index \(i\) is \(\alpha_i/n_i\) and the coroot is
  \(n_i\alpha_i^\vee\), at every index of the original datum;
- the reflection permutation is the original `P.reflectionPerm`.

Both reflection laws are checked in `Y` or after multiplying by a scale. The
coroot law combines `sub_dividedRoot_smul_scaledCoroot`,
\(y-(\alpha_i/n_i)(y)\,n_i\alpha_i^\vee=s_i y\), with
\(s_i\alpha_j^\vee=\alpha^\vee_{s_i j}\). The root law multiplies both sides by
\(n_j\). Both laws use that the reflection permutation preserves the scales,
\(n_{s_i j}=n_j\) (`corootScale_reflectionPerm`), which follows from the
invariance of \(Q\).

The `@[simp]` lemmas `modifiedRootDatum_root`, `modifiedRootDatum_coroot`
and `modifiedRootDatum_reflectionPerm` unfold the datum. So do
`modifiedRootDatum_toLinearMap_apply` and `modifiedRootDatum_pairing`.

### Cartan entries and reducedness

`corootScale_mul_modifiedRootDatum_pairing` is the relation between the
modified and original pairings:
\[
n_i\,\langle\tilde\alpha_i,\tilde\alpha_j^\vee\rangle
  = n_j\,\langle\alpha_i,\alpha_j^\vee\rangle,
\qquad \tilde\alpha_i=\alpha_i/n_i,\ \tilde\alpha_j^\vee=n_j\alpha_j^\vee.
\]
This is Weissman's equation (1.1),
\(\langle\tilde\alpha_i^\vee,\tilde\alpha_j\rangle
=n_in_j^{-1}\langle\alpha_i^\vee,\alpha_j\rangle\), with the roles of
\(i\) and \(j\) exchanged to match Mathlib's order of arguments.
`modifiedRootDatum_coxeterWeight` derives from it that the Coxeter weights
\(\langle\alpha_i,\alpha_j^\vee\rangle\langle\alpha_j,\alpha_i^\vee\rangle\)
of the two data agree. The instance `modifiedRootDatum_isReduced` uses this.
Linear dependence of two modified roots means Coxeter weight four, so the
original roots are dependent. Reducedness of `P` then gives \(j=i\) or
\(j=s_i i\), and the same holds in the modified datum, since it has the same
reflection permutation.

## The induced base

For a base `b : P.Base`, `modifiedBase P Q n hn hQ b` is the base of the
modified datum with the same support: its simple roots are
\(\alpha_i/n_i\) and its simple coroots are \(n_i\alpha_i^\vee\) for
\(i\in\) `b.support`. `modifiedBase_support` records
`(modifiedBase P Q n hn hQ b).support = b.support`; this holds by `rfl`.

The fields are proved as follows.

- `modifiedRootDatum_linearIndepOn_coroot`: the simple coroots are positive
  multiples of the original simple coroots, so they are linearly independent
  in `Y`, and hence in \(L\). `modifiedRootDatum_linearIndepOn_root` transfers
  this to the roots by Mathlib's `RootPairing.linearIndepOn_coroot_iff`.
- `modifiedRootDatum_pairingIn_nonpos`: by the Cartan relation and positivity
  of the scales, the new pairings of distinct simple indices are \(\le 0\),
  like the original ones.
- `modifiedRootDatum_root_mem_span` and `modifiedRootDatum_coroot_mem_span`:
  every new root and coroot lies in the integral span of the simple ones.
  The proofs use Mathlib's induction principle
  `RootPairing.Base.induction_reflect` over the original base. It applies
  because both data share their reflection permutations.

Mathlib's `RootPairing.Base.mkOfPairwiseLEZero` turns these facts into the
sign condition: every root and coroot is an integral combination of the
simple ones with coefficients all \(\ge 0\) or all \(\le 0\). `modifiedBase`
is then written with support `b.support`.

`corootScale_mul_modifiedBase_cartanMatrix` is the same relation for the
Cartan matrices of the two bases, \(n_i\tilde A_{ij}=n_jA_{ij}\) for simple
indices \(i,j\), where \(A_{ij}=\langle\alpha_i,\alpha_j^\vee\rangle\).

## Sources

- Martin H. Weissman, *Split metaplectic groups and their L-groups*,
  J. reine angew. Math. 696 (2014), §1.3, Construction 1.3 and equation (1.1),
  printed pp. 94–95 (one-based PDF pp. 6–7). There \(\tilde Y\) is the
  congruence lattice, \(\tilde\alpha_i^\vee=n_i\alpha_i^\vee\) and
  \(\tilde\alpha_i=n_i^{-1}\alpha_i\) on the simple roots, and \(\tilde X\)
  is the lattice of rational characters that are integral on \(\tilde Y\),
  identified here with \(\operatorname{Hom}_{\mathbb Z}(\tilde Y,\mathbb Z)\).
  Registered as `weissman-2014-split-metaplectic-groups` with SHA-256
  `52b8015c678377f6f0d2e9d9995558ba8a77a8fc870bce5c252c0decb1db78b3`.
  [Published article](https://doi.org/10.1515/crelle-2012-0111)
- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for
  Brylinski–Deligne extensions*, Astérisque 398 (2018), §5.1, printed
  pp. 212–213 (one-based PDF pp. 230–231 of the volume). The same
  construction is given there for every coroot \(\alpha^\vee\), with
  \(n_\alpha=n/\gcd(n,Q(\alpha^\vee))\), coroot \(n_\alpha\alpha^\vee\), root
  \(n_\alpha^{-1}\alpha\), cocharacters \(Y_{Q,n}\) and characters the dual
  lattice \(X_{Q,n}\). Registered as
  `gan-gao-2018-langlands-weissman-program` with SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.

The Lean construction takes the roots and coroots at every index of the
original datum, as in Gan–Gao. The base induced by an original base gives
Weissman's simple roots and coroots. The lemmas on finiteness, freeness,
injectivity and reducedness provide the hypotheses Mathlib requires of a
`RootDatum` and of `RootPairing.IsReduced`.
