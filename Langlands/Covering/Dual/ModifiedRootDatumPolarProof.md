# The polar criterion for the modified root datum: proof

The module `Langlands.Covering.Dual.ModifiedRootDatumPolarProof` proves the proposition
`Langlands.Covering.Dual.ModifiedRootDatumPolarStatement` of the module
`Langlands.Covering.Dual.CoverDualInstances`. The theorem is

```lean
theorem Langlands.Covering.Dual.modifiedRootDatumPolar :
    ModifiedRootDatumPolarStatement.{u}
```

for an arbitrary universe level `u`. It uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## The statement

Let `P : RootDatum ι X Y` be a reduced root datum with `[Finite ι]` and
`[Module.Finite ℤ Y]`, with roots \(\alpha_i\) in the characters \(X\), coroots
\(\alpha_i^\vee\) in the cocharacters \(Y\) and pairing \(\langle x,y\rangle\) =
`P.toLinearMap x y`. Let `Q : QuadraticForm ℤ Y` be invariant under every coreflection (`hQ`),
with polarization \(B_Q\) = `Q.polarBilin`, and let \(n>0\). Write \(Y_{Q,n}\) =
`congruenceLattice Q.polarBilin n` for the lattice of \(y\in Y\) with \(n\mid B_Q(y,z)\) for all
\(z\in Y\), and \(n_i\) = `corootScale P Q n i` \(=n/\gcd(n,Q(\alpha_i^\vee))\). The modified root
datum `modifiedRootDatum P Q n hn hQ` has coweights \(Y_{Q,n}\), weights
\(\operatorname{Hom}_{\mathbb Z}(Y_{Q,n},\mathbb Z)\), roots \(\alpha_i/n_i\) (`modifiedRoot`)
and coroots \(n_i\alpha_i^\vee\) (`modifiedCoroot`).

The hypotheses are:

1. for every \(x\in X\) there is exactly one \(y\in Y\) with \(B_Q(y,z)=n\langle x,z\rangle\) for
   all \(z\in Y\);
2. for every index \(i\), \(Q(\alpha_i^\vee)>0\) and \(Q(\alpha_i^\vee)\mid n\).

The conclusion is a `RootPairing.Equiv` from the modified root datum to the dual datum `P.flip`
whose index bijection is the identity and whose coweight equivalence \(X\to Y_{Q,n}\) sends
\(x\) to an element \(y\) with \(B_Q(y,z)=n\langle x,z\rangle\) for all \(z\). In Mathlib an
equivalence from `P₁` to `P₂` consists of a covariant weight map (here
\(\operatorname{Hom}(Y_{Q,n},\mathbb Z)\to Y\)), a contravariant coweight map (here
\(X\to Y_{Q,n}\)) and an index bijection, transposed to each other under the two perfect pairings
and carrying roots to roots and coroots to coroots.

## The proof

All auxiliary declarations are in the namespace
`Langlands.Covering.Dual.ModifiedRootDatumPolar`. Write `hpol` for hypothesis 1 and `hdiv`
for hypothesis 2.

**The polar map.** `polarMap P Q n hpol : X →ₗ[ℤ] Y` sends \(x\) to the element \(y\) of
hypothesis 1 (chosen with `Classical.choose`). It is additive and \(\mathbb Z\)-linear by the
uniqueness in hypothesis 1: \(B_Q(\varphi(x)+\varphi(x'),z)=n\langle x+x',z\rangle\) and
\(B_Q(a\varphi(x),z)=n\langle ax,z\rangle\). `polarBilin_polarMap` records
\(B_Q(\varphi(x),z)=n\langle x,z\rangle\), and `polarMap_eq_iff` characterizes \(\varphi(x)\) by
this identity. Since \(n\) divides every \(B_Q(\varphi(x),z)\), \(\varphi(x)\in Y_{Q,n}\)
(`polarMap_mem_congruenceLattice`); `polarLatticeMap` is \(\varphi\) with values in \(Y_{Q,n}\).

**A bijection \(X\to Y_{Q,n}\).**

- Injectivity (`polarLatticeMap_injective`): if \(\varphi(x)=0\) then
  \(n\langle x,z\rangle=0\) for all \(z\), so \(\langle x,\cdot\rangle=0\) because \(n\ne0\), and
  \(x=0\) because the pairing of `P` is perfect.
- Surjectivity (`polarLatticeMap_surjective`): for \(y\in Y_{Q,n}\), the map
  \(z\mapsto B_Q(y,z)/n\) is an integral linear functional on \(Y\) (`quotientFunctional`, with
  `mul_quotientFunctional` giving \(n\cdot B_Q(y,z)/n=B_Q(y,z)\)). By perfectness it is
  \(\langle x,\cdot\rangle\) for \(x\) = `P.toPerfPair.symm` of it, and then
  \(B_Q(y,z)=n\langle x,z\rangle\), so \(\varphi(x)=y\) by uniqueness.

`polarLatticeEquiv` is the resulting linear equivalence \(X\simeq Y_{Q,n}\).

**The coroot scales.** Since \(0<Q(\alpha_i^\vee)\) divides \(n\),
\(\gcd(n,Q(\alpha_i^\vee))=Q(\alpha_i^\vee)\), so \(n_i=n/Q(\alpha_i^\vee)\) and
\(n_iQ(\alpha_i^\vee)=n\) (`corootScale_mul_coroot_value`).

**Roots go to modified coroots.** Weyl invariance gives Weissman's identity
\(B_Q(\alpha_i^\vee,z)=Q(\alpha_i^\vee)\langle\alpha_i,z\rangle\) (`polarBilin_coroot`, from the
module `Langlands.Covering.Dual.CorootScale`). Hence
\(B_Q(n_i\alpha_i^\vee,z)=n_iQ(\alpha_i^\vee)\langle\alpha_i,z\rangle=n\langle\alpha_i,z\rangle\),
and uniqueness gives \(\varphi(\alpha_i)=n_i\alpha_i^\vee\) (`polarMap_root`).

**Modified roots pull back to coroots.** For \(x\in X\),
`modifiedRoot_polarLatticeMap` proves \((\alpha_i/n_i)(\varphi(x))=\langle x,\alpha_i^\vee\rangle\).
Multiplying by \(n=n_iQ(\alpha_i^\vee)\):
\(n_i\,(\alpha_i/n_i)(\varphi(x))=\langle\alpha_i,\varphi(x)\rangle\)
(`corootScale_mul_modifiedRoot_apply`), and
\(Q(\alpha_i^\vee)\langle\alpha_i,\varphi(x)\rangle=B_Q(\alpha_i^\vee,\varphi(x))
=B_Q(\varphi(x),\alpha_i^\vee)=n\langle x,\alpha_i^\vee\rangle\) by Weissman's identity, the
symmetry of the polarization and the defining property of \(\varphi\); then cancel \(n\ne0\).

**The weight map.** `polarWeightEquiv` is the transpose of \(\varphi\) through the perfect pairing
of `P`: the composite of the dual map
\(\operatorname{Hom}(Y_{Q,n},\mathbb Z)\simeq\operatorname{Hom}(X,\mathbb Z)\) of
`polarLatticeEquiv` with the inverse of `P.flip.toPerfPair` \(:Y\simeq\operatorname{Hom}(X,\mathbb Z)\).
It sends \(g\) to the \(y\in Y\) with \(\langle x,y\rangle=g(\varphi(x))\) for all \(x\)
(`toLinearMap_polarWeightEquiv`). This is the same construction as in Mathlib's
`RootPairing.Equiv.mk'`, with the roles of weights and coweights exchanged.

**The equivalence.** `polarEquiv` assembles the `RootPairing.Equiv` from the modified root datum
to `P.flip`:

- weight map `polarWeightEquiv`, coweight map `polarLatticeEquiv`, index bijection
  `Equiv.refl ι`; both maps are bijective because they are linear equivalences;
- transposition: the modified datum pairs \(g\) with \(y\) as \(g(y)\)
  (`modifiedRootDatum_toLinearMap_apply`), and `P.flip.flip` is `P`, so the condition is
  \(\langle x,\text{weight map}(g)\rangle=g(\varphi(x))\), which is
  `toLinearMap_polarWeightEquiv`;
- roots: the roots of `P.flip` are the coroots of `P`, and the weight map sends
  \(\alpha_i/n_i\) to \(\alpha_i^\vee\) because both pair with every \(x\) to
  \(\langle x,\alpha_i^\vee\rangle\) (`modifiedRoot_polarLatticeMap`, and injectivity of
  \(Y\to\operatorname{Hom}(X,\mathbb Z)\));
- coroots: the coroots of `P.flip` are the roots of `P`, and \(\varphi(\alpha_i)\) is the
  modified coroot \(n_i\alpha_i^\vee\) (`polarMap_root`).

`modifiedRootDatumPolar` takes this equivalence. Its index bijection is the identity by
definition, and its coweight equivalence is \(\varphi\), so the last clause of the statement is
`polarBilin_polarMap`.

The hypotheses `[Finite ι]`, `[P.IsReduced]` and `[Module.Finite ℤ Y]` enter only through the
construction `modifiedRootDatum`. Positivity of \(Q(\alpha_i^\vee)\) is used only to identify
\(\gcd(n,Q(\alpha_i^\vee))\) with \(Q(\alpha_i^\vee)\), and \(n>0\) for the cancellations and the
injectivity of \(\varphi\).

## Sources

The criterion is not stated in the sources below; the proof is a direct computation from the
definitions of the modified root datum and the polarization identity they contain.

- Martin H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696
  (2014), 89–141, §1.3: Lemma 1.2 (the identity
  \(B(\alpha_i^\vee,y)=Q(\alpha_i^\vee)\langle y,\alpha_i\rangle\)) and Construction 1.3 (the
  modified root datum, with \(n_i\) the least positive integer with \(n_iQ(\alpha_i^\vee)\in n\mathbb Z\)),
  printed pp. 94–95 (one-based PDF pp. 6–7). Registered as
  `weissman-2014-split-metaplectic-groups` with SHA-256
  `52b8015c678377f6f0d2e9d9995558ba8a77a8fc870bce5c252c0decb1db78b3`.
- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), 187–275, §5.1: the modified root datum
  \((Y_{Q,n},\{n_\alpha\alpha^\vee\},X_{Q,n},\{n_\alpha^{-1}\alpha\})\) with
  \(n_\alpha=n/\gcd(n,Q(\alpha^\vee))\), printed pp. 212–213 (one-based PDF pp. 230–231 of the
  volume). Registered as `gan-gao-2018-langlands-weissman-program` with SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
