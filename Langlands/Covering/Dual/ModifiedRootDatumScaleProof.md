# The scale criterion for the modified root datum

The module `Langlands.Covering.Dual.ModifiedRootDatumScaleProof` proves the proposition
`Langlands.Covering.Dual.ModifiedRootDatumScaleStatement` of the module
`Langlands.Covering.Dual.CoverDualInstances`. The theorem is

```lean
theorem modifiedRootDatumScale : ModifiedRootDatumScaleStatement.{u}
```

for an arbitrary universe level `u`. It uses only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`.

## The statement

Let `P : RootDatum ι X Y` be a reduced root datum with `[Finite ι]` and `[Module.Finite ℤ Y]`,
let `Q : QuadraticForm ℤ Y` be invariant under every coreflection (`hQ`), and let `n : ℕ` be
positive (`hn`). Write \(B_Q\) = `Q.polarBilin` and
\(Y_{Q,n}\) = `congruenceLattice Q.polarBilin n`, the lattice of \(y\in Y\) with
\(n\mid B_Q(y,z)\) for all \(z\in Y\). The modified root datum
`modifiedRootDatum P Q n hn hQ` has cocharacters \(Y_{Q,n}\), characters the integral dual
`Module.Dual ℤ` \(Y_{Q,n}\), coroots \(n_i\alpha_i^\vee\) (`modifiedCoroot`) and roots
\(\alpha_i/n_i\) (`modifiedRoot`), where \(n_i=n/\gcd(n,Q(\alpha_i^\vee))\) is
`corootScale P Q n i`. This is Weissman's Construction 1.3 and the modified root datum of
Gan–Gao §5.1.

The statement has two hypotheses:

- `hY`: every element of \(Y_{Q,n}\) is \(n\) times an element of \(Y\);
- `hgcd`: \(\gcd(n,Q(\alpha_i^\vee))=1\) for every index \(i\) (`Int.gcd n (Q (P.coroot i)) = 1`).

Its conclusion is that there is an equivalence of root pairings
`f : RootPairing.Equiv P (modifiedRootDatum P Q n hn hQ)` that is the identity on indices and
whose inverse coweight equivalence `f.coweightEquiv.symm : Y ≃ₗ[ℤ] Y_{Q,n}` sends \(y\) to
\(ny\). In Mathlib's convention the coweight map of an equivalence from `P` to the modified datum
goes from \(Y_{Q,n}\) to \(Y\), hence the inverse.

The criterion is not a numbered result of the sources; it is a direct computation from
Construction 1.3. With \(Y_{Q,n}=nY\) and every \(n_i=n\), multiplication by \(n\) carries
\(\alpha_i^\vee\) to \(n\alpha_i^\vee\), and the root \(\alpha_i/n\) of the modified datum
pulls back to \(\alpha_i\).

## The proof

The proof follows this computation; every step is a separate declaration of the module.

1. **The coroot scales.** `corootScale_eq_of_gcd_eq_one` shows that
   \(n_i=n/\gcd(n,Q(\alpha_i^\vee))=n\) when the gcd is \(1\), by unfolding `corootScale`.
2. **Multiplication by \(n\).** `smulCongruenceLattice Q n : Y →ₗ[ℤ] Y_{Q,n}` is
   \(y\mapsto ny\), restricted in its codomain by the Library lemma
   `smul_mem_congruenceLattice` (\(B_Q(ny,z)=nB_Q(y,z)\)). It is injective
   (`smulCongruenceLattice_injective`) because \(Y\) is a free \(\mathbb Z\)-module
   (`free_of_rootDatum`, which uses the perfect pairing of `P`), so multiplication by
   \(n\neq0\) is injective (`LinearMap.lsmul_injective`). Under `hY` it is surjective, and
   `smulCongruenceLatticeEquiv P Q n hn hY : Y ≃ₗ[ℤ] Y_{Q,n}` is the resulting linear
   equivalence \(e\). The lemma `smul_smulCongruenceLatticeEquiv_symm_apply` records
   \(n\,e^{-1}(y)=y\) in \(Y\) for \(y\in Y_{Q,n}\).
3. **Coroots.** `modifiedCoroot_eq_smulCongruenceLatticeEquiv` shows that the modified coroot
   `modifiedCoroot P Q n hn hQ i` is \(e(\alpha_i^\vee)\): by `coe_modifiedCoroot` its value in
   \(Y\) is \(n_i\alpha_i^\vee\), and \(n_i=n\) by step 1.
4. **Roots.** `modifiedRoot_apply_eq_root'_smulCongruenceLatticeEquiv_symm` shows that the
   modified root takes the value \(\langle\alpha_i,e^{-1}(y)\rangle\) at \(y\in Y_{Q,n}\). The
   Library lemma `corootScale_mul_modifiedRoot_apply` gives
   \(n_i\cdot(\alpha_i/n_i)(y)=\langle\alpha_i,y\rangle\); with \(n_i=n\) and
   \(y=n\,e^{-1}(y)\) the right side is \(n\langle\alpha_i,e^{-1}(y)\rangle\), and \(n\) is
   cancelled in \(\mathbb Z\).
5. **The equivalence.** `modifiedRootDatumScaleEquiv` is the `RootPairing.Equiv` with
   - weight map `P.toPerfPair.trans e.symm.dualMap : X ≃ₗ[ℤ] Module.Dual ℤ Y_{Q,n}`, which sends
     \(x\) to the functional \(y\mapsto\langle x,e^{-1}(y)\rangle\): the identification of
     \(X\) with the dual of \(Y\) given by the perfect pairing of `P`, followed by the transpose
     of \(e^{-1}\);
   - coweight map \(e^{-1}:Y_{Q,n}\to Y\);
   - index equivalence `Equiv.refl ι`.

   The transpose condition `weight_coweight_transpose` holds by definition (`rfl`): both sides
   send \(y\in Y_{Q,n}\) and \(x\in X\) to \(\langle x,e^{-1}(y)\rangle\), the pairing of the
   modified datum being evaluation of a functional. The condition on roots is step 4, the
   condition on coroots is step 3 followed by \(e^{-1}(e(\alpha_i^\vee))=\alpha_i^\vee\), and
   both maps are bijective because they are linear equivalences. Mathlib's
   `RootPairing.Equiv.mk'` is not used, since it assumes a root system (roots spanning), which
   the statement does not assume.
6. **The conclusion.** `modifiedRootDatumScaleEquiv_indexEquiv` gives the identity on indices,
   and `modifiedRootDatumScaleEquiv_coweightEquiv_symm_apply` shows that the inverse of the
   coweight equivalence is \(e\), so it sends \(y\) to \(ny\) (`coe_smulCongruenceLatticeEquiv_apply`).
   The theorem `modifiedRootDatumScale` introduces the data of the statement and assembles
   these facts.

## Sources

- Martin H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696
  (2014), 89–141: §1.3, Lemma 1.2 and Construction 1.3, printed pp. 94–95 (one-based PDF
  pp. 6–7). Construction 1.3 defines \(n_i\) as the smallest positive integer with
  \(n_iQ(\alpha_i^\vee)\in n\mathbb Z\), which is \(n/\gcd(n,Q(\alpha_i^\vee))\), the lattice
  \(\tilde Y=Y_{Q,n}\), the coroots \(n_i\alpha_i^\vee\) and the roots \(n_i^{-1}\alpha_i\).
- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), 187–275: §5.1, printed pp. 212–213 (one-based PDF pp. 230–231), the
  modified root datum \((Y_{Q,n},\Phi^\vee_{Q,n},X_{Q,n},\Phi_{Q,n})\) with
  \(n_\alpha=n/\gcd(n,Q(\alpha^\vee))\).
