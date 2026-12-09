# A splitting prime for a rational polynomial

`SplitsOverPadic f p` means that the rational polynomial \(f\) splits
over \(\mathbb Q_p\). `exists_splitsOverPadic` gives such a prime for
every separable rational polynomial, outside any specified finite set.

The splitting field of \(f\) is a finite Galois extension of
\(\mathbb Q\). The prime realization form of Chebotarev gives an
unramified place above a rational prime outside the excluded set with
identity arithmetic Frobenius. The local degree at that place is one,
so the embedding from the base completion is an isomorphism.
Composing the splitting field's map to its completion with the
inverse isomorphism and the identification of the base completion
with \(\mathbb Q_p\) gives the rational embedding that transports the
splitting.

This supplies the auxiliary prime used for the rational Frobenius
algebra in Tate, *Endomorphisms of abelian varieties over finite
fields*, Invent. Math. 2 (1966), §2, printed p. 138.
[Published article](https://doi.org/10.1007/BF01404549)

## Axiom audit

```text
'Langlands.AbelianVariety.exists_splitsOverPadic' depends on axioms: [propext, Classical.choice, Quot.sound]
```
