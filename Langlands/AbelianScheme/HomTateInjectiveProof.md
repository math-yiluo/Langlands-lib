# Injectivity and saturation of the integral Tate comparison

`homTateInjective` proves `HomTateInjectiveStatement` over any field in
which \(\ell\) is invertible. The comparison uses the \(\ell\)-adic Tate
modules of the two abelian schemes at the algebraic closure point.

Tensor induction writes each element of
\(\mathbf Z_\ell \otimes_{\mathbf Z} \operatorname{Hom}_k(A,B)\) as
\(1\otimes f+\ell y\), using a representative modulo \(\ell\) for the
coefficient of each pure tensor. If its image is divisible by \(\ell\),
the Tate-module map of \(f\) vanishes after evaluation at level one.
The evaluation from the source Tate module onto its geometric
\(\ell\)-torsion is surjective, so the geometric torsion restriction of
\(f\) vanishes. The torsion-restriction kernel theorem then expresses
\(f\) as \(\ell g\) over \(k\). Hence the original tensor is divisible by
\(\ell\). This is the divisibility step in Tate's §1, Lemma 1.

The target Tate module is free over \(\mathbf Z_\ell\) by
`geometricPrimeAdicRank`, so multiplication by \(\ell\) on the module of
linear maps is injective. For a tensor in the kernel, iterating the
divisibility step therefore gives divisibility by every \(\ell^n\).
In a basis from scalar extension of the free integral Hom module, every
coordinate reduces to zero modulo every \(\ell^n\), so the tensor is zero.

For the cokernel, a class killed by \(\ell\) has a representative whose
\(\ell\)-multiple is an image. The same divisibility step and cancellation
show that the representative is itself an image. Every nonzero scalar
in \(\mathbf Z_\ell\) is a unit times a power of \(\ell\), so the cokernel
is torsion-free.

J. Tate, *Endomorphisms of abelian varieties over finite fields*,
Invent. Math. 2 (1966), §1, Lemma 1, printed p. 135 (PDF p. 2).
Retained source `tate-1966-endomorphisms-abelian-varieties`, SHA-256
`47f284526522fb48840e1a1383b9bfc0bfc3f6aded39db6119a34a6e02214b87`.

## Axiom check

```text
'_private.Langlands.AbelianScheme.HomTateInjectiveProof.0.Langlands.AbelianScheme.exists_integral_representative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianScheme.HomTateInjectiveProof.0.Langlands.AbelianScheme.homTateMap_dvd_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.homTateInjective' depends on axioms: [propext, Classical.choice, Quot.sound]
```
