# Integral CM models and Lie ranks

`Langlands.AbelianScheme.CMTypeIntegralModelStatement` concerns a CM number field \(L\), a prime \(p\), an identification \(\theta\colon\mathbb C\simeq\overline{\mathbb Q}_p\) and any CM type \(\Phi\). It asks for a characteristic-zero DVR \(R\) with finite residue field \(k\) of characteristic \(p\), an abelian scheme \(B/R\) of relative dimension \([L:\mathbb Q]/2\), and an action of the whole ring of integers \(\mathcal O_L\) by endomorphisms over \(R\).

Let \(A=B_k\). For each \(x\in\mathcal O_L\) with \(p\mid x^2-x\), the action on \(\operatorname{Lie}(A)\) is idempotent. The required rank of its image is the number of \(\sigma\in\Phi\) such that \(x\equiv1\) at the prime induced by \(\theta\circ\sigma\). Lean uses `baseChangeOrderAction` on the closed fibre, `lieSectionOrderAction` on the global sections of the Lie module, and `Module.finrank` over the global sections of the structure sheaf of \(\operatorname{Spec} k\), canonically \(k\). The rank condition records the local multiplicities of the type. The statement does not require the separate characteristic-zero characters to be recoverable from them.

## Origin

This is a derived integral variant of Tate, *Classes d’isogénie des variétés abéliennes sur un corps fini*, Exposé 352, §4, Lemma 4 and its proof, printed pp. 102–103, and §5, Theorem 3 and its tangent-space discussion, pp. 107–108 (PDF pp. 9–10 and 14–15, `tate-1968-classes-isogenie-bourbaki-352`, SHA-256 `a23d9cd18c2ccc155285428ca02f284bc546711c9eb9fe43555dd020fdd328f3`).

Tate uses rational multiplication and the tangent character in characteristic zero. To obtain the full order action one can take the lattice \(\mathcal O_L\) in the complex torus construction of Lemma 4, descend the abelian variety with the action of a finite integral basis, and extend the endomorphisms over a DVR of good reduction by the Néron property. One can work locally by transporting the complex variety to \(\overline{\mathbb Q}_p\) along \(\theta\) and descending to a finite extension of \(\mathbb Q_p\). Over a further finite extension containing all embedding values, the characteristic polynomial of \(x\) on the generic Lie space is
\[
  \prod_{\sigma\in\Phi}(T-\theta(\sigma(x))).
\]
All roots are integral. The Lie module is locally free and its action commutes with base change. Reduction of this polynomial gives a factor \(T-1\) precisely for each embedding counted above and a factor \(T\) for each other embedding. For an idempotent the multiplicity of the root one equals the rank of the image, in any characteristic. This explains the rank formulation even for ramified primes and counts larger than the characteristic.
