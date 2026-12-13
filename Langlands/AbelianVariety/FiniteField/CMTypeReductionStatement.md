# Frobenius of a prescribed CM type

`Langlands.AbelianVariety.CMTypeReductionStatement` states a consequence of good reduction for CM abelian varieties. Fix a CM number field \(L\), a prime \(p\), a field isomorphism \(\theta\colon\mathbb C\simeq\overline{\mathbb Q}_p\) and a CM type \(\Phi\) on \(L\). The type selects one embedding in each complex conjugate pair. There is no primitivity or splitting condition.

There exist \(b>0\) and an algebraic integer \(\pi\in L\) such that, for \(q=p^b\),

* every complex embedding sends \(\pi\) to a Weil \(q\)-number of weight one,
* at every \(w\mid p\), with ramification index \(e_w\) and residue degree \(f_w\), the multiplicative valuation satisfies
  \[
  v_w(\pi)^{e_w f_w}=v_w(q)^{n_w},\qquad
  n_w=\#\{\sigma\in\Phi : \theta\circ\sigma\text{ induces }w\},
  \]
* for each integer \(m>0\), some abelian variety over a finite field of size \(q^m\) has Frobenius with the same rational minimal polynomial as \(\pi^m\).

The Frobenius here is `frobenius0`, the image in the rational endomorphism algebra of the scheme map raising functions to the cardinality of the ground field. The statement retains just the finite-field consequences. It does not specify a lift, a CM action, simplicity, or compatible models as \(m\) varies.

## Derivation from the sources

Tate, *Classes d’isogénie des variétés abéliennes sur un corps fini*, Exposé 352, §4, pp. 102–105 (PDF pp. 9–12), Lemmas 4 and 5, equations (6)–(10) and the paragraph before Lemma 6, is the source (`tate-1968-classes-isogenie-bourbaki-352`, SHA-256 `a23d9cd18c2ccc155285428ca02f284bc546711c9eb9fe43555dd020fdd328f3`). Transport the type by \(\theta\) to Tate's algebraically closed field \(C=\overline{\mathbb Q}_p\). Lemma 4 gives a CM abelian scheme with this tangent character. Complete at the induced prime to apply Lemma 5. The residue field has size \(p^b\) for some positive \(b\). Tate's \(H_w\) consists of the embeddings extending to the completion at \(w\), equivalently those inducing \(w\), as measured by `Shimura.harrisPrime`. Its cardinality is the local degree \(e_w f_w\) by separability. Thus (10) on p. 103 gives the displayed identity after clearing denominators and passing from orders to multiplicative valuations.

The specialized field action sends Tate's \(\pi_0\) to Frobenius. The action is injective since it is unital on a positive-dimensional abelian variety, so minimal polynomials agree. Weil's theorem for Frobenius gives integrality and the weight-one condition at every complex conjugate. As Tate observes on p. 105, unramified extension of degree \(m\) replaces \(\pi_0\) by its \(m\)-th power. This gives the last clause with the same \(b\) and \(\pi\) throughout.

Compare Honda, *Isogeny classes of abelian varieties over finite fields*, p. 87 before Theorem 2 and §2, Theorems A and B and discussion on pp. 88–89 (PDF pp. 5–7, `provided-68dad10061b700445f35799ebccde10fde79a0009c36d1340473a62ed90cb44f`, SHA-256 `107c955a532832b458e822663e6307e46cb7df9caf11479eaaa3b9838f1536a7`). Honda uses invariant differentials for the type, obtains good reduction after finite extension, and expresses the Frobenius ideal by norms from a field containing the images of the embeddings. Tate's local formulation gives the count used here directly. No classification or surjectivity assertion of Honda–Tate is a premise.
