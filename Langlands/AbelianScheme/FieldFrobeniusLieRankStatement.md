# Valuation of a Frobenius element from a Lie projector

`Langlands.AbelianScheme.FieldFrobeniusLieRankStatement` is a finite-field version of the local degree calculation in Tate's proof of the Shimura–Taniyama formula. Let \(A\) be an abelian scheme of dimension \(g\) over a finite field \(k\) of size \(q\) and characteristic \(p\). Assume a unital action \(\alpha\) of the integers of a number field \(L\) of degree \(2g\), and an integer \(\pi\in\mathcal O_L\) acting as the \(q\)-power scheme Frobenius. The statement assumes neither a CM type nor a lift of \(A\).

For \(w\mid p\), take any \(x\in\mathcal O_L\) idempotent modulo \(p\) whose residue is one at \(w\) and zero at all other primes above \(p\). The residue at any such prime is necessarily zero or one, so the Lean condition tests only for one. Write \(d_w\) for the rank of the image of the differential of \(\alpha(x)\), computed on global sections of the Lie module over \(\Gamma(\operatorname{Spec} k,\mathcal O)\cong k\). With the multiplicative valuation of `HeightOneSpectrum` the conclusion is
\[
  v_w(\pi)^{e_w f_w}=v_w(q)^{d_w},
\]
where \(e_w\) is the ramification index and \(f_w\) the inertia degree.

## Origin

Tate, *Classes d’isogénie des variétés abéliennes sur un corps fini*, Exposé 352, §4, Lemma 5 and (10), printed pp. 103–104, and §5, pp. 106–108, local degree calculation and Theorem 3 (PDF pp. 10–11 and 13–15, `tate-1968-classes-isogenie-bourbaki-352`, SHA-256 `a23d9cd18c2ccc155285428ca02f284bc546711c9eb9fe43555dd020fdd328f3`). Tate treats groups arising from a characteristic-zero model. The displayed equality isolates the degree calculation over the residue field and uses a full integral action.

Indeed, the \(w\)-idempotent of \(\mathcal O_L\otimes\mathbb Z_p\) cuts out a factor of the \(p\)-divisible group. On Lie it acts through its reduction modulo \(p\), precisely the class of \(x\). Its dimension is therefore \(d_w\). The full-degree action makes the isogeny degree of each nonzero integral element the absolute norm, by the rank-one rational Tate module at an auxiliary prime. In particular the \(w\)-part of the degree of \(\pi\) is \(p^{f_w\operatorname{ord}_w(\pi)}\), with \(\operatorname{ord}_w\) normalized to give a uniformizer value one. To separate the factors one can raise to a power making each prime ideal principal and use that elements invertible at \(w\) act invertibly on that factor. On the other hand Frobenius has degree \(q^{d_w}\) there. Equating these degrees and using \(\operatorname{ord}_w(p)=e_w\) gives the claimed multiplicative identity. This is the mathematical motivation for the statement.
