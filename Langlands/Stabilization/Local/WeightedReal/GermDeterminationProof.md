# Proof of determination by scalar tests

The theorem `germDetermination` proves `GermDeterminationStatement` of the
module `Langlands.Stabilization.Local.WeightedReal.GermDetermination` for
every finite set \(R\) of vectors in a finite-dimensional real inner product
space \(E\) and every subspace \(a\). The source is the end of the uniqueness
proof and remark (2) in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), V.6.2, printed p. 566.

Write \(P\) for `logFunctions R a`, \(P_0\) for `weakKernel R a`, \(V=P/P_0\)
for `GermSpace R a`, \(U\) for `regular R a` and \(q:P\to V\) for the
quotient map, so that `toTensorGerm` is \(q\otimes 1_D\).

## Route compared with the source

Mœglin and Waldspurger fix a basis \((v_i)\) of a complement of \(P_0\) in
\(P\) and lift the germ uniquely as \(\sum_i v_i\otimes\gamma_i\). For each
test \(f\), the weak equivalence class of \(\sum_i v_i(H)\,I(\gamma_i,f)\)
then determines the coefficients \(I(\gamma_i,f)\), and since this holds for
every \(f\), it determines the distributions \(\gamma_i\). The Lean proof does
not choose a complement: it takes a basis of the quotient \(V\) itself and
contracts tensors with linear forms on \(D\).

## Contraction and coordinates

For a module \(W\) and a linear form \(\varphi\) on \(D\), the private
definition `contract` is the linear map
\[
  W\otimes_{\mathbb C}D\longrightarrow W,\qquad
  w\otimes d\longmapsto\varphi(d)\,w .
\]
The private lemmas about it are the following.

- `contract_natural`: for a linear map \(q:W\to W'\), contraction commutes
  with \(q\otimes 1_D\), by induction on tensors.
- `contract_coord`: for a basis \(b\) of \(W\), Mathlib's
  `equivFinsuppOfBasisLeft` gives the finitely supported family of
  coefficients in \(D\) of a tensor, and the \(i\)-th coordinate of its
  contraction is \(\varphi\) applied to the \(i\)-th coefficient.
- `detect`: if a family of linear forms \(\varphi_f\) on \(D\) separates the
  points of \(D\), then two tensors in \(W\otimes D\) are equal exactly when
  all their contractions by the \(\varphi_f\) agree. The proof takes the basis
  `Module.Free.chooseBasis` of \(W\) (every complex vector space is free),
  compares the coefficient families one coordinate at a time and applies
  `contract_coord`.

## The scalar test

The private lemma `contract_eval` computes the contraction of a lift
pointwise: for \(z\in P\otimes D\) and \(H\in U\), the value at \(H\) of the
contraction of \(z\) is \(\varphi(\operatorname{evalLift}_H z)\). The private
lemma `scalar_test` then shows, for \(z,w\in P\otimes D\), that the
contractions of their images in \(V\otimes D\) are equal exactly when
\[
  H\longmapsto\varphi(\operatorname{evalLift}_H z)
  \quad\text{and}\quad
  H\longmapsto\varphi(\operatorname{evalLift}_H w)
\]
are weakly equivalent. By `contract_natural`, both contractions are images
under \(q\) of contractions in \(P\); two such images agree exactly when the
difference lies in \(P_0\), which by the definition of `weakKernel` is weak
vanishing of the difference of the underlying functions on \(U\).

For the first assertion of the statement, let \(\pi:F\to X\) be onto and
\(D\) a subspace of the continuous dual of \(X\). Put
\(\varphi_f(d)=d(\pi f)\) for \(f\in F\). These forms separate the points of
\(D\): if \(d(\pi f)=d'(\pi f)\) for every \(f\), then \(d\) and \(d'\) agree on
all of \(X\) because \(\pi\) is onto. Applying `detect` in \(V\otimes D\) and
then `scalar_test` for each \(\varphi_f\) gives the equivalence of the
statement.

## The constant case

Suppose every restricted root vanishes. The private lemma `no_forms` shows
that `projectedForms R a` is empty: each of its elements is a projection of
the form \(\langle\alpha',\cdot\rangle\) for a restricted root
\(\alpha'=0\), hence is zero, while `projectedForms` excludes zero. This is
the first conjunct of the second assertion.

With no projected forms the conditions defining `regular R a` and
`cone R a c` are empty, so both contain the origin, and no logarithmic factor
exists. The private lemma `constant_eval` shows by induction on the
generated algebra `Algebra.adjoin` that every element of \(P\) takes the same
value at any two points of \(U\). The private lemma `vanishes_at_zero` shows
that every \(v\in P_0\) vanishes at the origin: the origin lies in the cone
with angular constant \(1\), so the bound \(|v(H)|\le C\|H\|^r\) with \(r>0\)
along `approach R a 1` applies at \(H=0\) and gives \(|v(0)|\le C\cdot 0^r=0\).

The private lemma `trivial_germs` builds the equivalence. Evaluation at the
origin is a linear form on \(P\) vanishing on \(P_0\), so it descends to
\(g:V\to\mathbb C\). Let \(T:V\otimes D\to D\) be \(g\otimes 1_D\) followed by
\(\mathbb C\otimes D\cong D\), and \(S:D\to V\otimes D\) be
\(d\mapsto q(1)\otimes d\). Directly \(T(S(d))=d\). For \(S\circ T\), lift to
\(P\otimes D\) by Mathlib's `LinearMap.rTensor_surjective` and check pure
tensors: \(S(T(q(v)\otimes d))=q(1)\otimes v(0)d=q(v(0)\cdot1)\otimes d\), and
\(v(0)\cdot1=v\) in \(P\) by `constant_eval`. The resulting
`LinearEquiv.ofLinearMap T S` has inverse \(S\), which is the last conjunct.
On a pure tensor \(v\otimes d\) of \(P\otimes D\), \(T\) gives \(v(0)\,d\),
which equals \(v(H)\,d=\operatorname{evalLift}_H(v\otimes d)\) for every
\(H\in U\) by `constant_eval`; additivity extends this to every lift, which is
the evaluation formula of the statement.
