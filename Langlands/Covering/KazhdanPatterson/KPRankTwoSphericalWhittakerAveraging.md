# Whittaker coefficients and averages over the integral unipotent radical

The module `KPRankTwoSphericalWhittakerAveraging` prepares the equivariance part of
Kazhdan–Patterson Theorem II.3.1 b) (*Metaplectic forms*, pp. 130–131) at a finite place \(v\)
where the additive character is unramified. There a vector of the local theta representation is
fixed by the integral group \(K^*_v\). Its translate by a torus element is evaluated by averaging
over the integral unipotent radical. This is the averaging identity of KP Proposition I.4.3,
stated in the Library as `KPExceptionalSphericalAveragingStatement`. The module turns such an
average into an identity between Whittaker coefficients of the rank-two adelic cover.

Throughout, `p : E →* AdelicGL K 2` is the projection of the adelic cover \(E\), `s` the
rational splitting, and `U` a unipotent lift family. \(W(\varphi)(h)\) denotes the Whittaker
coefficient `borelWhittakerCoefficient U ψ φ h`. When \(\psi\) is trivial on \(K\) it is
\(\int_{N(K)\backslash N(\mathbb A_K)}\varphi(\tilde u(n)h)\,\overline{\psi(n_{01})}\,dn\).
\(\mathbf 1_v(y)\) is the adele supported at \(v\) with component \(y\)
(`kpAdeleSingle (.inl v) y`). Norms \(\|\cdot\|_v\) on the completion are read through
`finitePlaceCompletionRingEquiv v`.

## A norm estimate

* `norm_finitePlaceCompletionRingEquiv_mul_le_one`: if \(\|a/d\|_v\le 1\), \(dd'=1\) and
  \(\|t\|_v\le 1\), then \(\|a\,t\,d'\|_v\le 1\).

## Integral unipotent translations

* `borelWhittakerCoefficient_rightTranslate_single_eq_of_norm_le_one`: let \(\psi\) be trivial
  on \(K\) and on every \(\mathbf 1_v(y)\) with \(\|y\|_v\le 1\). Let \(h\in E\) have diagonal
  projection \(P=p(h)\) with \(\|P_{00,v}/P_{11,v}\|_v\le 1\), and let \(\|t\|_v\le 1\). Then
  for every \(\varphi\) left invariant under `s`,
  \[
    W\bigl(x\mapsto\varphi(x\,u(\mathbf 1_v(t)))\bigr)(h)=W(\varphi)(h),
  \]
  where \(u(\mathbf 1_v(t))\) is the lift (`U.lift`) of the upper unipotent matrix with entry
  \(\mathbf 1_v(t)\).

  *Proof.* The Library lemma `borelWhittakerCoefficient_rankTwo_rightTranslate_lift_eq` reduces
  the claim to \(\psi(P_{00}\,\mathbf 1_v(t)\,P_{11}^{-1})=1\). Moving the diagonal entries
  inside the single adele (`mul_kpAdeleSingle`, `kpAdeleSingle_mul`) gives the adele
  \(\mathbf 1_v(P_{00,v}\,t\,P_{11,v}^{-1})\). Its component has norm at most \(1\) by the norm
  estimate above, so \(\psi\) is trivial on it.

## Invariant elements of an isotypic space

* `mem_iSup_map_fixedVectors_of_isRightTranslationIsotypic`: let \(G\) be a topological group
  and \(\rho\) a smooth complex representation of \(G\) on \(V\). Let \(W\) be a space of
  functions on a group \(X\) that is isotypic of type \(\rho\) under right translation through
  \(j:G\to X\) (`IsRightTranslationIsotypic`). Let \(L\) be a compact open subgroup of \(G\).
  If \(\varphi\in W\) satisfies \(\varphi(x\,j(k))=\varphi(x)\) for all \(k\in L\), then
  \(\varphi\) lies in the span of the images \(T(V^L)\) of the \(L\)-fixed vectors. Here \(T\)
  runs over the \(G\)-equivariant linear maps from \(\rho\) into \(W\).

  *Proof.* Isotypy writes \(\varphi=\sum_i T_i x_i\) as a finite sum, with \(T_i\) equivariant.
  \(G\) acts diagonally on the tuples \((x_i)_i\), and this action is smooth: a finite
  intersection of open subgroups is open. Let \(f\) send a tuple \((z_i)\) to
  \(\sum_i T_i z_i\). For \(k\in L\), \(f\bigl((\rho(k)x_i)_i\bigr)\) is the right translate of
  \(\varphi\) by \(j(k)\), which is \(\varphi\). The Library's compact average
  `Compact.averageMap` over \(L\) is a finite orbit mean. By
  `Jacquet.map_averageMap_of_forall_eq`, \(f\) takes the value \(\varphi\) at the average of
  \((x_i)_i\). By `Compact.averageMap_mem_fixedVectors`, each coordinate \(y_i\) of that average
  is fixed by \(L\). Hence \(\varphi=\sum_i T_i y_i\).

## Averages over the integral radical

* `borelWhittakerCoefficient_mul_eq_of_integral_eq`: let \(V\) be a genuine smooth
  representation (`KPGenuineSmoothRep`) of a local cover \(\sigma\) of \(\mathrm{GL}_2(F_v)\).
  Let \(j\) be a homomorphism from the local cover to \(E\), and \(T\) a linear map from \(V\) to
  functions on \(E\) such that
  * each \(T x\) is continuous and left invariant under `s`;
  * \(T(\pi(g)x)\) is the right translate of \(T x\) by \(j(g)\).

  Let \(N_0\) be a subgroup of the local cover with a probability measure \(\mu\), such that
  \(j\) sends every element of \(N_0\) to the lift \(u(\mathbf 1_v(t))\) for some \(t\) with
  \(\|t\|_v\le 1\). Suppose that for an element \(g\), a scalar \(\kappa\) and a vector \(y\),
  \[
    \int_{N_0}\ell(\pi(kg)\,y)\,d\mu(k)=\kappa\,\ell(y)
  \]
  for every linear functional \(\ell\) on \(V\). Let \(\psi\) be continuous and trivial on \(K\)
  and on every \(\mathbf 1_v(y)\) with \(\|y\|_v\le 1\). Then for every \(h\) with diagonal
  projection and \(\|P_{00,v}/P_{11,v}\|_v\le 1\),
  \[
    W(T y)(h\,j(g))=\kappa\,W(T y)(h).
  \]

  *Proof.* For \(k\in N_0\), \(T(\pi(kg)y)\) is the right translate of \(T y\) by
  \(j(k)\,j(g)\). By the previous lemma and `borelWhittakerCoefficient_mul_right`, its
  Whittaker coefficient at \(h\) is \(W(Ty)(h\,j(g))\), independent of \(k\). The map
  \(x\mapsto W(Tx)(h)\) is a linear functional \(\ell\) on \(V\), by
  `borelWhittakerCoefficient_add` and `borelWhittakerCoefficient_smul`. The hypothesis on the
  average, applied to \(\ell\), integrates a constant against a probability measure. It gives
  \(W(Ty)(h\,j(g))=\kappa\,W(Ty)(h)\).

- `borelWhittakerCoefficient_mul_eq_of_isRightTranslationIsotypic`: the same identity for every
  invariant function in an isotypic space. In the setting of the previous lemma, let \(W'\) be a
  space of continuous functions on \(E\), left invariant under `s`, which is isotypic of type
  \(V\) under right translation through \(j\) (`IsRightTranslationIsotypic`). Let \(L\) be a
  compact open subgroup of the local cover. Suppose that
  \[
    \int_{N_0}\ell(\pi(kg)\,y)\,d\mu(k)=\kappa\,\ell(y)
  \]
  for every \(L\)-fixed vector \(y\) of \(V\) and every linear functional \(\ell\). Then every
  \(\varphi\in W'\) with \(\varphi(x\,j(k))=\varphi(x)\) for all \(k\in L\) satisfies
  \[
    W\varphi(h\,j(g))=\kappa\,W\varphi(h)
  \]
  for every \(h\) with diagonal projection and \(\|P_{00,v}/P_{11,v}\|_v\le 1\).

  *Proof.* By `mem_iSup_map_fixedVectors_of_isRightTranslationIsotypic`, \(\varphi\) lies in the
  sum of the images \(T(V^L)\) over the equivariant linear maps \(T\) from \(V\) into \(W'\).
  Induction over this sum (`Submodule.iSup_induction`) proves, for each element \(f\), that
  \(f\) is continuous and left invariant under `s` and satisfies the identity. On an image
  \(T y\) with \(y\) fixed by \(L\) this is the previous lemma. For \(0\) both sides vanish.
  Sums are handled by `borelWhittakerCoefficient_add`.
