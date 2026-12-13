# Power-centre equivariance of Whittaker coefficients on an isotypic space

The module `KPRankTwoIsotypicWhittakerEquivariance` belongs to the local part of
Kazhdan–Patterson Theorem II.3.1 b) (*Metaplectic forms*, pp. 130–131) at a place \(v\) of \(S\).
In the source, the space \(V_\theta\) spanned by the residues \(\theta f\) is, at a finite place
\(v\), isotypic of type \(V_0(\omega_v)\) under right translation (Theorem II.2.1, stated in the
Library as `KPThetaFiniteComponentStatement`). The module transfers the regional equivariance of
`exists_pos_borelWhittakerCoefficient_mul_powerCenter` (module
`KPRankTwoPowerCenterWhittakerEquivariance`), which holds for the image \(T x\) of a single
vector under a single equivariant map \(T\), to every function in such an isotypic space.

## Results

* `exists_pos_borelWhittakerCoefficient_mul_of_mem_span`: let \(g_i\in E\) and
  \(\kappa_i\in\mathbb C\) be indexed by \(i\in\iota\), and let \(R_i\) be a condition and
  \(N_i\) a real weight on \(E\). Let \(S\) be a set of continuous functions on \(E\), left
  invariant under the lift \(s\) of the rational points. Suppose that for each \(\varphi\in S\)
  there is \(c>0\) such that \(W\varphi(h\,g_i)=\kappa_i\,W\varphi(h)\) whenever \(R_i(h)\) and
  \(N_i(h)\le c\); here \(W\) is the Whittaker coefficient (`borelWhittakerCoefficient`). Then
  every function in the linear span of \(S\) has the same property, with its own constant.
* `exists_pos_borelWhittakerCoefficient_mul_of_isRightTranslationIsotypic`: let \(W'\) be a
  space of continuous functions on \(E\), left invariant under \(s\), and isotypic of type
  \(\rho\) under right translation through \(j\) (`IsRightTranslationIsotypic`). Suppose that
  \(T x\) has the property above for every equivariant linear map \(T\) from \(\rho\) into
  \(W'\) and every vector \(x\). Then every function in \(W'\) has it.
* `exists_pos_borelWhittakerCoefficient_mul_powerCenter_of_isotypic`: take the setting and
  hypotheses of `exists_pos_borelWhittakerCoefficient_mul_powerCenter`. Let \(W'\) be a space of
  continuous functions on \(E\), left invariant under \(s\), and isotypic of type \(V\) under
  right translation through \(j\). Then for every \(\varphi\in W'\) there is \(c>0\) with the
  following property. Let \(z\) be in the centre of the covered torus, lying over a diagonal
  matrix \(t^m\) for some \(t\), and let \(h\) have diagonal projection. If
  \(N_v(h)\le c\) and \(N_v(h\,j(z))\le c\), then
  \[ W\varphi(h\,j(z)) = \omega(z)\,\delta_B^{1/2}(z)\,W\varphi(h). \]
  Here \(N_v(h)=|a_v/d_v|_v\) for the diagonal entries \(a,d\) of the projection of \(h\),
  \(\omega\) is the central character of \(P\) and \(\delta_B^{1/2}\) is `kpBorelHalfModulus`.

## Proof

The span statement is proved by induction on membership in the span. The zero function has
zero Whittaker coefficient, and any constant serves. For a sum, the Whittaker coefficient is
additive on continuous functions left invariant under \(s\) (`borelWhittakerCoefficient_add`);
take the smaller of the two constants. For a scalar multiple, it is homogeneous
(`borelWhittakerCoefficient_smul`); keep the constant.

For the isotypic statement, let \(S\) be the set of all \(T x\) with \(T\) an equivariant map
into \(W'\). It consists of continuous functions left invariant under \(s\), because \(W'\)
does. By the definition of isotypy, \(W'\) lies in the supremum of the ranges of these maps,
which lies in the span of \(S\). The span statement applies.

For the last statement, index by the pairs \((z,t)\) with \(t^m\) the torus coordinates of
\(z\). Take \(g_{(z,t)}=j(z)\) and \(\kappa_{(z,t)}=\omega(z)\,\delta_B^{1/2}(z)\). Let
\(R(h)\) say that the projection of \(h\) is diagonal, and take the weight
\(\max(N_v(h),N_v(h\,j(z)))\). For each equivariant \(T\) into \(W'\) and each \(x\),
`exists_pos_borelWhittakerCoefficient_mul_powerCenter` gives a constant for \(T x\). The
continuity and invariance of \(T x\) it needs come from \(W'\). The isotypic statement then
gives one constant for \(\varphi\).
