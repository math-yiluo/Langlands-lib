# Prescribing the opposite coefficients of a principal triple

`Langlands.Endoscopy.Tempered.PrincipalLoweringStatement` is a calculation
for the comparison of the Whittaker orbit in AGIKMS, Appendix D.3
(proof of Lemma D.3.1) and the principal slice used to select rational
classes. It uses a split pinning of a connected reductive group over a
field of characteristic zero.

Write $X_a$ for its pinned simple root vectors. There exist strictly
positive integers $c_a$, invariant under the based automorphisms of the
root datum, satisfying

$$
\sum_a c_a a^\vee = \sum_{\alpha>0}\alpha^\vee.
$$

Given nonzero scalars $b_a$ and another pinning on the same based torus
with raising vectors $c_a b_a X_a$, its `Ngo.principalMinus` is

$$
\sum_a b_a^{-1}Y_a
$$

for any opposite simple root vectors $Y_a$ normalized by
$[X_a,Y_a]=d a^\vee(1)$, with the tangent taken in the ambient group.
For $b_a=\beta(X_a,Y_a)$ the displayed sum is the geometric vector in
Appendix D.3. The factor $c_a$ accounts for the middle element of the
principal triple. It is separate from the change of splitting by $b_a$
in the transfer factor calculation. The statement includes the empty
root system and makes no rationality assertion.
