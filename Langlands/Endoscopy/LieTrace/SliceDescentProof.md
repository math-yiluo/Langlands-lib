# Proof of coset descent from a transverse slice

At complexity zero, take a compact neighborhood inside the vanishing region
and the empty exit set. In positive complexity choose a compact neighborhood
\(U\) where the patch can be reached. The part of \(d_1^{-1}gS\) outside the
interior of \(U\) is compact and lies in the open set of nonzero points of
lower complexity. Take a compact set \(K\) within this open set containing
that part in its interior. The tube lemma for addition gives a neighborhood
of zero whose translates of \(d_1^{-1}gS\) all lie in \(U\cup K\).

Use `CosetDescent.sum_refinement` at \(M\) for both \(E\) and \(gE\).
For \(d_{n+1}x\in U\), move \(x\) by a level symmetry to \(y\) with
\(d_{n+1}y\in S\). In the sum for \(v_E(y)\), every term is \(v_M(y)=v_M(x)\)
for large \(n\). Indeed, each of the finitely many shifts can be realized
modulo \(M\) by undoing the normalization in the translation hypothesis.

Now \(v_E(y)=v_{gE}(gy)\). For each representative \(b\) used to split this
last coset, the normalized center is
\[
 d_n(gy+b)=d_1^{-1}g(d_{n+1}y)+d_n b.
\]
The finitely many \(d_n b\) eventually lie in the neighborhood from the tube
lemma. Thus every term belongs to the desired span. The left sum has a
positive number of equal terms, so division over the complex numbers gives
the claim for \(v_M(x)\).
