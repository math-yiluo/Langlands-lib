# Linear parts and root depths for equivariant apartment maps

`MaximalUnramified.EquivariantApartmentLinearPartStatement` concerns two
building data over the maximal unramified field \(K\), a group homomorphism
\(c\colon G\to H\), a torus map \(f\colon S_G\to S_H\), and \(h\in H(K)\).
The torus map must agree with \(c\) after conjugation by \(h\). An equivariant
map of reduced buildings is given in the two apartments by an affine map
\(a\) followed by the action of \(h\). Then the linear part of \(a\),
precomposed with the quotient onto the source translation space, is the
real cocharacter map of \(f\) followed by the quotient onto the target
translation space.

The comparison isolates the linear-part identity used in the proof of
Kaletha and Prasad, Proposition 12.8.5, printed pp. 462–463
(PDF pp. 493–494). The root filtration shifts by Lemma 6.1.6, printed
p. 200 (PDF p. 231), with the strict filtration defined by the corrected
§1.6 of the authors' corrections of 1 November 2024, PDF pp. 21–22.
The linear-part identity holds for any supplied affine chart satisfying
the equivariance and the torus square; the root-depth comparisons below
need further hypotheses on the restriction of roots.

`IntegerValuationBuildingData.equivariantApartment_linear` first works over
a common integer-valued field with a unit \(\pi\) of order one. Evaluating
an integral cocharacter \(\nu\) at \(\pi\) gives a centralizer point acting
as translation by the class of \(-1\otimes\nu\). The torus square sends
this point to the conjugate by \(h\) of the point for \(f\circ\nu\).
Equivariance and injectivity of the apartment map identify the two
translations. The affine map's linear part therefore agrees with the
cocharacter map on these generators. Tensor product induction proves
equality on the real space. `MaximalUnramified.equivariantApartmentLinearPart`
uses the order-one element of the maximal unramified field.

`MaximalUnramified.rootForm_eq_of_apartment_linear` assumes the linear-part
identity and an upper relative root \(b\) whose restriction
\(b\circ f\) is a lower relative root. It evaluates the identity on the
upper root form, using the adjointness of character restriction and
cocharacter postcomposition: the root form of \(b\) at the image of a
translation vector equals the root form of the lower root \(b\circ f\) at
that vector.

`MaximalUnramified.exists_rootDepth_translate_to_zero` assumes the
linear-part identity and that every upper relative root restricts to a
lower relative root, the inclusion part of the restriction hypothesis of
Proposition 12.8.5. For a lower root \(\alpha\) and real depth \(r\), it
chooses a vector of \(\alpha\)-value \(-r\). At the translated point the
lower depth-zero subgroup equals the depth-\(r\) subgroup at the original
point. Every upper root \(b\) with restriction \(b\circ f = m\alpha\) for a
natural number \(m\) has value \(-mr\) on the image of the same vector,
since the restriction is a lower root and the root form of \(m\alpha\) is
\(m\) times that of \(\alpha\). Its depth-zero subgroup at the image point
therefore equals its original depth-\(mr\) subgroup. One translation
vector serves all such pairs \((b, m)\) at once. The equalities also hold
for strict depth zero and the corresponding strict depths.
