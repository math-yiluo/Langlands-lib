# Finite Cartan sums in the presence of a split center

Let \(L\) denote the full Levi subgroup of a parabolic pair \(P\), and let \(H\) be the subgroup in \({}^0G\) of a θ-stable Cartan. `CartanLeviFamily` packages a finite family satisfying `IsCartanLeviFamily`. Its compact elements \(k_j\) carry \(H\) into \(L\) by conjugation and represent exactly the cosets \(Lg\) carrying any given regular element of \(H\) into \(L\). The family can be empty.

`nonempty_cartanLeviFamily` constructs such a family for full real points, including groups with a nontrivial split center. This extends the construction in `exists_isCartanLeviFamily`. Choose a regular point \(x\) of \(H\) whose centralizer in \({}^0G\) is contained in \(H\). If \(t\) carries \(H\) into \(L\), then

\[
  txt^{-1}=m(gxg^{-1})m^{-1},\quad m\in L,
\]

implies that \(t^{-1}mg\) centralizes \(x\). Its norm-one projection therefore belongs to \(H\), while its split projection is central and belongs to \(L\). Conjugating both factors by \(t\) shows that \(gt^{-1}\in L\). The converse is immediate. This is `leviConjugate_iff_same_coset`. Start from the finite Levi classes for \(x\) and choose a compact element in the coset of each conjugator using Cartan decomposition. A conjugator taking any regular point into \(L\) takes all of \(H\) there, and its norm-one projection has the same conjugation action. Thus these compact elements give precisely the required representatives for every regular point.

`CartanLeviFamily.numerator` is the sum of `inducingCharacterTerm` on the conjugates by this family. At a regular point with centralizer contained in \(H\), the evaluations give exactly one element per Levi class. For a regular character of the coefficient, `numerator_eq` identifies the sum there with the induced density times the positive square root of the absolute Weyl discriminant. The centralizer condition holds almost everywhere on \(H\). Since the fixed finite sums are continuous on the open regular part, `numerator_eq_of_regular` proves independence of the family on that whole set. This last conclusion concerns the finite sums even where distinct cosets give conjugate evaluations.
