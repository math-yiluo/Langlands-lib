# A principal triple from the sum of the positive coroots

The theorem `Langlands.Ngo.principalConstruction` proves
`Langlands.Ngo.PrincipalConstructionStatement`. For a split pinning \(p\),
write \(e_a\) for its simple root vectors and
\(e=\sum_{a\in\Delta}e_a\). Let \(\lambda=\sum_{\operatorname{ht}(b)>0} b^\vee\)
be `principalCocharacter p`, and write \(H=d\lambda(1)\) in the ambient Lie
algebra, using the pinned torus inclusion. We construct a lowering element
\(f\) of height \(-1\) with \([e,f]=H\). The hypothesis is that the root
system is empty or \(2\ne 0\) in the field.

## Heights and the toral entry

Evaluating a character on \(\lambda\) gives the sum of its pairings with
the positive coroots. Here positivity is tested by the height of the
corresponding root in the original base. `SplitExistence.posCorootSum_root`
gives the value two on each simple root. Applying this additive functional
to the integral expansion of an arbitrary root gives
\[
  \langle b,\lambda\rangle = 2\operatorname{ht}(b)
\]
by `RootPairing.Base.height_eq_sum`. This proves `pairing_principalCocharacter`.

Restricting the character equation of a weight vector to \(\lambda\) gives
the power character of exponent \(\langle\chi,\lambda\rangle\).
`Lie.lie_cocharacterLieVector_of_mem_weightSpace` then computes the action
of \(H\) by that integer in the field. For nonzero height \(n\), all the
root spaces in `principalGrade p n` therefore lie in the \(2n\)-eigenspace,
so their sum does too. At height zero, the tangent submodule of the torus
is the range of its tangent map. Its image has weight zero by commutativity.
This proves `lie_principalH_of_mem_principalGrade` without requiring distinct
heights to give distinct eigenvalues in the field.

The point \(\lambda(1+\varepsilon)\) witnesses toral membership of \(H\).
For each closed subgroup containing all commutators on all test schemes,
`IsRootDatumOf.coroot_mem_cocharactersLandingIn` puts every coroot in the
submodule of cocharacters landing in that subgroup. The sum \(\lambda\)
also lands there. Evaluating at \(1+\varepsilon\) and using the defining
intersection for `derivedSubgroup` gives \(H\in\operatorname{Lie}(G_{\rm der})\).

## The opposite vectors

Each coroot is in the integral span of the simple coroots. Summing and
using `Submodule.mem_span_range_iff_exists_fun` gives coefficients
\(c_a\in\mathbb Z\) with \(\sum_{a\in\Delta} c_a a^\vee=\lambda\).
The map from cocharacters to the ambient Lie algebra obtained by evaluating
at \(1+\varepsilon\) is additive, since addition of cocharacters multiplies
their values and multiplication of identity-kernel points is tangent addition.
Thus the same coefficients express \(H\) in terms of the simple coroot tangents.

For each \(a\in\Delta\), its existence rules out the empty root system, so
\(2\ne 0\). The theorem `principalRootBracket` in
`Langlands.Ngo.PrincipalRootBracketProof` supplies
\(y_a\) of weight \(-a\) with \([e_a,y_a]=d a^\vee(1)\). Set
\(f=\sum_{a\in\Delta} c_a y_a\). For \(b\ne a\), `Lie.lie_mem_weightSpace_add`
puts \([e_b,y_a]\) in weight \(b-a\). That character is nonzero by injectivity
of the root map, and `RootPairing.Base.sub_notMem_range_root` excludes it
from the root set. Its weight space is therefore zero. Summing the surviving
terms gives
\[
  [e,f]=\sum_{a\in\Delta}c_a[e_a,y_a]=H.
\]
Simple roots have height one and their negatives have height minus one.
The grade calculation gives \([H,e]=2e\) and \([H,f]=-2f\). With no roots
the sum defining \(f\) is empty, hence zero even in characteristic two.

## Relation to Ngô

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1 p. 8 and §1.2 p. 9,
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`,
defines height by the sum of the simple root coefficients and describes the
triple with pinned raising element and toral derived entry. Ngô assumes
characteristic zero or \(p>2h\) and invokes Jacobson–Morozov for existence.
The calculation here treats existence directly under the hypotheses of
`PrincipalConstructionStatement`. Uniqueness, complete reducibility and the
Kostant section are separate questions.
