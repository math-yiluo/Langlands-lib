# Scaling the root generators of a Steinberg presentation by characters

The module `Langlands.Covering.BrylinskiDeligne.SteinbergCharacterAction`
lets functions \(\chi\) from the root indices to \(F^\times\) act on the
abstract Steinberg group and on its torus-defect quotient by
\(x_\alpha(t)\mapsto x_\alpha(\chi(\alpha)t)\), for the Library's abstract
presentation data `SteinbergPresentationData` over an arbitrary field \(F\).
It imports the modules `Langlands.Covering.BrylinskiDeligne.SteinbergPresentation`,
`Langlands.Covering.BrylinskiDeligne.SteinbergRankOneCentralityProof` (for the
lemma `SteinbergPresentationData.weylWord_neg_of_additive`) and
`Langlands.GroupTheory.UniversalCentralExtension`. All declarations are in
the namespace `Langlands.Covering.BrylinskiDeligne`. No hypothesis is placed
on the characteristic or the size of \(F\), and every result holds in both
rank branches of the presentation data.

## Sources

- Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
  `steinberg-2016-lectures-chevalley-groups` (PDF SHA-256
  `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`).
  Chapter 3, Lemma 20(c), printed p. 23 (PDF p. 36), is the relation (R8):
  \(h_\alpha(t)x_\beta(u)h_\alpha(t)^{-1}=x_\beta(t^{\langle\beta,\alpha\rangle}u)\).
  Conjugation by an element of the diagonal subgroup thus multiplies the
  parameter of each root generator by the value of the root at that element;
  this is the model for the action defined here. Chapter 7, property (ix),
  printed p. 49 (PDF p. 62), states that a universal central extension
  \((\pi,E)\) of \(G\) completes every square over a homomorphism
  \(\rho\colon G\to G'\) and a central extension of \(G'\) uniquely; with
  \(G'=G\) and \(\rho\) an automorphism this is the lift of automorphisms
  used below.
- H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes
  semi-simples déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), 1–62,
  registered as `matsumoto-1969-sous-groupes-arithmetiques` (PDF SHA-256
  `4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`).
  In §5, printed pp. 31–32 (PDF pp. 32–33), Matsumoto examines how the
  algebraic automorphisms of the split group act on \(H^2(G_k,A)\). On
  printed p. 32 (PDF p. 33) he notes that for every family \((r_\alpha)\) of
  elements of \(k^\times\) indexed by the simple roots there is an
  automorphism \(\sigma\) that fixes the elements of the torus and sends
  \(x_\alpha(u)\) to \(x_\alpha(r_\alpha u)\) for each simple root. On the same
  page, for an automorphism with \(x_\alpha(u)\mapsto x_\alpha(ru)\) and
  \(x_{-\alpha}(u)\mapsto x_{-\alpha}(r^{-1}u)\), he computes in a central
  extension that the scaled root elements have Weyl elements
  \(w'_\alpha(t)=w_\alpha(rt)\) and torus elements
  \(h'_\alpha(t)=w'_\alpha(t)w'_\alpha(-1)=h_\alpha(rt)h_\alpha(r)^{-1}\). The
  lemmas `weylWord_scaleFamily` and `torusWord_scaleFamily` below are these
  two computations for an arbitrary family satisfying the relations.

The page numbers were checked against the registered PDFs.

## Compatible functions

The Library's `SteinbergPresentationData` on root indices `ι` has an
opposite map \(\alpha\mapsto-\alpha\), a rank branch, and, for
\(\beta\ne-\alpha\), an ordered list `commutatorTerms α β h` of terms
\(\gamma\) with positive exponents \(i,j\) (the root \(i\alpha+j\beta\) for data
from a root system) and an integer coefficient.

`SteinbergPresentationData.rootCharacters D F` is the subgroup of the
pointwise group `ι → Fˣ` of the functions \(\chi\) with

- \(\chi(-\alpha)=\chi(\alpha)^{-1}\) for every \(\alpha\), and
- in the rank branch at least two, \(\chi(\gamma)=\chi(\alpha)^i\chi(\beta)^j\)
  for every term \(\gamma\) with exponents \(i,j\) of the list for
  \(\alpha,\beta\) with \(\beta\ne-\alpha\).

The second condition is imposed only in the rank branch at least two
because only that branch of the presentation contains the commutator
relations (B), \([x_\alpha(t),x_\beta(u)]=\prod_\gamma x_\gamma(c\,t^iu^j)\), and
the condition makes the scalars of the two sides of (B) for the scaled
family match term by term. In the rank-one branch the presentation consists of root
additivity (A) and the relation (B′)
\(w_\alpha(a)x_\alpha(u)w_\alpha(-a)=x_{-\alpha}(-a^{-2}u)\), which involve only
\(\alpha\) and \(-\alpha\); the first condition alone makes scaling preserve
them, and the commutator lists of the data play no role. Since the data
are abstract, the condition is stated for the supplied terms, not for
roots. The lemmas `rootCharacters_opposite` and
`rootCharacters_commutatorTerm` unpack membership.

For data coming from a root system, the value \(\chi(\alpha)=\alpha(t)\) of the
roots at a point \(t\) of a split maximal torus satisfies both conditions,
because \(-\alpha\) and \(i\alpha+j\beta\) are computed in the character group.
The module records this in an abstract form and constructs no root
labelling for a particular root datum. `IsRootLabelling D r` says that a
map \(r\) from `ι` to an additive commutative group \(X\) sends the opposite
index to the negative and, in the rank branch at least two, each term
\(\gamma\) with exponents \(i,j\) of \((\alpha,\beta)\) to
\(i\,r(\alpha)+j\,r(\beta)\). For such \(r\) and an additive homomorphism
`t : X →+ Additive Fˣ` (for a split torus with character lattice \(X\), a
point of the torus), `labelledCharacter_mem` proves that
\(\alpha\mapsto t(r(\alpha))\) is a compatible function, and
`labelledCharacter` packages it as an element of `rootCharacters D F`
(`labelledCharacter_apply`). By `labelledCharacter_add`, the sum of two
homomorphisms gives the product of the two functions.

## Scaling preserves the relations

`scaleFamily χ x` is the family \(\alpha,t\mapsto x_\alpha(\chi(\alpha)t)\) for a
family \(x\) in any group; `scaleFamily_one` shows that \(\chi=1\) leaves \(x\)
unchanged and `scaleFamily_mul` that scaling by \(\chi\psi\) is scaling by
\(\chi\) followed by scaling the result by \(\psi\).
`SteinbergCommTerm.parameter_mul` is the identity
\(c\,(at)^i(bu)^j=a^ib^j\cdot c\,t^iu^j\) for the parameter of a commutator
term.

For a compatible \(\chi\), `weylWord_scaleFamily` shows that the Weyl word
\(w_\alpha(a)=x_\alpha(a)x_{-\alpha}(-a^{-1})x_\alpha(a)\) of the scaled family is
the Weyl word of \(x\) at \(\chi(\alpha)a\), using \(\chi(-\alpha)=\chi(\alpha)^{-1}\).
For a family satisfying (A), `weylWord_mul_weylWord_neg_eq_torusWord` gives
\(w_\alpha(b)w_\alpha(-c)=h_\alpha(b)h_\alpha(c)^{-1}\), where the Library's torus
word is \(h_\alpha(a)=w_\alpha(a)w_\alpha(-1)\); its proof uses
\(w_\alpha(-c)=w_\alpha(c)^{-1}\) (`SteinbergPresentationData.weylWord_neg_of_additive`).

`satisfiesSteinbergRelations_scaleFamily` proves that scaling a family that
satisfies the Steinberg relations of `D` gives a family that satisfies them.

- (A) is linear in the parameter.
- In rank one, (B′) for the scaled family at \(a\) and \(u\) is (B′) for \(x\) at
  \(\chi(\alpha)a\) and \(\chi(\alpha)u\). Its right side
  \(x_{-\alpha}(-(\chi(\alpha)a)^{-2}\chi(\alpha)u)\) equals the scaled right side
  \(x_{-\alpha}(\chi(-\alpha)\cdot(-a^{-2}u))\) because
  \(\chi(-\alpha)=\chi(\alpha)^{-1}\).
- In the rank branch at least two, the commutator
  \([x_\alpha(\chi(\alpha)t),x_\beta(\chi(\beta)u)]\) is the product of the
  \(x_\gamma(c\,(\chi(\alpha)t)^i(\chi(\beta)u)^j)\), and term by term
  \(\chi(\alpha)^i\chi(\beta)^j=\chi(\gamma)\).

For a family satisfying the Steinberg relations, `torusWord_scaleFamily`
computes the torus words of the scaled family:
\(h_\alpha(a)\mapsto h_\alpha(\chi(\alpha)a)\,h_\alpha(\chi(\alpha))^{-1}\). If
the family also satisfies (C), \(h_\alpha(a)h_\alpha(b)=h_\alpha(ab)\), then
`torusWord_scaleFamily_of_torus` shows that the scaled torus words are the
original ones, and `satisfiesTorusRelations_scaleFamily` follows.

## The actions

`SteinbergGroup.characterEndomorphism D χ` is the endomorphism of
`SteinbergGroup F D` obtained by evaluating the scaled root generators
(`SteinbergGroup.evaluate`); `characterEndomorphism_rootGenerator` gives
its value \(x_\alpha(t)\mapsto x_\alpha(\chi(\alpha)t)\). Uniqueness on
generators (`SteinbergGroup.hom_ext`) gives `characterEndomorphism_one` and
`characterEndomorphism_mul`, so \(\chi^{-1}\) gives the inverse
endomorphism. `SteinbergGroup.characterAction D` is the resulting group
homomorphism from `D.rootCharacters F` to `MulAut (SteinbergGroup F D)`.
Its values are recorded by `characterAction_apply`,
`characterAction_rootGenerator`, `characterAction_weylWord`
(\(w_\alpha(a)\mapsto w_\alpha(\chi(\alpha)a)\)) and `characterAction_torusWord`
(\(h_\alpha(a)\mapsto h_\alpha(\chi(\alpha)a)h_\alpha(\chi(\alpha))^{-1}\)).

`TorusDefectQuotient.characterEndomorphism`, `characterAction` and their
lemmas give the same construction for the quotient by (C), using
`TorusDefectQuotient.evaluate` and `TorusDefectQuotient.hom_ext`. Its values
are `TorusDefectQuotient.characterAction_rootGenerator`,
`TorusDefectQuotient.characterAction_weylWord`
(\(w_\alpha(a)\mapsto w_\alpha(\chi(\alpha)a)\)) and
`TorusDefectQuotient.characterAction_torusWord`, which shows that every
torus word is fixed. `SteinbergGroup.toTorusDefectQuotient_characterAction`
shows that the quotient map from the Steinberg group intertwines the two
actions.

## Comparison with automorphism lifts

`SteinbergGroup.characterAction_eq_liftAut` concerns a homomorphism
`p : SteinbergGroup F D →* G` that is a universal central extension for
competing groups in the universe of the Steinberg group
(`IsUniversalCentralExtension.{max u v} p`, where `ι : Type u` and
`F : Type v`), an automorphism \(\sigma\) of \(G\), and a compatible \(\chi\)
with \(\sigma(p(x_\alpha(t)))=p(x_\alpha(\chi(\alpha)t))\) for all \(\alpha\) and
\(t\). It proves that the action of \(\chi\) equals `hp.liftAut σ`, the
unique automorphism of the Steinberg group over \(\sigma\) from the Library
module `Langlands.GroupTheory.UniversalCentralExtension` (Steinberg's
property (ix) with \(G'=G\) and \(\rho=\sigma\)). The proof checks that
\(p\circ\chi\) and \(\sigma\circ p\) agree on the root generators
(`SteinbergGroup.hom_ext`) and applies the uniqueness
`IsUniversalCentralExtension.liftAut_unique`.

The theorem holds for every \(p\) and \(\sigma\) satisfying these hypotheses;
the module contains no statement about Chevalley groups, about a
projection from the Steinberg group to the points of a group, or about the
universality of such a projection. The intended instance is the one
suggested by Steinberg's relation (R8): \(G\) the group of points of a split
group, \(\sigma\) conjugation by a point \(t\) of the split maximal torus and
\(\chi(\alpha)=\alpha(t)\).
