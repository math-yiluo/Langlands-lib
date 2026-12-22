# The function χ of a parabolic over the common flat

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, proof of
Proposition 6.9, formula (17) and p. 1809, evaluates the factor of a face on a
cell through a function \(\chi\). For a parabolic \(Q = LU\) of \(G\), a
compact open subgroup \(K\) of \(G(F)\), a point \(m \in G(F)\) and a
function \(u\) of the heights of \(Q\), the function is
\[
\chi(H') = \sum_{H} \operatorname{mes}\{x \in K : H_Q(mx) = H\}\,
\operatorname{mes}(K)^{-1}\, u(H - H'),
\]
where \(H'\) is a height of the centralizer parabolic \(Q'\), transported to
\(L\). In the source the weights are the function \(\bar\mu_{Q,n,v}(H) =
\int_{G_{d,v}} 1_{H,Q}(n_F x)\,dx\) defined after Corollary 4.6 (pp.
1782–1783), without the factor \(\operatorname{mes}(K)^{-1}\). In the
Library that factor is kept apart (`FacePair.offsetFactor_eq_offsetCharacter`
of the module `WeightFaceFactor`), so the weights here are normalized.
Corollary 4.6 gives one function for every field with corresponding data,
so the law of \(H_Q(mx)\) for \(x \in K\) is the same over two local fields.
Hence \(\chi\) is the same function over both fields once the heights of the
two fields are read in one common space.

In the Library, \(\chi\) is `ParabolicPair.heightCharacter` (module
`HeightDifferenceIntegral`). The law of the height is
`Facet.Inherited.Parabolic.mass` (module `FacetHeightLaw`). That law is a
function on the common Euclidean flat `t.flat e T`, and `HeightLawStatement`
compares it over two fields. This module connects the two.

## Notation

- `J : Y.Parabolic T q` is a rational parabolic \(Q = LU\) of the group
  `Y.C.G` of an inherited realization, with Levi roots `T` and roots `q`.
  `U : Y.At Z` is a position, and `U.compact.K` is its compact open subgroup.
- `J.L.eval t e : t.flat e T → (rationalCharacters J.L.G →+ ℝ)` is linear
  and bijective (field `J.height`). It identifies the common flat with the
  real heights of \(Q\).
- `J.mass U n H` is the normalized measure of the set of \(x \in K\) with
  `J.Q.height (n * x) = J.L.eval t e H`.

## Definition

`Facet.Inherited.Parabolic.massCharacter J U n w` is
\(\sum^{f}_{H \in \texttt{t.flat e T}} \texttt{J.mass U n H} \cdot w(H)\) for a
function `w` on the common flat with values in a real vector space. This is
the average of `w` against the law of the height of \(Q\) at \(nx\). The sum
is `finsum`.

## Theorems

- `heightCharacter_eq_massCharacter`. Let `E : ParabolicPair Y.base.model B₁
  ψ J.l j₁` be a parabolic pair whose parabolic of `Y.C.G` is the parabolic
  of `J` (`hQ : E.Q = J.Q`). Then
  `E.heightCharacter U.compact.K n u H'` equals
  `J.massCharacter U n (fun H => u (J.L.eval t e H - H'.comp (characterRestrict E.levi)))`.
  The proof unfolds both sides and reindexes the `finsum` along the
  linear equivalence `LinearEquiv.ofBijective (J.L.eval t e) J.height`
  (`finsum_comp_equiv`).
- `massCharacter_eq_of_mass_eq`. If `J.mass U n H = J'.mass U' n' H` for
  every `H`, then `J.massCharacter U n w = J'.massCharacter U' n' w` for
  every `w`. Here `J'`, `U'` and `n'` lie over a second local field `F'`, with
  the same transport `t`, roots `T` and `q`, and residual datum `Z`.
- `massCharacter_eq_of_heightLaw`. This is the comparison of the two fields
  (Corollary 4.6 as it is used on p. 1809). It assumes:
  - `HeightLawStatement`;
  - the hypotheses of that statement: `WaldspurgerGood N (ringChar k)`,
    `Module.finrank ℤ D.X ≤ N`, `t.Invariant e`, the positions of `v₀` and
    `v`, and finiteness of one grade `t.grade v d`;
  - a position `v'`;
  - points `n` and `n'` that carry the bounds of `v` to those of `v'`
    (`Chart.CarriesBounds`);
  - that `n` and `n'` have the same valuation height `b ∈ t.flat e R`.

  Under these hypotheses, `J.massCharacter U n w = J'.massCharacter U' n' w`
  for every function `w` on the common flat. The proof is the last clause of
  `HeightLawStatement` followed by `massCharacter_eq_of_mass_eq`.

## Use

Together these theorems show that the function \(\chi\) of a face does not
depend on the field. The function \(\chi\) of an ambient parabolic
\(Q = Q_J\) is rewritten by `heightCharacter_eq_massCharacter` as an average
over the common flat. The average is then field-independent by
`massCharacter_eq_of_heightLaw`. This holds as long as the integrand `w`,
that is \(u\) composed with `J.L.eval t e` and shifted by the transported
centralizer height, is the same function on the common flat over both fields.
This module does not establish that last condition for the splitting function
of a face (`faceSplitting` with the coordinates of a `CentralizerChambers`
datum); it is a hypothesis of any application.

## Scope

- `HeightLawStatement` is a hypothesis; this module does not prove it.
- The parabolic pair `E` and the identification `E.Q = J.Q` are inputs.
  This holds by definition for a face pair built with Levi `J.L.G` and
  embedding `J.l`.
- The module does not compare the coordinates of the two fields.
