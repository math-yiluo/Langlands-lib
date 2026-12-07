# Unit matching at unramified finite places in the global coordinates

Henniart–Herb, *Automorphic Induction for GL(n) (over Local Nonarchimedean
Fields)*, §7.8 (printed pp. 169–171), use the fundamental lemma at the
finite places \(v\) of \(F\) unramified in the cyclic extension \(E/F\):
the unit of the Hecke algebra of \(G_v = \mathrm{GL}(md, F_v)\) matches the
unit of the Hecke algebra of \(H_v = \mathrm{GL}(m, E_v)\), also at places
where \(E_v = F_v \otimes_F E\) is a product of fields. This module states
that conclusion in the global coordinates of the Library's cyclic induction
trace comparison: the completion \(K_v\) (`placeCompletion K (.inr v)`),
the algebra \(K_v \otimes_K L\) (`LocalBaseChangeAlgebra K L (.inr v)`),
the restriction embedding along the basis \(1 \otimes b\), the local
character `cyclicInductionPlaceCharacter` and the local transfer factor
`cyclicInductionPlaceFactor` (module
`Langlands.BaseChange.CyclicInductionAlgebraFactorProduct`), and the unit
sets `glUnitSet` and `localUnitSet` (module
`Langlands.TraceFormula.CyclicInductionUniformTraceComparison`). It
derives this from `CyclicInductionPadicCompositeUnitMatchingStatement`
(module `Langlands.BaseChange.CyclicInductionPadicCompositeUnitMatching`),
the same matching for finite extensions of \(\mathbb Q_\ell\) with their
canonical topologies. The module does not prove the fundamental lemma
`CyclicInductionFundamentalLemmaStatement`: it is a premise of the
statement.

## Auxiliary results

For a finite extension \(F\) of \(\mathbb Q_\ell\) (a `PadicField`) with
its canonical topology and valuation (the local instances
`heckeFieldTopology`, `heckeFieldValuativeRel`, `heckeFieldLocalField`):

- `padicField_residueNormalizedAbsoluteValue_le_one_iff`: the
  residue-normalized absolute value of \(x\) is at most one exactly when
  the canonical norm `F.canonicalNorm x` is.
- `padicField_residueNormalizedAbsoluteValue_toMonoidHom`: the
  residue-normalized absolute value is the function
  `F.canonicalTopologicalData.normalizedAbs`.
- `padicField_integer_eq`: a subring of \(F\) whose elements are exactly
  those of canonical norm at most one is the valuation ring.
- `padicField_residueNormalizedAbsoluteValue_eq_one`: if \(x\) and \(y\)
  have canonical norm at most one and \(xy = 1\), then \(|x| = 1\).

`areWeightedTransferMatching_padicCompositeUnit_of_topology_eq` is the
theorem `areWeightedTransferMatching_padicCompositeUnit` with three changes
in its hypotheses. The topology on \(P\) is any topology equal to the
canonical one. The measurable structure on
\(\mathrm{GL}_{m(p+1)q}(P)\) is any Borel structure. The integrality
conditions are stated with the canonical norms and an arbitrary subring
\(O_P\) of \(P\) cut out by them. The absolute value in the transfer factor
is any function equal to the normalized absolute value of \(P\), and the
unit condition on \(e_0\) is replaced by \(e_0, e_1 \in O_E\) with
\(e_0 e_1 = 1\). The proof substitutes the canonical topology and the Borel
structure and reduces the hypotheses to those of
`areWeightedTransferMatching_padicCompositeUnit` with the auxiliary
results above.

For a finite place \(v\) of a number field \(K\) and a finite place \(w\)
of \(L\) above \(v\):

- `towerPadicField_canonicalNorm_le_one_iff`: in the \(\ell\)-adic model
  `towerPadicField v w` of \(L_w\), the canonical norm of \(z\) is at most
  one exactly when \(z \in \mathcal O_w\).
- `cyclicInductionPlaceAbs_eq_normalizedAbs`: the absolute value
  \(\lVert x \rVert\) of \(K_v\) used by `cyclicInductionPlaceFactor` is
  the normalized absolute value of the \(\ell\)-adic model
  `CompletionPadic.padicField v`. Both equal
  \(N(v)^{-\mathrm{ord}_v(x)}\).

## Main theorem

`areWeightedTransferMatching_unramifiedPlaceUnit` takes
`CyclicInductionFundamentalLemmaStatement` and the following data:

- a cyclic extension of number fields \(L/K\) of degree \(l\) with
  generator \(\sigma\) (`IsCyclicAlgebra σ l`), and a \(K\)-basis \(b\) of
  \(L\);
- a unitary Hecke character \(\chi\) of \(K\) whose kernel is exactly
  the image of the idele-class norm from \(L\) (`χ.HasNormKernel L`:
  \(\chi(x) = 1\) if and only if \(x\) is the norm of an idele class of
  \(L\));
- \(e_0 \in L\), \(e_0 \neq 0\), with
  \(\sigma e_0 = (-1)^{m(l-1)} e_0\);
- a finite place \(v\) of \(K\) at which every place \(w\) of \(L\) above
  \(v\) has ramification index one, with \(m l\) smaller than the residue
  characteristic \(\ell\) of \(v\) (`CompletionPadic.residuePrime v`) and
  \(m > 0\);
- integrality at \(v\): \(y \in K_v \otimes_K L\) lies in
  `localIntegers K L v` exactly when all coordinates of \(y\) in the basis
  \(1 \otimes b\) lie in \(\mathcal O_v\), and \(1 \otimes e_0\) and
  \(1 \otimes e_0^{-1}\) lie in `localIntegers K L v`;
- Borel measurable structures and Haar measures \(\mu_G\) on
  \(\mathrm{GL}_{ml}(K_v)\) and \(\mu_H\) on
  \(\mathrm{GL}_m(K_v \otimes_K L)\) giving `glUnitSet K (m * l) (.inr v)`
  \(= \mathrm{GL}_{ml}(\mathcal O_v)\) and `localUnitSet K L m (.inr v)`
  (the invertible matrices over `localIntegers K L v` with inverse over
  `localIntegers K L v`) volume one.

It concludes that the indicators of these two subgroups match
(`AreWeightedTransferMatching`) for the restriction embedding along
\(1 \otimes b\), the weight \(\chi_v \circ \det\) and the transfer factor
`cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)`, with \(\mu_G\),
\(\mu_H\).

Proof.

1. `exists_localCyclicProductCoordinates` (module
   `Langlands.TraceFormula.LocalCyclicProductCoordinates`) gives a place
   \(w\) above \(v\), integers \(p, d\) with \(l = (p+1)d\), a generator
   \(\tau\) making \(L_w/K_v\) cyclic of degree \(d\), and a continuous
   isomorphism \(c : K_v \otimes_K L \cong L_w^{p+1}\) with continuous
   inverse, shifting the factors under the local Galois automorphism
   \(\sigma_v\) and acting by \(\tau\) on the last one, under which
   `localIntegers K L v` is the set of elements with all coordinates in
   \(\mathcal O_w\).
2. Take \(P\) = `CompletionPadic.padicField v` and
   \(Q\) = `towerPadicField v w`. Their canonical topologies are the
   completion topologies (`CompletionPadic.completion_topology_eq`,
   `tower_topology_eq`), so \(Q\) has the module topology over \(P\)
   (`isModuleTopology_adicCompletion`) and \(c\) is continuous for the
   canonical topology. Since \(w/v\) is unramified, \(P\) and \(Q\) have
   equal ramification indices (`ramificationIndex_eq_of_ramificationIdx_eq_one`).
3. The kernel of \(\chi_v\) is the norm group of \(L_w\)
   (`HeckeCharacter.finiteComponent_ker_eq_localNorm`).
4. `exists_basis_adicCompletionIntegers` (module
   `Langlands.Global.AdelicFunctoriality.CompletionIntegralBasis`) gives a
   \(K_v\)-basis \(b'\) of \(L_w\) characterizing \(\mathcal O_w\) by
   integral coordinates; it is reindexed by \(d = \dim_{K_v} L_w\).
5. \(\sigma_v(1 \otimes e_0) = (-1)^{m((p+1)d-1)} (1 \otimes e_0)\), and
   \((1 \otimes e_0)(1 \otimes e_0^{-1}) = 1\).
6. `areWeightedTransferMatching_padicCompositeUnit_of_topology_eq`, with
   the completion topology on \(K_v\), \(O_E\) = `localIntegers K L v`,
   \(O_P = \mathcal O_v\), the basis \(1 \otimes b\), the basis \(b'\),
   the absolute value `cyclicInductionPlaceAbs (.inr v)`
   (`cyclicInductionPlaceAbs_eq_normalizedAbs`) and the character
   \(\chi_v\), gives the matching. The transfer factor it produces is
   `cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)` by definition, since
   \(\sigma_v\) (`localGalois`) and `tensorFactorAut` agree.

## Statement

`CyclicInductionUnramifiedPlaceUnitMatchingStatement` (universe level `u`
of \(K\) and \(L\)) is the implication from
`CyclicInductionFundamentalLemmaStatement.{u, u}` to the conclusion of the
main theorem, for all the data above.
`cyclicInductionUnramifiedPlaceUnitMatching` proves it by
`areWeightedTransferMatching_unramifiedPlaceUnit`.
