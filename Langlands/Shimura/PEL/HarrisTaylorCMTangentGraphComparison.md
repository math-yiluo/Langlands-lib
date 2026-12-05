# Graph coordinates for the actual Harris first-order fibres

Let \(\kappa\) be a field of characteristic zero over the CM field \(F\), with a
geometric point, and let \(Y\) be an object of the pointed small-level groupoid
of Harris and Taylor over \(\kappa\). For \(k\in\mathbb N\) let
\(R_k=\kappa\oplus\kappa^k\) be the split first-order test ring
(`TrivSqZeroExt κ (Fin k → κ)`), with square-zero ideal \(J_k\) and first
projection \(\varphi\colon R_k\to\kappa\). The module identifies the marked
normalized fibre over \(Y\) at \(R_k\) with the invariant, self-annihilating
lifts of the Hodge step on the constant reference, and then with a submodule
of graph parameters \(F^1\to\kappa^k\otimes_\kappa Q\).

The pointed reduction \(R_k\to\kappa\) is a surjection of local Artinian rings,
so it is surjective on pointed finite étale monodromy. The marked Hodge fibre
classification therefore applies. Its reference is the constant lift of the
polarized representative of \(Y\), whose reduction is compared with the
pullback of the residue object by the canonical isomorphism. The constant
polarized graph comparison then identifies these steps with graph parameters.

## Main declarations

- `PolarizedWeilLevel.constantPolarizedGraphs` is the codomain of
  `constantPolarizedHodgeGraphEquiv`: `polarizedGraphSubmodule` for
  `constantPolarizedCross` and the rational Hodge pullbacks
  `liftedHodgeRationalPullback` of the field action. It is written once for an
  arbitrary prerequisite bundle, so that the actual data below instantiate it
  with the same implicit arguments as the constant comparison.
- `PolarizedWeilLevel.constantPolarizedCoordinates` is
  `constantHodgeGraphEquiv` of the abelian scheme of a constant polarized field
  reference, written in the same way.
- `PolarizedWeilLevel.constantPolarizedHodgeGraphEquiv_val`: the polarized
  graph parameter of a step under `constantPolarizedHodgeGraphEquiv` is the
  graph coordinate of its underlying complemented lift. This holds by
  definition.
- `cmFieldLevelObject` is \(Y\) regarded as an object of the level groupoid
  over `Spec κ`, the base used in the marked Hodge fibre;
  `cmFieldRepresentative` is its polarized representative, with abelian scheme
  \(B_\kappa\). The remaining field data are taken on \(B_\kappa\):
  - \(U\) is an affine open cover of \(B_\kappa\) with finite index set;
  - \(\beta\) is an involution of the index set such that inversion of
    \(B_\kappa\) maps \(U_i\) into \(U_{\beta(i)}\), that is,
    \(U_i\subseteq\iota^{-1}(U_{\beta(i)})\) for the inversion \(\iota\);
  - the first Hodge step \(F^1\subseteq H^1_{\mathrm{dR}}(B_\kappa/\kappa)\),
    computed with \(U\), is finite-dimensional over \(\kappa\), and \(Q\) is a
    \(\kappa\)-submodule complementary to \(F^1\) in \(H^1_{\mathrm{dR}}\).
- The Poincaré tensor data at \(R_k\) are a dual family `dual` (for each
  abelian scheme over \(\operatorname{Spec}R_k\), a chosen dual with a cover)
  and a tensor family `tens : ArtinianPoincareTensorFamily P dual` for the
  prerequisite bundle `P` assembled from the standing hypotheses, which
  assigns to each abelian scheme and finite cover a tensor in
  \(H^1_{\mathrm{dR}}\otimes\) (cohomology of the dual). Its properties are
  separate hypotheses at the ideal \(J_k\), each quantified over all abelian
  schemes over \(\operatorname{Spec}R_k\) and their finite covers:
  - `tens.Perfect J_k`: if the reduction modulo \(J_k\) carries a
    polarization, contraction with the tensor is a linear isomorphism;
  - `tens.HodgeCompatible J_k`: under the same condition, contraction
    identifies the annihilator of the first Hodge step with the first Hodge
    step of the dual;
  - `tens.PolarizationSwap J_k`: under the same condition, the tensor pulled
    back along the reduced polarization on its second factor is negated by
    interchanging the factors;
  - `tens.MarkingCompatible J_k`: the tensor is preserved by simultaneous
    transport along a reduced marking and its dual marking;
  - `tens.DualEndomorphismCompatible J_k`: pullback by a reduced rational
    endomorphism on the first factor equals pullback by the dual endomorphism
    on the second factor.

  The theorem `artinianPoincareTensor` supplies a dual family and a tensor
  family with all of these properties.
- `cmFirstOrderMonodromy_surjective`: the map of pointed finite étale
  fundamental groups induced by \(\operatorname{Spec}\varphi\) between the
  pointed tests over \(R_k\) and \(\kappa\) is surjective. This is
  `specArtinianMonodromySurjectivity` for the surjection \(\varphi\).
- `cmMarkedFibreStepEquiv` is `markedCMHodgeEquiv` at these data. The ring is
  \(R_k\) with \(\varphi\) and its kernel \(J_k\). The residue presentation is
  `coefficientResidueSchemeIso κ k`, with `coefficientResidueSchemeIso_comp`.
  The reference \(B\) is the base change of \(B_\kappa\) along the constant
  section \(s\colon\operatorname{Spec}R_k\to\operatorname{Spec}\kappa\), with
  the scalar extension of \(U\) as its cover. Its dual witness is the
  successive pullback of the dual witness of the representative along \(s\)
  and `quotientBaseMap J_k`. The comparison \(j\) is `constantReductionIso`
  for the identity `coefficientQuotient_comp_constant`. The tensor family
  enters with its four hypotheses `tens.Perfect J_k`,
  `tens.HodgeCompatible J_k`, `tens.PolarizationSwap J_k` and
  `tens.MarkingCompatible J_k`, which realize the polarization criterion of
  the marked Hodge fibre. The monodromy hypothesis is
  `cmFirstOrderMonodromy_surjective`. The result is an equivalence from
  `MarkedClasses` of the reduction groupoid over \(Y\) to
  `PolarizedHodgeSteps` of the constant reference.
- `cmMarkedFibreGraphEquiv` composes this equivalence with
  `constantPolarizedHodgeGraphEquiv`, which receives the same cover data, the
  same tensor family and the same four hypotheses, and in addition
  `tens.DualEndomorphismCompatible J_k`. It is an equivalence
  `MarkedClasses ≃ constantPolarizedGraphs`.
- `cmFirstOrderHodgeMark` is `cmMarkedHodgeMark` at the same data: the
  rational marking of a marked lift \(X\), from the reduction of the abelian
  scheme of \(X\) modulo \(J_k\) to the reduction of \(B\).

## Computation lemmas

- `cmMarkedFibreGraphEquiv_val`: the graph parameter of a marked class \(x\)
  is `constantHodgeGraphEquiv` of \(B_\kappa\), applied to the underlying
  complemented lift of the step `cmMarkedFibreStepEquiv x`. Both sides agree by
  definition. The proof is `rfl` under a raised heartbeat limit, because
  unfolding the composite and the polarized restriction is expensive.
- `cmMarkedFibreStepEquiv_rep`: let \(X\) be a marked lift and \(C\) any finite
  affine cover of its abelian scheme. The underlying submodule of the step of
  the class of \(X\) is `markedHodgeF1` of the marking
  `cmFirstOrderHodgeMark X`, computed with \(C\) and the scalar extension of
  \(U\). This is the preimage of the Hodge step of \(X\) under the corrected
  rational de Rham pullback of the marking. It is `markedCMHodgeStep_rep`
  specialized to these data.

Together, the two lemmas compute the graph parameter of a class from any
representative and any finite affine cover of it.

## Sources

The specialization uses the moduli classes of Harris and Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties*, §III.1,
printed pp. 90–91 (PDF pp. 98–99), and the deformation criteria of Lan,
*Arithmetic compactifications of PEL-type Shimura varieties*, 14 March
2021 revision, Propositions 2.1.6.8 and 2.1.6.9 and Corollary 2.2.4.8,
printed pp. 136 and 157 (PDF pp. 164 and 185).
