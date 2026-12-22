# Scalar induction from matched Jacquet rows

This is a conditional assembly of the initial and recursive arguments of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.2–7.6,
pp. 122–136. The common choice of labels and the degree restriction are
internal to the table formulation.

`StarMatchedStepsStatement` starts with a local system and a group index
$G$. It assumes the packet and tempered inputs, the tempered pairing
bijections through degree $G.\mathrm{degree}$, the spectral comparison in
that range, the assigned Aubert and field data in `StarRowModels`, and an
identification of the label type with the Weil labels. It uses the
implications recorded in `StarMatchedLemmas`.

On the assignment restricted to that degree range, `StarBranchModels`
requires the following choices for each marked case with a surjective
Weil labeling and each compatible set of table and segment labels.

1. Choose Jacquet operators over the extension field of the marked case,
   with the actual multiplicity, power and restriction data of `StarTableData`.
2. Given a row matched to those operators and the assigned family, choose
   its parabolics. In the almost supercuspidal case give the negative and
   induction operators and `InitialBranchComparison` for the row's permutation.
   In the complementary case give the first derivative data and recursive
   models of `StarRecursiveModels`.

The conclusion is existence of `StarPacketSteps` on this restricted system,
including for original labelings that were only injective. It gives the
initial equation, derivative data and reductions for the three chain cases.
The spectral and representation comparisons, including the mixed lift, are
hypotheses of the assembly.
