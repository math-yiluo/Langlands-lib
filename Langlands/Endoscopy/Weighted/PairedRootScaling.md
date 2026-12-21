# Simultaneous scales of paired roots and coroots

For the paired Levi indices in C. Halleck-Dubé, *The weighted fundamental
lemma for non-split groups*, arXiv:2611.26750v1, §17, one needs the same
matching for root and coroot lines. This module derives it from
`Langlands.Ngo.Nonstandard.rootScaling` and `reflectionComparison`.

`PairedCut.index ψ` is a matching from the signed roots of the second datum
to those of the first. With $i$ matched to $j$ and $q>0$ such that
$\psi^*\beta_j=q\alpha_i$, `push_coroot` proves
$\psi_*\alpha_i^\vee=q\beta_j^\vee$. In particular no independent choice
of a matching of coroots is needed.

The proof clears a common denominator for a rational lattice vector using
localization. This extends the integral reflection formula to rational
characters and proves that testing against integral characters separates
rational cocharacters. Conjugacy of the reflections gives an equality of
multiples of $\alpha_i$ for each test character. After using the transpose
identity and cancelling this nonzero root, one obtains the evaluation of the
claimed coroot equality against that character.
