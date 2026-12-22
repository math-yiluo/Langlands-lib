# From weighted discrete traces to a sum of characters

Arthur, *The Endoscopic Classification of Representations*, pp. 151–153, passes from (3.4.13) to (3.4.14) and applies the vanishing assertion of Proposition 3.5.1. Compare Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, pp. 97–98, (4.3.25) and Lemma 4.3.6. `HeckeWeightsStatement` gives the character expansion and its consequence for the discrete spectrum, conditional on the trace and character results and the indicated finiteness and isolation hypotheses.

`HeckeSystem.SimpleFamily` supplies the elliptic data, local symmetries and the subset of simple data for a given system \(B\) on the ambient group. It specifies a positive real weight realizing \(B.\mathrm{iota}\) at each simple datum. The identification of the subset and the values of these coefficients belong to the endoscopic input. Each simple `stage` uses precisely the corresponding group, transfer and stable classes from the ambient sum. This keeps distinct embeddings as separate indices even if they use the same group.

At a radius \(t\) and a class \(c\) the index set is the dependent sum of the ordinary isotypic fibres over simple data. For a compatible family \(Y\), `traced` at \(e\) is zero outside the simple subset. On that subset it is the trace on the full selected discrete space, evaluated on \(Y_e\) and multiplied by the endoscopic weight. By `HeckeMultiplicityStatement`, trace class of these compressions on all tests gives a choice of integrated irreducible models for all indices. In any such choice `expansion` assigns to the index \((e,b)\) the coefficient

\[
  \widetilde\iota(N,e)\,m_e(b),
\]

where \(m_e(b)\) is the `finrank` of the multiplicity space of an actual copy in the canonical regular action.

The statement identifies the inner character sum at **each** datum with `traced`, using the unconditional trace expansion. The finiteness assumption `Bounded` concerns the contributing copies on each fixed Hecke bound at one datum. It yields the family bound since only finitely many coordinates are allowed in a family bound. `FiniteMultiplicity` separately implies strict positivity at every index.

Under these two finiteness hypotheses, suppose that the leading rows of `HeckePositiveStatement` isolate all terms and that the sum of `traced` over the data is zero on every compatible family. The nonnegative character argument then forces every coefficient to vanish. Strict positivity excludes any index. Thus each selected isotypic fibre is empty, and the discrete compression trace vanishes even on the full Hecke space. The vanishing identity and the local construction of the isolating tests are separate inputs.
