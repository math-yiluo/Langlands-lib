# Stabilization of the regular elliptic term

`GaloisTransfer.regularStabilization` proves
[`RegularStabilizationStatement`](RegularStabilization.md), the unstarred
regular elliptic identity of Kottwitz (1986), §9.6, with both finite support
assertions. It allows arbitrary centralizer measures and includes the case
where the ambient group is a torus. The hypotheses on duality are
`GlobalTorusTateNakayamaStatement` and `TorusShaDualityStatement`.

The proof applies
[`regularStabilizationReduction`](RegularStabilizationReductionProof.md)
to five theorems.

1. [`regularInnerForm`](../RegularInnerFormProof.md) supplies simple
   connectedness of the derived group on the quasi-split side.
2. [`regularExpansion`](../RegularExpansionProof.md) gives the expansion of
   the regular term as $\tau_1(G)$ times the sum of the κ-orbital integrals.
   Its support bound gives finite support in the regular pair $p$.
3. [`endoscopicPairExistence`](EndoscopicPairExistenceProof.md) realizes
   each $p$ by an endoscopic triple and a class. The reduction transports
   this class to the representative chosen in the section $E$.
4. [`endoscopicPairCorrespondence`](EndoscopicPairCorrespondenceProof.md)
   gives uniqueness of that representative $i$ and counts the classes over
   $p$ there. Their number is $n_i=|\mathrm{Out}_i|$.
5. [`regularCoefficient`](RegularCoefficientProof.md) identifies the
   coefficient and the factor in the stable term. For a nonempty fibre,
   $n_i>0$ and $\tau_1(H_i)>0$, so
   $$n_i\,\iota(G,H_i)\,\tau_1(H_i)
      =n_i\frac{\tau_1(G)}{\tau_1(H_i)n_i}\tau_1(H_i)=\tau_1(G).$$

By regular transfer, each pair $(i,w)$ of a representative and a class
determines a unique $p$. Matching makes the stable orbital integral at
$(i,w)$ equal to the κ-orbital integral at $p$. Thus its support lies in
a finite union of finite fibres. Projecting to $i$ bounds the support of
`E.stableTerm S M t`. Summing over the fibres with the coefficient identity
above gives
$$m.\mathrm{regularTerm}(f)
  = \sum_i \iota(G,H_i)\, E.\mathrm{stableTerm}(S,M,t,i).$$
