# Proof of descent to the transfer image

The theorem `weightedQuotientLaws` proves `WeightedQuotientLaws` from the module `WeightedQuotientStatement`. That statement is the kernel argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.15, pp. 257–258, on the generators from I.5.7. Write $T$ for the transfer sum `leviTransferSum` and $S$ for the weighted sum `weightedFamilySum`. Write $G$ for the representative `endoscopicIntegral`.

`weightedFamilySum_single` evaluates $S$ on a tuple concentrated at one index: $S(\mathrm{single}_i\,\delta)=I_i(\delta)$, since every other term of the sum is zero.

## Kernel inclusion

The kernel of $S$ is a subspace, so by the spanning hypothesis it suffices to check each generator in `weightedRelations`. Each check uses `weightedFamilySum_single`.

* An irrelevant induction $\mathrm{single}_i\,\delta$ with $\delta\in N_i$ belongs to the kernel of $S$ by the assumed vanishing of $I_i$ on $N_i$.
* On the induction of $x\delta-\delta$ at a relevant placement, linearity and the common formula give $J_r(x\delta)-J_r(\delta)$. This is $0$ by invariance of $J_r$.
* On the difference of two placements of an invariant distribution, the formula gives $J_r(\delta)-J_r(\delta)=0$. This cancellation also works when the two target indices are equal and uses no invariance.

This gives $\ker T\subseteq\ker S$.

## Evaluation formula

`endoscopicIntegral_transfer` derives $G(Td)=S(d)$ from the kernel inclusion. Let $s$ be the section of $T$ onto its range that is chosen in `endoscopicIntegral`. The difference $s(Td)-d$ lies in $\ker T$, so $S(s(Td))=S(d)$. The extension defining $G$ agrees with $S\circ s$ on the range, so $G(Td)=S(s(Td))=S(d)$.

## The remaining conclusions

If $Td=Td'$, then $S(d)=G(Td)=G(Td')=S(d')$, so two lifts give the same sum. Let $G'$ be a linear map with $G'(Td)=S(d)$ for every $d$. Then for $\gamma=Td$ in the range of $T$, $G'(\gamma)=S(d)=G(\gamma)$.
