# Orbital coordinates for the independent outer averages

`ProjectedOrbitsStatement` gives a local criterion for the two orbital identities of `TablePlace.ProjectedAt` with multiplier one. It is a derived step for using the connected comparison of AGIKMS Appendix D.2 with an ordered product as target. The criterion concerns the compatible tests for the weak identities in Arthur §6.4 and Mok §7.4. The row conditions below are explicit additional hypotheses of this formulation.

## The charts and test spaces

Fix a packet-table place $P$ and a simultaneous place $D$ at an index $k$. Write $T$ for the transfer there. Identify the source group with $P.H$ by $e$, and the target group with the ordered subgroup by $\delta$. Use a second chart $\beta$ from the connected product $H\times J$ to the same subgroup. The changes of variable $e$ and $\beta^{-1}\delta$ carry the Haar measures to $P.\mathrm{haar}$ and $\nu$. The source model satisfies `OnOccurrences` in the chart $e$.

The source involution $C=P.c$ preserves the measure, and every imposed outer action in the source chart sends each point either to itself or to its image by $C$. Assume that every smooth compactly supported test invariant under the imposed actions is realized. The target realizes all Schwartz–Bruhat tests. Its distribution on them equals `productForm` after extension from the ordered subgroup using $\delta$.

## The orbital lists

For each regular index $\gamma$ take weighted lists $A_\gamma$ on the source and $B_\gamma$ on $H\times J$ defined on all smooth compactly supported tests. They are related to the given transfer and stable lists by `Orbits.Coordinates` for the changes of variable above. Such coordinates identify the weighted rational classes up to conjugation, with compatible centralizer measures. Write $A_\gamma(f)$ and $B_\gamma(s)$ for the raw orbital sums.

* For a packet-table match between the extension of $f$ and a pair $p$, assume $A_\gamma(f)=B_\gamma(t_p)$ at every regular index. Here $t_p(x)$ is the product test restricted along $\beta$. Each $A_\gamma$ is carried by $C^{-1}$ to some $A_{\gamma'}$ in orbital coordinates with $B_{\gamma'}(t_p)=B_\gamma(t_p)$ for all $p$.
* For every connected match $(f,s)$ assume $A_\gamma(f)=B_\gamma(s)$ at all regular indices. For the two independent target automorphisms $b_1=c\times 1$ and $b_2=1\times d$, choose source automorphisms $(a_1,a_2)$ from $(C,C),(C,1),(1,C)$. Require `CovariantOrbits` for each pair $(a_i,b_i)$. Both inverse automorphisms preserve the corresponding measures and carry the two lists at $\gamma$ to lists at a common $\gamma'$ in orbital coordinates. The new index may depend on the factor and on $\gamma$.

## Conclusion

A single source test map realizes the outer average under $e$ and satisfies `SourceAt`. With that map, `ProjectedAt` holds for the specified relation and multiplier one. Thus the transfer sum on the realized source equals the stable sum on the restricted target product in the pure case, and on the two successive target averages in the connected case. This criterion leaves the construction of the lists and their covariance, the unaveraged transfer identities and the distribution in the chart as inputs.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, §6.4, pp. 330–333, (6.4.1–4) and Lemma 6.4.1, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Propositions 5.7.4 and 6.4.5 and §7.4, pp. 202–204, (7.4.4–9), Propositions 7.4.1 and 7.4.3 and Remark 7.4.2, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6 and Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
