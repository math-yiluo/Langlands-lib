# Gluing operators on the two components

For normalized induction in AGIKMS (arXiv:2410.13504v3, §§1.2–1.3,
§1.7 and Appendix A.6), the two restrictions of a full section satisfy
the image condition of `ArchimedeanComponents`. This module derives an
operator construction from that condition. It uses the convention
$F_b(h)=F(\epsilon^b i(h))$ with $b=0,1$.

For a linear map $T:W\to Y$ on subgroup sections, `Compatible` means that
$(T F_0,T F_1)$ lies in the target image for every full source section $F$.
This holds automatically for an unconstrained target. Under this hypothesis
`diagonal` glues the pair using the inverse restriction equivalence.
Restricting back yields $T F_b$ on each chart. Applying this equality twice
and using injectivity of restriction proves preservation of composition,
scalar multiples and identities, hence also the corresponding operator relations.

If $T$ intertwines translations by the subgroup, the glued map intertwines
translations by the full group. In the two charts the subgroup translations
act by subgroup translations and $\epsilon$ exchanges the charts. These
elements generate the group by the component decomposition. `lift` specializes
this argument to smooth normalized induction. Among full intertwiners its
first restriction formula determines it uniquely, since applying that formula
to the translate by $\epsilon$ determines the second restriction as well.

`liftOuter` first applies $L(\epsilon)$ of `ArchimedeanOuter` and then
`lift` with the transported inducing data. Its restriction in chart $b$ is
$T(F_{1-b}\circ\operatorname{Ad}(\epsilon))$. The compatibility assumption
here concerns the source after transport. The construction is algebraic and
does not assume any convergence or continuation of an integral.
