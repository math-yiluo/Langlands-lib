# Identity and opposite grades of the support filtration

`StarSupportOutsideStatement` gives the two whole-Levi calculations used in the cuspidal specialization of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Theorem C.1.1, pp. 166–167. It applies even when the input on the general linear group is an arbitrary smooth representation.

Fix a table parabolic $P=MU$ with σ-compact ambient group. Assume `InductionTopology` and that every compact subset of $U$ is contained in a compact subgroup. Let $w$ represent an orbit in an ordered double coset filtration. Write $\delta$ for the Haar modulus of the conjugation action of $M$ on $U$. The hypothesis `TableLevi.Outside` requires a topological automorphism $c$ of $M$ given by $c(m)=w^{-1}mw$ and one of two conditions.

* The representative is the identity.
* The intersection $U\cap wPw^{-1}$ is trivial and $\delta(m)\delta(c(m))=1$ for all $m$.

The corresponding grade of `TableLevi.supportSeries` for $Y$ and $\tau$ is equivalent to the pullback of $Y\boxtimes\tau$ along $c$, in the specified Levi coordinates. The geometric conditions on $w$ and the identification of its action on the two factors are separate issues.
