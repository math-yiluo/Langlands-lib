# Comparing the characters of the relative quotient

`FactorChoice.sU_eq` proves uniqueness of the character in `IsSUElement` for two fixed ordinary Lie algebra diagrams, fixed factor choices and a fixed invariant quotient. The base is a nonarchimedean local field of characteristic zero with a separable closure. The ordinary context satisfies `CarriesRoots`.

## Endoscopic coordinates

`Diagram.Conjugations` collects the compatible conjugating isomorphisms from `IsSUElement` at one diagram. For such a pair $P=(e,f)$, where $e$ is on the quasi-split side and $f$ on the endoscopic side, `pinned` is the additive map
\[
 p_P(\nu)=\ell^{-1}(e^{-1}_*\,\mathrm{corootMap}(\nu)).
\]
This construction comes from solving the compatibility equation of `IsSUElement` for the pinned cocharacter. Transport through $f$ and the diagram's torus isomorphism sends $p_P(\nu)$ back to $\mathrm{corootMap}(\nu)$. For two diagrams with conjugations $P,Q$, a lift $\varphi$ of the comparison of the quasi-split tori therefore satisfies $p_Q(\varphi\nu)=p_P(\nu)$.

Suppose $n\ne 0$ and the values of $\nu$ on the $|n|$-th roots of unity are central in the simply connected cover. In `dvd_pinned`, `Rigid.coverPoints_scTorusPoints_mem_center` gives centrality after projection. Each pinned endoscopic root corresponds by `CarriesRoots` to a quasi-split root with the same pairing. Transport the latter root through $e$ using `IsRootDatumOf.torusTransport`. It takes value one on the projection of $\nu(\zeta)$ by `Rigid.rationalCharacterEval_root_eq_one_of_mem_center`. For a primitive $|n|$-th root $\zeta$, this says $n$ divides the pairing. The change from $P$ to $P'$ acts in endoscopic coordinates by the normalizer element given by $f'^{-1}f$. Hence `IsNormalizingPoint.exists_sub_eq_smul_of_dvd` gives
\[
 p_{P'}(\nu)-p_P(\nu)\in n Q_H^\vee,
\]
where $Q_H^\vee$ is the endoscopic coroot span.

## Comparing the saturations

Write $L,R$ for the two maps into the quotient. Suppose $n m=R_*\varphi\nu-L_*\nu$. Evaluation on $|n|$-th roots of unity puts the pair $(\nu(\zeta)^{-1},(\varphi\nu)(\zeta))$ in the kernel. Its antidiagonal description gives the centrality just used. Both lifts $\varphi,\psi$ are realized on points by conjugation in the cover, so their values on this torsion coincide. By `Rigid.exists_eq_zsmul_of_cocharacterEval_eq_one` their difference is $\psi\nu-\varphi\nu=n w$ in the right covering lattice, with the sign absorbed into $w$.

Apply the change-of-conjugation result on the left at $\nu$ and on the right at $\varphi\nu$, which have the same initial pinned coordinates. Subtracting gives $n p_{Q'}(w)\in n Q_H^\vee$. Cancel $n$ in the torsion-free lattice. By `FactorChoice.transport_eq` and `apply_corootSpan_eq_one` the right character is trivial on $\mathrm{corootMap}(w)$. Thus the character for $\psi$ takes the same value on $m$ as on $m+R_*w$, and this value is one by its own saturation condition. The characters now agree on the right lattice and are both trivial on the saturation for $\varphi$. `eq_of_isInvariantQuotient_of_saturation` gives equality.
