# Forms at a transfer datum

`WeilData ψ β β'` collects the local quadratic data in AGIKMS,
*Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, Appendix D.3, pp. 185–188, Lemmas D.3.1–2.
Its fields are the inputs to the comparison in `WeilTransferStatement`.

For one additive character and a pair of bilinear forms, the two
half-diagonal quadratic forms decompose over a common nonsingular toral
form $q_S$ and root-space forms $q,q'$. `RootRescaling` compares these
last forms with the canonical $Q,Q'$ with signs `common * extra` and
`common`. At a related pair of elements, `Δopp` is nonzero, and the
splitting comparisons impose

$$
\Delta_w=(\epsilon_T/\epsilon_{T'})\Delta_s,\qquad
\Delta_s=\mathrm{extra}\cdot\Delta_{\rm opp}.
$$

The epsilon factors here and below are evaluated at the given additive
character. `WeilData.Kottwitz` is the pair of identities used on p. 188,

$$
\gamma(Q)=\epsilon_S/\epsilon_T,\qquad
\gamma(Q')=\epsilon_S/\epsilon_{T'}.
$$

The same numerator reflects the identification of the two transferred
tori. The identities are explicit hypotheses on the Weil indices and the
supplied epsilon values. The definitions do not construct the root-space
decompositions or prove the local epsilon factor formulas.
