# A limit on a finite union of orbits

`OrbitalLimitStatement` is a derived criterion for computing the regular
part of an orbital limit. Its intended use is the comparison of regular
nilpotent integrals in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, Appendix D.3 and D.4. The model is the
reduction to tests near regular unipotent elements in the proof of Theorem
5.5.A in Langlands and Shelstad, *On the definition of transfer factors*,
§5.5. The criterion treats a sequence of distributions and leaves the local
regular calculation explicit.

Let a locally compact, sigma-compact nonarchimedean group act continuously
on a totally disconnected, locally compact Hausdorff space \(Y\). Use the
regular terms \(M_r\) and lower terms \(L_b\) of `CharacterGerm`. Both
families are finite. `FiniteCone` means a closed finite union \(N\) of
orbits with a choice, on each orbit, of an invariant distribution from these
families whose support equals the orbit closure. No cone structure is used.

`Concentrates` means that each \(R_n\) is invariant and that given any
compact \(K\) disjoint from \(N\), eventually \(R_n\) annihilates every
test vanishing off \(K\). Suppose a linear operator \(\sigma\) on tests
satisfies

\[
 R_{n+1}(f)=R_n(\sigma f),\qquad
 M_r(\sigma f)=M_r(f),\qquad L_b(\sigma f)=c_b L_b(f),\quad |c_b|<1.
\]

For each \(r\) suppose there is a test \(f_r\) with
\(M_s(f_r)=\delta_{sr}\) and \(R_n(f_r)\to\Delta_r\). Then for every
test \(f\),

\[
 R_n(f)\longrightarrow \sum_r\Delta_r M_r(f).
\]

The test \(f_r\) may have nonzero lower integrals. The intended shift
is square dilation with the regular homogeneity removed. Construction of
the concentrating sequence, homogeneity, and the values on the isolating
tests depend on the orbits in an application.
