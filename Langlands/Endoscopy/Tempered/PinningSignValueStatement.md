# Recovering the first factor for the original pinning

`Langlands.Endoscopy.Tempered.PinningSignValueStatement` isolates the change of splitting in the proof of AGIKMS, Appendix D, Lemma D.3.1 (pp. 186–187). It is a derived statement about the first factor alone.

Work over a nonarchimedean local field with a separable closure of characteristic zero. Take the maximal torus and simply connected cover in `a`, a rational splitting `d` of that cover, and root scalars `b` invariant under the Weyl group and equivariant under Galois. Use `b` on the simple root vectors to obtain the pinning in `q`. Assume a connected reductive group, a Galois-compatible root datum `P` of the torus, and χ-data. Write `R` for the roots. The character `sT` is trivial on a coroot exactly when its root belongs to `RH`.

Given a value `v` of Δ_I for `q`, `A` and `sT`, there is a function `B` on the simply connected torus's character lattice taking the value `b j` at the transport of root `j` by every conjugating isomorphism. There is a sign ε equal in ℂ to

\[
\prod_{O\text{ symmetric in }\Gamma\backslash (R\setminus R_H)}
  \chi_{\alpha_O}\big(B(\alpha_O|_{T_{\rm sc}})\big),
\]

where the representative is `O.out` and restriction denotes pullback along the cover. There is a value `u` of Δ_I for `d`, the same `A` and the same `sT`, with `u = v ε` in ℂ. Rationality of `q` and the conditions on `A` are part of the given first-factor value. No transported function or modified a-data need to be supplied.
