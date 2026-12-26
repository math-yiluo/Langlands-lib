# Proof: finitely many central translates of the unipotent set meet a compact set

`Langlands.Stabilization.Geometric.translateFiniteness` proves
[`TranslateFinitenessStatement`](TranslateFiniteness.md) for every number field
\(F\), global K-group \(G\), global centre \(C\), common central torus \(Z\),
finite set of places \(V\), tuple \(j\) of local component indices on \(V\) and
subset \(K\) of `G.ComponentPoints V j`. It uses the inputs of
[`TranslateFinitenessArith.lean`](TranslateFinitenessArith.md) and
[`TranslateFinitenessLocal.lean`](TranslateFinitenessLocal.md).

## Route

The sketch in the statement's page passes to the quotient \(D=Z_C/Z\) and uses
the discreteness of \(D(F)\) in \(D(\mathbb A_F)\). The Lean proof replaces the
adelic step by an argument with traces. It takes one representation \(\sigma\)
of a global component that kills \(Z\) and has kernel \(Z(F)\) on rational
points. Every trace of \(\sigma(yz)\) that occurs then lies in a finite subset
of \(F\), by compactness at \(V\), integrality at the finite places outside
\(V\) and an archimedean bound at the infinite places outside \(V\). The
matrices \(\sigma(z)\) commute and are semisimple, so these traces determine
them; finitely many matrices means finitely many classes modulo \(Z(F)\).

## Auxiliary lemmas in this module

- `trace_mul_unipotent`: if \(A\) commutes with \(U\) and \(U-1\) is nilpotent,
  then \(\operatorname{tr}(AU)=\operatorname{tr}A\), because \(A(U-1)\) is
  nilpotent and has trace zero.
- `continuous_rationalMatrix_component`: the matrix of a representation of a
  component is continuous for the point topology
  (`continuous_rationalMatrix_entry`).
- `exists_compact_pow`: if \(x\) is a bounded point
  (`Component.IsBoundedPoint`), the powers of \(\rho(x)\) lie in the compact image
  of the compact set containing the powers of \(x\).
- `AtPlace.isTopologicalRing`: each completion `AtPlace F v` is a topological
  ring.
- `valuation_trace_le_one`: at a finite place \(v\), if a matrix \(A\) over \(F\)
  becomes \(\rho(x)\) for a bounded point \(x\) of a component over \(F_v\), then
  \(v(\operatorname{tr}A)\le 1\). Combine `exists_compact_pow`,
  `valued_trace_le_one` and `valued_algebraMap_completion`.
- `infinitePlace_trace_le_card`: the same at an infinite place \(w\) gives
  \(w(\operatorname{tr}A)\le n\) for matrices of size \(n\), by
  `norm_trace_le_card_of_compact` and `norm_algebraMap_completion`.

## The main proof

1. *A global component.* By `G.onto`, the tuple \(j\) is
   `G.indices V i` for a global component index \(i\): at every \(v\in V\) it is
   the localization of the component \(i\).
2. *A representation killing \(Z\).* `exists_rep_kernel`, applied to the
   connected reductive component \(G_i\) and the closed central torus
   `Z.embed i` (of multiplicative type since it is a torus), gives
   \(\sigma:G_i\to GL_N\). It is trivial on all test points of \(Z\), and
   \(\sigma(x)=1\) for a rational point \(x\) only if \(x\) comes from \(Z(F)\).
   Put \(M(z)=\sigma(C_i(z))\) for rational points \(z\) of the centre, where
   \(C_i\) is `C.onPoints i`; \(M\) is a homomorphism
   \(Z_C(F)\to GL_N(F)\).
3. *Commuting semisimple matrices.* The values of \(M\) commute
   (`C.commute_onPoints`). The centre is of multiplicative type
   (`centerMultiplicativeType`), so the values of \(M\) are geometrically
   semisimple (`isGeometricallySemisimple_rationalMatrix` applied to
   \(\sigma\) restricted to the centre).
4. *Local representations.* At each place \(v\), \(\sigma_v\) is
   `localRep` of \(\sigma\) at the localization of the component \(i\). By
   `C.atComponent_index` and `localRep_onPoints`, \(\sigma_v(z_v)\) is \(M(z)\)
   with \(F\to F_v\) applied entrywise. At \(v\in V\), \(\sigma_v\) is trivial on
   the image of \(Z_V\) (`localRep_eq_one` with the compatibility
   `Z.localizes`), and \(\sigma_v(z_v)\) commutes with \(\sigma_v(g)\) for every
   local point \(g\) (`commute_onPoints` of the local centre).
5. *The relevant central points.* Let \(\Gamma\) be `C.boundedOutside V` and
   \(R\subseteq\Gamma\) the set of \(z\) admitting \(t\in Z_V\) and \(u\),
   unipotent at every \(v\in V\), with \(t\,z_V\,u\in K\).
6. *Finitely many traces.* Fix \(y\in\Gamma\). For \(v\in V\), the map
   \(\psi_v(x)=\operatorname{tr}\bigl(M(y)_v\,\sigma_v(x_v)\bigr)\) is
   continuous on the product, so \(E_v=\psi_v(K)\) is compact. For \(z\in R\)
   with witnesses \(t,u\), triviality on \(Z_V\) gives
   \(\sigma_v((t z_V u)_v)=\sigma_v(z_v)\sigma_v(u_v)\), so
   \(\psi_v(t z_V u)=\operatorname{tr}\bigl(\sigma_v((yz)_v)\sigma_v(u_v)\bigr)\).
   The matrix \(\sigma_v(u_v)\) is unipotent (`Component.Unipotent`) and commutes
   with \(\sigma_v((yz)_v)\), so `trace_mul_unipotent` identifies this with the
   image of \(\operatorname{tr}M(yz)\) in \(F_v\), which therefore lies in
   \(E_v\). Since \(yz\in\Gamma\), its localization at a place outside \(V\) is
   bounded: `valuation_trace_le_one` makes \(\operatorname{tr}M(yz)\) integral
   at the finite places outside \(V\), and `infinitePlace_trace_le_card` bounds
   it by \(N\) at the infinite places outside \(V\). By
   `finite_of_compact_bounds`, the traces \(\operatorname{tr}M(yz)\),
   \(z\in R\), form a finite set.
7. *Finitely many matrices.* `finite_image_of_finite_traces` shows that \(M\)
   takes finitely many values on \(R\). Choose a representative in \(R\) for each
   value; \(s\) is the finite set of these representatives.
8. *The kernel.* For \(z\in R\) let \(w\in s\) be the representative of
   \(M(z)\). Then \(\sigma(C_i(zw^{-1}))=M(z)M(w)^{-1}=1\), so
   \(C_i(zw^{-1})\) is the image of some \(y\in Z(F)\). With
   \(t'\) the localization `Z.rationalAt V y`, `GlobalCentralTorus.embedAt_rationalAt` and
   `C.atIndices_indices` give \(z_V=t'\,w_V\).

The main theorem is elaborated with `maxHeartbeats 600000`.
