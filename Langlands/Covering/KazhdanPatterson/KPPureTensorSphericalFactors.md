# The factors of a nonzero induced pure tensor outside a finite set of places

Let `D` be a restricted product of local central extensions \(\widetilde G_v\) of
\(\mathrm{GL}_r(K_v)\) by a commutative group \(A\) with \(a^n = 1\) for all \(a\) (`hA`), over
the tame linear level of a number field \(K\), as for the Kazhdan–Patterson cover of
\(\mathrm{GL}_r(\mathbb A_K)\). Write \(\widetilde G\) for the global cover, \(\widetilde K_v\)
for the lifted level at \(v\) (`liftedLevel`), \(\widetilde H_v\) for the preimage of the
diagonal torus at \(v\) (`kpLocalTorusPreimage`) and \(\widetilde U_v\) for the lifted upper
unipotent group at \(v\) (`kpLocalLiftedUnipotent`).

## The theorem

`eq_kpLocalSphericalVector_of_pureTensor` takes:

- local subgroups \(H_v \le \widetilde G_v\) whose restricted product `kpAdelicLocalProduct D H`
  lies in the Borel preimage (`hB`), a character \(\omega'\) of that restricted product, and an
  injective character \(\varepsilon\) of \(A\);
- lifts `L hab` of the adelic block unipotent groups with `IsUnipotentLift`;
- a function \(f : \widetilde G \to \mathbb C\) with
  - \(f(me) = \omega'(m)\,\delta_B^{1/2}(m)\, f(e)\) for \(m\) in the restricted product of the
    \(H_v\) (`hlaw`, with `borelHalfModulus`),
  - \(f(L(X)\, e) = f(e)\) for the block unipotent lifts (`hU`),
  - \(f(\zeta e) = \varepsilon(\zeta) f(e)\) for \(\zeta \in A\) (`hgen`),
  - \(f(gy) = f(g)\) for \(y\) in the lifted level away from a finite set \(S\) of places
    (`hlevel`, `liftedLevelAway`);
- a pure tensor decomposition \(f(\mathrm{coverMap}\,x) = \prod_v F_v(x_v)\) (`hf`) with
  \(F_v = 1\) on \(\widetilde K_v\) for \(v \notin S\) (`hF`), and some \(x_0\) with
  \(f(\mathrm{coverMap}\,x_0) \ne 0\) (`hne`);
- a tame place \(v \notin S\) such that \(H_v \le \widetilde H_v\), \(H_v\) contains
  \(\widetilde K_v \cap \widetilde H_v\), and every element of \(\widetilde H_v\) commuting with
  all of \(\widetilde K_v \cap \widetilde H_v\) is a product \(hk\) with \(h \in H_v\) and
  \(k \in \widetilde K_v \cap \widetilde H_v\) (`hH`, `hLH`, `hcent`).

It concludes that \(F_v\) is `kpLocalSphericalVector D hA v (H v) χ_v` for the local character
\(\chi_v\) = `kpLocalSphericalCharacter D H hB ω' v`, the restriction of
\(\omega'\,\delta_B^{1/2}\) to \(H_v\) through `kpLocalSubgroupEmbedding`. So outside \(S\) the
factors of such a pure tensor are the normalized spherical vectors of the local induced
representations, as in the factorization of induced representations of the metaplectic group
in Kazhdan and Patterson, *Metaplectic forms* (Publ. Math. IHÉS 59, 1984), §II.

## Proof

The proof checks the hypotheses of `eq_kpLocalSphericalVector` for \(\varphi = F_v\), deriving
each local law from the corresponding law of \(f\) by `local_left_law` or `local_right_law`
(module `PureTensorLocalLaws`).

- **Right \(\widetilde K_v\)-invariance.** For \(k \in \widetilde K_v\), the family
  `mulSingle v k` has components in the lifted level at every place and is \(1\) at the places of
  \(S\), since \(v \notin S\); so its image \(\iota_v(k)\) lies in `liftedLevelAway S`
  (`mem_liftedLevelAway_iff`). Then `hlevel` and `local_right_law` with \(c = 1\) give
  \(F_v(gk) = F_v(g)\).
- **Normalization.** \(F_v(1) = 1\) by `hF`, since \(1 \in \widetilde K_v\) and \(v \notin S\).
- **Left law under \(H_v\).** For \(m \in H_v\), `hlaw` applied to the image of \(m\) in the
  restricted product (`kpLocalSubgroupEmbedding`) and `coe_kpLocalSphericalCharacter` give
  \(f(\iota_v(m)\, e) = \chi_v(m) f(e)\); `local_left_law` gives
  \(F_v(mg) = \chi_v(m) F_v(g)\).
- **Genuineness.** `localEmbedding_inl` identifies \(\iota_v\) of a local coefficient
  \(\zeta\) with the global coefficient \(\zeta\); `hgen` and `local_left_law` give
  \(F_v(\zeta g) = \varepsilon(\zeta) F_v(g)\).
- **Left \(\widetilde U_v\)-invariance.** The elements \(y\) with \(F_v(yg) = F_v(g)\) for all
  \(g\) form a submonoid. By `kpLocalLiftedUnipotent_le_of_blockUnipotent` it suffices that it
  contains the local lifts of the block unipotent matrices. For such a lift,
  `localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent` identifies its image under
  \(\iota_v\) with a value of the global block lift `L hab`, under which \(f\) is left invariant
  by `hU`; `local_left_law` with \(c = 1\) concludes.
- **Triviality of \(\chi_v\) on \(H_v \cap \widetilde K_v\).** For \(m \in H_v \cap
  \widetilde K_v\), the left law at \(g = 1\) and right invariance give
  \(1 = F_v(1 \cdot m) = F_v(m \cdot 1) = \chi_v(m) F_v(1) = \chi_v(m)\).

With these, `eq_kpLocalSphericalVector` gives \(F_v = \)
`kpLocalSphericalVector D hA v (H v) χ_v`.
