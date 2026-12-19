# The passage to the simply connected cover for the actual heights

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4:

- p. 144: for a Levi subgroup \(L\supseteq R\) of the centralizer \(D\)
  (written \(G\) there), \(L_{sc}\) is the preimage of \(L\) in the simply
  connected cover \(G_{SC}\) of the derived group, and \(K_{L_{sc}}\) is the
  preimage in \(L_{sc}(F)\) of \(K_L=K\cap L(F)\);
- pp. 146–147: after the Iwasawa decomposition \(x=luk\) with
  \(l\in L_{sc}(F)\), \(u\in U_{Q_L}(F)\), \(k\in K_{SC}\), the proof uses, for
  \(l\in L_{sc}(F)\),
  \[ v^{Q_L}_R(l)=v^L_R(l)=v^{L_{sc}}_{R_{sc}}(l). \]

The setting is that of `Langlands.Endoscopy.Weighted.CentralizerFace`: a
centralizer `P.D` (the group \(D\)), a Levi subgroup `L.R` (the group \(R\)),
a root realization `Rr` of a split torus `A₀` of \(D\) with roots `R` in a
Euclidean space `E`, the torus `V` of \(R\) (so that
`Rr.subtorusSpace V.f` is \(\mathfrak a_R\)), and a face `Q` with its Levi
subgroup `FLv : FaceLevi Rr V Q` (the group \(L_Q\) = `FLv.group`).

## Definitions

- `CoverLevi FLv` records the groups of the source: a derived subgroup
  `d : derived ⟶ P.D` and its simply connected cover `π : cover ⟶ derived`
  (`IsSimplyConnectedDerivedCover d π`, so `cover` is \(D_{sc}\)), a group
  `levi` with `incl : levi ⟶ cover` representing the preimage of the
  subgroup \(L_Q\) under `π ≫ d` (this is \(L_{sc}\)), the induced map
  `πL : levi ⟶ FLv.group`, and a group `small` with `rIncl : small ⟶ levi`
  such that `rIncl ≫ incl` represents the preimage of \(R\) (this is
  \(R_{sc}\)), with the induced map `πR : small ⟶ L.R`. The fields `comm`
  and `commR` say that these maps commute with the inclusions.
- `CoverArrangement CL` is a Euclidean realization of \(L_{sc}\): a Euclidean
  space `Es`, a root realization `Rrs` of a split torus `A₀s` of \(L_{sc}\)
  with roots `Rs`, the torus `Vs` of \(R_{sc}\) in \(L_{sc}\) (so that
  `Rrs.subtorusSpace Vs.f` is \(\mathfrak a_{R_{sc}}\)), a map
  `τ : Vs.torus ⟶ V.torus` from the split central torus of \(R_{sc}\) to
  that of \(R\) compatible with `πR` (field `compat`), and the condition
  `inner_eq` that the inner product of the vectors of two cocharacters of
  \(A_{R_{sc}}\) in `Es` is the inner product of the vectors of their images
  under `τ` in `E`. This is the normalization of
  \(\mathfrak a_{R_{sc}}\) deduced from that of \(\mathfrak a_R\).
- `CoverArrangement.IsActual sc` says that height data `sc` on \(L_{sc}\) are
  built on the inclusion `CL.rIncl` of \(R_{sc}\), with the identity
  automorphism, the pairing realized by the torus \(A_{R_{sc}}\)
  (`RealizesPairing`) and the subgroups `sc.N` of the chambers equal to the
  rational points of the unipotent radicals (`RealizesUnipotent`).

## Statements

The module states three propositions and does not prove them.

- `CoverArrangementStatement`: every `CL : CoverLevi FLv` has a
  `CoverArrangement`.
- `CoverHeightStatement`: let `UD` be a twisted unit of \(D\) whose subgroup is
  the group of integral points of the model `C.model` (the hyperspecial
  subgroup \(K_\eta\)) and whose origin is `1`, `UL` a unit of \(L_Q\) with
  subgroup `UD.K.comap (rationalPoints.map FLv.incl)` (that is,
  \(K_L=K_\eta\cap L_Q(F)\)) and origin `1`, and `Us` a unit of \(L_{sc}\)
  with subgroup `UL.K.comap (rationalPoints.map CL.πL)` (that is,
  \(K_{L_{sc}}\)) and origin `1`. Then for every
  `CA : CoverArrangement CL` there are height data
  `sc : TwistedHeightData _ Us CL.small CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f)`
  with `CA.IsActual sc`.
- `SimplyConnectedPassageStatement`: let `A : CentralizerArrangement L`, height
  data `HD` on \(D\) over `A.R` and \(\mathfrak a_R\), a face
  `FLv : FaceLevi A.Rr A.V Q`, height data `FL : LeviFaceHeightData HD Q _ UL`
  with `FL.IsActual FLv`, `CL : CoverLevi FLv`, `CA : CoverArrangement CL`, a
  unit `Us` of \(L_{sc}\) with `Us.K = UL.K.comap (rationalPoints.map CL.πL)`
  and `sc` with `CA.IsActual sc`. Then for every `l : rationalPoints CL.levi`,

  ```
  twistedWeight (leviRoots A.R Q) (A.Rr.subtorusSpace A.V.f)
      (FL.levi.height (rationalPoints.map CL.πL l)) =
    twistedWeight CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f) (sc.height l)
  ```

  that is, \(v^{L_Q}_R(\bar l)=v^{L_{sc}}_{R_{sc}}(l)\) for the image
  \(\bar l\) of \(l\) in \(L_Q(F)\).

### Why the passage holds, and why it needs the Weyl invariance

Write \(l=u_s m_s k_s\) with \(u_s\) in the unipotent radical of a parabolic
subgroup of \(L_{sc}\) with Levi \(R_{sc}\), \(m_s\in R_{sc}(F)\) and
\(k_s\in K_{L_{sc}}\). Its image is \(\bar l=\pi(u_s)\pi(m_s)\pi(k_s)\) with
\(\pi(k_s)\in K_L\), because \(K_{L_{sc}}\) is the preimage of \(K_L\). For a
rational character \(\chi\) of \(R\), \(\chi\circ\pi\) is one of \(R_{sc}\),
so the height \(H_{R_{sc}}(m_s)\in\mathfrak a_{R_{sc}}\) is carried by
\(\tau_*\) to \(H_R(\pi(m_s))\). The image of \(\tau_*\) is
\(\mathfrak a_R\cap\operatorname{span}(\text{coroots of }D)\), and
\(\tau_*\) is an isometry onto it by `inner_eq`.

The weight \(v^{L_Q}_R\) lives in \(\mathfrak a_R^{L_Q}\), the orthogonal
complement of \(\mathfrak a_{L_Q}\) in \(\mathfrak a_R\), and
\(v^{L_{sc}}_{R_{sc}}\) lives in the orthogonal complement of
\(\mathfrak a_{L_{sc}}\) in \(\mathfrak a_{R_{sc}}\). The group \(L_{sc}\) is
a Levi subgroup of \(D_{sc}\), in general not semisimple: for \(D=GL_2\) and
\(L=R\) the diagonal torus, \(L_{sc}\) is the diagonal torus of \(SL_2\).
\(\tau_*\) carries \(\mathfrak a_{L_{sc}}\) onto
\(\mathfrak a_{L_Q}\cap\tau_*(\mathfrak a_{R_{sc}})\). The two weights
therefore agree when the coroot directions of \(D\) are orthogonal to
\(\mathfrak a_D\). This holds when the inner product of `E` is invariant under
the relative Weyl group, which W4 requires on p. 120 (§2.1) and extends to
\(\mathfrak a_R\) in §4.3. Without it the image
\(\tau_*(\mathfrak a_{R_{sc}})\) need not be orthogonal to \(\mathfrak a_D\),
and the volumes in the two weights differ. For this reason the statement
takes an arrangement `A : CentralizerArrangement L`, whose `reflections`
field (`RootRealization.RealizesReflections`) gives this invariance, and not
an arbitrary root realization.

### Relation to `IsCoverComparison`

The module `Langlands.Endoscopy.Weighted.SimplyConnectedWeight` compares
weights through `IsCoverComparison ι Rs as R a`. That structure asks that the
range of `ι` be the whole orthogonal complement `(centralSpace R)ᗮ`, so that
`centralSpace Rs = ⊥` (`IsCoverComparison.centralSpace_eq_bot`). This fits
the simply connected cover of the derived group of \(L\), a semisimple group,
but not the group \(L_{sc}\) of the source, whose split centre
\(A_{L_{sc}}\) is nontrivial when \(L\neq D\). The present module therefore
states the comparison for the groups of the source directly.

## Theorem

`coverWeight_eq_of_faceLevi` assumes `LeviFaceHeightStatement` and
`SimplyConnectedPassageStatement` and proves the chain of p. 147 for the
actual heights. Take actual height data `HD` on \(D\) (hypotheses `hamb`,
`hemb`, `hθ`, `hpair`, `hN`), with `UD` and `UL` as in
`CoverHeightStatement`. Then there are `FL` with `FL.IsActual FLv` such that,
for all cover data `CL`, `CA`, `Us` (with the preimage subgroup) and actual
`sc`, every `l : rationalPoints CL.levi`, every `u ∈ FL.N` and every
`k ∈ UD.K`,

```
twistedWeight (leviRoots A.R Q) (A.Rr.subtorusSpace A.V.f)
    (fun S => HD.height (FL.j (rationalPoints.map CL.πL l) * u * k) (Q ∪ S)) =
  twistedWeight CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f) (sc.height l)
```

that is, \(v^{Q}_R(\bar l\,u\,k)=v^{L_{sc}}_{R_{sc}}(l)\). The proof combines
`leviWeight_eq_of_faceLevi` from `Langlands.Endoscopy.Weighted.CentralizerFace`
(first equality, with `A.rootSet`) with `SimplyConnectedPassageStatement`
(second equality).
