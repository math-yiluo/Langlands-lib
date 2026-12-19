# Height data for the centralizer descent from height data on G and on D

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.3, pp. 142–144, the weights of a twisted group \(\tilde G\) at a
point of the connected centralizer \(D=G_\eta\) are compared with weights on
\(D\). The comparison uses height data on both groups (`TwistedHeightData`)
linked as in `CentralizerHeightData`: the inclusion \(D(F)\to G(F)\), the
inclusion of the Levi subgroup \(R\) of \(D\) into \(M\), the levels, the
projection of heights, and the splitting \(u=u_1u_2\) of p. 144. This file
assembles a `CentralizerHeightData` from height data `tw` on \(G\) and `ce`
on \(D\) and checks that it is actual (`CentralizerHeightData.IsActual`) when
`tw` and `ce` are.

## Results

- `centralizerHeightData`. The setting: a centralizer point `P` with connected
  centralizer `P.D`, a model in good position `C : CentralizerModel P`, a Levi
  subgroup `L : CentralizerLevi C`, a unit `UD` of the untwisted space of
  `P.D` with level `C.model.integralPoints` (`hK`), root realizations `Rr'` of
  `i' : A₀' → G` (roots `R'`) and `Rr` of `i₀ : A₀ → P.D` (roots `R`), Levi
  tori `V'` of `M` and `V` of `L.R`, and `g : V'.torus → V.torus` with
  `groupHom g ≫ V.fM ≫ L.rM = V'.fM` (`hg`) and
  `Rr'.vector (ν ≫ V'.f) = Rr.vector (ν ≫ g ≫ V.f)` (`hκ`). It also takes:
  the negation stability of the relative roots of \(A_0\) in \(D\) (`hneg`);
  for every cocharacter \(\nu\) of `V'.torus` with regular vector, the dynamic
  centralizer of \(\nu\) in \(G\) is represented by `m` (`hreg`); height data
  `tw` on \(G\) with roots `R'` and space `Rr'.subtorusSpace V'.f`, Levi map
  `rationalPoints.map m` (`htwE`) and unipotent subgroups
  `Rr'.chamberUnipotent V'.f` (`htwN`); height data `ce` on \(D\) for the unit
  `UD` and the Levi `L.R`, with Levi map `rationalPoints.map (L.l ≫ L.p)`
  (`hceE`) and unipotent subgroups `Rr.chamberUnipotent V.f` (`hceN`); and the
  projection identity `hproj`: the Levi height in \(G\) of the image of
  \(r\in R(F)\) is the orthogonal projection on `Rr'.subtorusSpace V'.f` of its
  Levi height in \(D\). The fields are:
  - `twisted := tw`, `centralizer := ce`;
  - `j := rationalPoints.map P.incl`, the inclusion \(D(F)\to G(F)\);
  - `level`: the inclusion maps `UD.K` into `U.K`, from `CentralizerModel.level`
    and `hK`;
  - `leviMap := rationalPoints.map L.rM`, the inclusion \(R(F)\to M(F)\);
  - `embed`: the two ways from \(R(F)\) to \(G(F)\) agree, by
    `CentralizerLevi.inLevi`;
  - `project := hproj`;
  - `split`: from `exists_unipotent_split`, which gives \(u=u_1u_2\) with the
    image of \(u_2\) in the twisted chamber's unipotent subgroup and the image
    of \(u_1\) of the form `rationalPoints.map m x` with `localHeight M x = 1`;
    the Levi height of `x` is then `0`. Smoothness of `G` and `M`, needed there,
    comes from the reductive models of `tw` (`smooth_of_isReductive_model`).
- `centralizerHeightData_isActual`: if moreover `tw` has ambient model
  `T.ambient`, Levi model `T.levi`, automorphism `T.leviAction` and pairing
  realized by `V'`, and `ce` has ambient model `C.model`, the identity
  automorphism and pairing realized by `V`, then the data of
  `centralizerHeightData` are actual. The unipotent subgroups are realized by
  `RootRealization.realizesUnipotent_chamberUnipotent`, and `j` and `leviMap`
  are the required inclusions by definition.
