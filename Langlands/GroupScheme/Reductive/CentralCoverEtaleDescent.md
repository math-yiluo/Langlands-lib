# Étale descent of simply connected central covers

Module `Langlands.GroupScheme.Reductive.CentralCoverEtaleDescent`.

## Mathematical content

Let `p : U ⟶ S` be a surjective étale morphism of schemes and `G` a reductive group scheme
over `S`. Write `G_U` for its pullback to `U`. Suppose that:

- `π : 𝒞 ⟶ G_U` is a central isogeny;
- `𝒞` is a reductive group scheme over `U` with simply connected geometric fibres;
- on `U ×_S U`, with projections `pr₁, pr₂`, some isomorphism `e : pr₁^* 𝒞 ≅ pr₂^* 𝒞`
  lifts the canonical identification `pr₁^* G_U ≅ pr₂^* G_U` through `π`.

Then `G` admits a central isogeny `C ⟶ G` from a reductive group scheme `C` over `S` with
simply connected geometric fibres.

This is the descent step in the construction of simply connected central covers over a
general base (B. Conrad, *Reductive group schemes*, 2014, Exercise 6.5.2(i)). The overlap
isomorphism automatically satisfies the cocycle condition. On the triple overlap, both
sides of the cocycle lift the same canonical isomorphism of pullbacks of `G_U`. Two such
lifts out of a reductive group with semisimple geometric fibres agree, by rigidity through
central kernels (`Langlands.GroupScheme.Reductive.SemisimpleCentralRigidity`). Effective
étale descent of affine group schemes then gives `C`, and étale descent of homomorphisms
gives the map to `G`.

## Declarations

- `Descent.cocycle_of_centralCover_lift`: with `𝒞` reductive with simply connected
  geometric fibres, `π : 𝒞 ⟶ (baseChange p).obj G` a central isogeny, and
  `e : OverlapIso p 𝒞` satisfying
  `e.hom ≫ (baseChange (snd p)).map π = (baseChange (fst p)).map π ≫ (canonicalOverlap p G).hom`,
  the overlap isomorphism satisfies `Cocycle e`.
- `exists_simplyConnectedCentralCover_of_overlapLift`: for `p` étale and surjective and `G`
  reductive, given `𝒞`, `π` as above and the existence of such an `e`, there exist a
  group scheme `C` over `S` and `πC : C ⟶ G` with `IsReductive C`,
  `IsFibrewiseSimplyConnected C` and `IsCentralIsogeny πC`.

## Implemented proof

For the cocycle, the compatibility of `e` is pulled back along `p12`, `p23` and `p13` with
`pullHom_comp` and `pullHom_map`. This expresses each pulled-back copy of `e`, followed by
the pullback of `π`, as the pullback of `π` followed by the pulled-back canonical overlap.
The canonical overlap of `G_U` satisfies the cocycle condition (`canonicalDatum`). So the
two sides of the cocycle for `e` have the same composite with
`(baseChange (p3 p)).map π`. The theorem `eq_of_comp_eq_of_isCentral_kernelι` concludes.
Its hypotheses hold as follows:

- the source `(baseChange (p1 p)).obj 𝒞` is reductive (`IsReductive.baseChange`);
- its geometric fibres are semisimple, because they are simply connected
  (`IsFibrewiseSimplyConnected.baseChange`, `IsSimplyConnected.isSemisimple`);
- the kernel of `(baseChange (p3 p)).map π` is central (`IsCentralIsogeny.baseChange`).

For the existence statement, the overlap isomorphism and its cocycle form a `Datum p 𝒞`.
Since `𝒞` is affine over `U`, `Datum.etaleSolution` gives a solution `s`, whose object is
`C = s.obj`. The compatibility of `e` says that `π` is compatible with this datum and the
canonical datum of `G`. So `Solution.descendHomOfEtale` descends `π` to `πC : C ⟶ G`, with
`(baseChange p).map πC = s.iso.hom ≫ π`. The three properties of `C` and `πC` follow:

- `C` is reductive by `IsReductive.of_baseChange_of_etale`, since its pullback is
  isomorphic to `𝒞`.
- `C` has simply connected geometric fibres, and `πC` is a central isogeny, by the
  pointwise local criteria of `Langlands.GroupScheme.Reductive.CentralCoverLocalCriteria`
  applied with the surjective map `p`. Their base-changed hypotheses come from `𝒞` and `π`
  through `s.iso`, using `IsSimplyConnected.of_iso` and `isCentralIsogeny_iso_comp_iff`.
