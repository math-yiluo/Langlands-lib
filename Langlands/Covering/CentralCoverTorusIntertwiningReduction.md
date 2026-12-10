# The split torus intertwining continuation for one covering

Let `π : E → G(𝔸)` be a finite central covering with rational lift `σ`. Two
statements of `Langlands.Covering.CentralCoverPerCoveringStatements` concern
the intertwining operator `M(w, λ)` for `π`:

- `CoverSmoothIntertwiningFrechetFixedLevelFor`: for the sections of one
  finite level `L` annihilated by one ideal `J` of finite codimension, the
  intertwining operator has a continuation with one domain of holomorphy,
  values in the corresponding sections for the second parabolic, and local
  meromorphy of each continued section in spaces of uniform moderate growth;
- `CoverTorusIntertwiningCommonDomainStatementFor`: one domain of holomorphy for
  the intertwining operators of all compact-finite torus sections, of every
  finite level, with values among the smooth torus sections for the conjugate
  character.

## Result

- `coverSmoothIntertwiningTorus_continuation`: for a finite central covering
  with rational lift and a closed matrix embedding of positive size, these two
  statements give, for split torus inducing data `(H, χ)` on `P` and the
  conjugate data `(H', χ')` on `Q`, a continuation of the intertwining operator
  of all smooth torus sections for `(H, χ)` with one domain of holomorphy and
  values among the smooth torus sections for `(H', χ')`
  (`CoverSmoothIntertwiningMeromorphicContinuationFor` of
  `Langlands.Covering.CentralCoverSmoothEisensteinStatements`).

## Proof

Apply `exists_coverTorusIntertwiningContinuation` of
`Langlands.Covering.CentralCoverTorusIntertwiningAssembly`, with the
common-domain statement as its second input. For its first input, a smooth
torus section `φ` lies in the sections of some finite level `L` annihilated by
some ideal `J` of finite codimension
(`exists_level_of_mem_coverSmoothTorusSections` of
`Langlands.Covering.CentralCoverTorusReductionLevels`); the fixed-level
statement for `L` and `J` gives a continuation of `M(w, λ) φ` with local germs
in spaces of uniform moderate growth whose values are smooth sections for `Q`,
in particular center-finite.
