# Kaletha's Proposition 3.6 from Proposition 3.2 and the surjective level projections

Module `Langlands.Endoscopy.Rigid.QuotientMapAssembly`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), Proposition 3.6 (printed pp. 574–575), with the
proof of surjectivity from the author's errata (`kaletha-errata-addenda-2024`, §3).

## Main result

`QuotientMap.quotientMapStatement_of_classMap (hCM : ClassMapStatement.{u})
(hL : LevelProjSurjectiveStatement.{u}) : QuotientMapStatement.{u}` derives the Library statement
`Langlands.Endoscopy.Rigid.QuotientMapStatement` (`CohomologyStatement.lean`) from two Library
statements taken as hypotheses:

- `Langlands.Endoscopy.Rigid.ClassMapStatement` (Kaletha, Proposition 3.2), of which only the
  first clause (surjectivity onto `H²(Γ, A)`) is used;
- `Langlands.Endoscopy.Rigid.LevelProjSurjectiveStatement` (the projections
  `u(K) → u_{E/F,n}(K)` are surjective).

`QuotientMap.quotientMapStatement_of_classMap' (hCM : ClassMapStatement.{u}) :
QuotientMapStatement.{u}` supplies the second hypothesis by the Library theorem
`Langlands.Endoscopy.Rigid.levelProjSurjective` (module
`Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof`). This file does not prove
`ClassMapStatement`.

## Proof

The two conjuncts of `QuotientMapStatement` are proved separately.

- *Surjectivity of `a` onto the locally constant classes*: this is
  `quotientMap_surjective_of_classMap` (module `Langlands.Endoscopy.Rigid.QuotientMapSurjective`),
  whose hypothesis `hcm` (the surjectivity clause of Proposition 3.2 for a canonical extension
  `W` with section `s` and factor set `ξ`) is supplied by the first component of `hCM` applied
  to the same data.
- *The fibre over the neutral class is the image of `H¹(u → W, Z → Z)`*: this is
  `QuotientMap.fibre_of_levelProjSurjective hL` (module
  `Langlands.Endoscopy.Rigid.QuotientMapFibre`).
