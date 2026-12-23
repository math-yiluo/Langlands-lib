# Kaletha, Proposition 3.6: `H¹(u → W, Z → G) → H¹(Γ, G/Z)`

Module `Langlands.Endoscopy.Rigid.QuotientMapProof`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), Proposition 3.6 (printed pp. 574–575), with the
proof of surjectivity from the author's errata (`kaletha-errata-addenda-2024`, §3).

## Main result

`Langlands.Endoscopy.Rigid.quotientMapStatement : QuotientMapStatement.{u}` proves the Library
statement `Langlands.Endoscopy.Rigid.QuotientMapStatement` (module
`Langlands.Endoscopy.Rigid.CohomologyStatement`) as stated there: for a local field `F` of
characteristic `0` with invariant `inv`, a canonical extension `W`, an affine algebraic group
`G` over `F` with a finite central subgroup `z : Z → G`, and a homomorphism `q : G → Q` that is
surjective on `K`-points with kernel `Z(K)`, the map
`a : H¹(u → W, Z → G) → H¹(Γ, Q(K))` (`schemeToQuotient`) reaches every class with a locally
constant representative, and the classes that `a` sends to the neutral class are exactly the
image of `H¹(u → W, Z → Z)`.

## Proof

The theorem is `QuotientMap.quotientMapStatement_of_classMap'` (module
`Langlands.Endoscopy.Rigid.QuotientMapAssembly`) applied to the Library theorem
`Langlands.Endoscopy.Rigid.classMapStatement` (Kaletha, Proposition 3.2; module
`Langlands.Endoscopy.Rigid.ClassMapProof`). The assembly takes the surjectivity of the level
projections `u(K) → u_{E/F,n}(K)` from `Langlands.Endoscopy.Rigid.levelProjSurjective` and
proves the two conjuncts in the supporting modules:

- surjectivity onto the locally constant classes in
  `Langlands.Endoscopy.Rigid.QuotientMapSurjective`, from the surjectivity clause of
  Proposition 3.2;
- the description of the fibre over the neutral class in
  `Langlands.Endoscopy.Rigid.QuotientMapFibre`, from the surjectivity of the level projections.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
