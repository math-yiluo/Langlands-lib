# A common level for the Hecke class on a central division algebra

The theorem `Langlands.Automorphic.DivisionHeckeClass.divisionHeckeClassCommonLevel`
proves `DivisionHeckeClassCommonLevelStatement`. Under its hypotheses, one open
subgroup of `G'(𝔸_{E,f})` fixes a nonzero vector in every irreducible closed
invariant subspace of `L²([G'])` in the Hecke class of the given cuspidal
representation off `Ω`. [Statement](DivisionHeckeClassCommonLevelStatement.md)

## Lean proof

1. `divisionOutsideComponentsPlaceLevel` gives a uniform open subgroup at each
   `v ∈ Ω` for the subspaces with prescribed spherical Hecke characters away
   from `Ω` and a prescribed archimedean component. Its proof uses the global
   comparison of products of local gamma factors and the local level estimates.
   [Uniform local level](DivisionOutsideComponentsPlaceLevelProof.md)
2. `divisionHeckeClassPlaceLevelReduction` applies this result to the Hecke
   class. Uniqueness of the spherical Hecke character and archimedean isotypy
   of the cuspidal realization supply the prescribed data shared by the class
   when it is nonempty. The reduction handles the empty class by taking the
   full local group. [Hecke class reduction](DivisionHeckeClassPlaceLevelReduction.md)
3. `divisionHeckeClassCommonLevelReduction` assembles these subgroups at `Ω`
   with the spherical fixed-vector conditions away from `Ω`. The assembly
   uses the density of vectors of finite level and irreducibility to obtain
   a nonzero fixed vector for the resulting open subgroup in every member
   of the class. [Adelic assembly](DivisionHeckeClassCommonLevelReduction.md)

The statement is adapted from the conductor argument of Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques* (1984), B.1.d–e,
printed pp. 79–81. [Sources](DivisionHeckeClassCommonLevelStatement.md#sources)
