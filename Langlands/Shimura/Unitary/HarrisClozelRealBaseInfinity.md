# Restriction of scalars at infinity

Let $E\subset F$ be number fields, with a division ring $A$ finite dimensional over both and compatible scalar structures. Write $G_d$ and $G_e$ for its unit groups over $F$ and $E$. The topological group isomorphism `divisionRealBaseInfiniteEquiv` identifies the infinite adelic groups of $G_d$ and $G_e$. The theorems `divisionRealBaseAdelicEquiv_ofInfinite` and `infinite_divisionRealBaseAdelicEquiv` show that this identification commutes with the inclusion into and projection from the full adelic groups under `divisionRealBaseAdelicEquiv`.

## Origin and proof

The construction restricts `divisionRealBaseAdelicEquiv` to the image of the infinite group. First, `divisionRealBaseAdelicEquiv_atPlace_congr` follows from `divisionRealBaseAdelicEquiv_atPlace` and `divisionAdelicTensorUnitsEquiv_atPlace_val`. Equality of the regrouped components at a place implies equality of the original components at every place above it.

`divisionRealBaseAdelicEquiv_project_infinite` proves that replacing all finite components by the identity commutes with regrouping. For each finite place of $E$, apply the injective product comparison and `divisionRealBaseFactors_atPlace` to see that both sides have trivial component there. Pull the comparison back to $F$ and use the preceding congruence at every place. The infinite components are unchanged by the projection and reinclusion.

In each direction the map at infinity is inclusion, the adelic comparison, then projection. Both inverse identities follow from the commutation just proved and `infinite_ofInfinite`. Continuity follows by composition.
