# Weyl integration for an abelian Cartan subgroup

Let $R$ be a real reductive group of inner type. Fix a $\theta$-stable Cartan subalgebra and assume its Cartan subgroup $H$ in $G_0={}^0G$ is abelian. Write $U$ for the conjugates of the regular points of $H$, $D$ for the Weyl discriminant, and $W$ for `cartanWeylGroup`. Use Haar measures $\mu$ on $G_0$ and $\eta$ on $H$, with $\eta$ right invariant, and a compatible measure $\nu$ on $H\backslash G_0$.

The map `abelianCartanOrbit` sends $(Hx,t)$ to $x^{-1}tx$. For an integrable complex function $F$, `setIntegral_of_abelianCartan` gives

$$
\int_U F(g)\,d\mu(g)=|W|^{-1}\int_H |D(t)|
  \int_{H\backslash G_0} F(x^{-1}tx)\,d\nu(Hx)\,d\eta(t).
$$

If $F=f\Theta$ for a regular character function with continuous split character, `setIntegral_mul_regularCharacter_of_abelianCartan` moves $\Theta(t)$ outside the inner integral. Integrability is required only for the product. The formulas concern a single Cartan and require no hypothesis `IsConnectedRealPoints`.

## Proof

The argument adapts `CartanWeylSubgroup`, `CartanWeylDenominator`, `CartanWeylFibres`, `CartanWeylPushforward`, `CartanWeylIntegral` and `CartanWeylCharacterPairing`. The two geometric inputs for regular conjugacy are available without connected real points. The rank coefficient formula of `WeylDiscriminantRank` gives conjugation invariance of $D$. The fixed algebra at a regular element containing a Cartan subalgebra equals that Cartan by `eq_fixedSubalgebra_of_isRegular_of_le`. Consequently a conjugation between two regular points identifies their Cartan subgroups. The regular fibre is counted by the normalizer modulo the Cartan subgroup, of order $|W|$.

Commutativity of $H$ supplies the abelian Lie subgroup in the linear realization. Inclusion of the norm-one Lie algebra identifies its transverse quotient with the full transverse quotient for a group of inner type. Comparing the two determinants and using invariance of the characteristic polynomial under inversion identifies the Jacobian with $|D|$.

Transport of compatible measures to the linear realization and `IsExpLieAlgebra.map_conjOrbitMap_eq_smul` give the pushforward of $\nu\otimes(|D|\eta)$ as $|W|\mu|_U$. Integrating and applying Fubini with this weighted measure proves the formula directly. The singular locus has zero weight. On regular orbits `regularCharacter_innerConj_eq` supplies the character identity.
