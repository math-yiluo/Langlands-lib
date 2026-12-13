# The different and inertia for a tower of local fields

In `Langlands.Ramification.Local`, let `K` be a nonarchimedean local field,
`K → E → L` a finite tower with `L/K` Galois and `S`, `T` the supplied
local-field data over `K` for `E`, `L`. Write `G = Gal(L/K)`, `H = Gal(L/E)`
and `φ` for the inclusion of `H` in `G` by restriction of scalars. At any
cutoff `N` with trivial `G_N`, the theorem `finite_local_different_and_inertia`
expresses the different of `E/K` and the inertia ratio in the Library's
lower numbering. The proof uses the subextension formulas in
`FontaineWintenberger.Ramification.Different.Subextension` and the ideal
power formula in `FontaineWintenberger.Ramification.Different.TraceIdeal`.

## Lower groups of the subgroup

The lower groups are `Langlands.Ramification.Local.lowerRamificationGroup T K i`
for \(G\) and `lowerRamificationGroup T E i` for \(H\), both defined by the
action on the same ring `T.Integers`. An element lies in \(G_i\) exactly when
it moves every integer by an element of \(\mathfrak m_L^{i+1}\).

- `lower_comap_restrictScalars` proves `(G_i).comap φ = H_i` by definitional
  unfolding: \(\sigma\) and \(\varphi(\sigma)\) act by the same map on `L`.
- `card_range_inf_lower` deduces `Nat.card (φ.range ⊓ G_i) = Nat.card H_i`
  from injectivity of \(\varphi\) (Mathlib's
  `AlgEquiv.restrictScalarsHom_injective`).
- `intrinsicLower_eq_local` identifies
  `FontaineWintenberger.lowerRamificationGroup G (maximalIdeal T.Integers) i`,
  for the action `integerAction T K`, with `lowerRamificationGroup T K i`.
  Both are defined by the same membership condition.

## The different and inertia (section `Arithmetic`)

`finite_local_different_and_inertia` proves the lower-group sum and inertia ratio below and
the expression of the different as a power, for the integer rings
`𝒪[K] → S.Integers → T.Integers`. It installs the local-field structures of
`S` and `T` and builds the hypotheses of the Fontaine–Wintenberger theorems.

- The field maps `K → E`, `K → L` and `E → L` are continuous for the module
  topologies. `Langlands.LocalField.valuativeExtension_of_continuous` makes
  the valuative relation of `L` extend that of `E`, so `E → L` restricts to
  the integer rings. `Langlands.ClassFieldTheory.Local.localIntegerAlgebra_finite`
  shows that the three integer algebras are finite. The scalar tower on the
  integer rings comes from the tower of fields.
- `suppliedIntegers_henselian` proves that the valuation ring of a
  nonarchimedean local field is a Henselian local ring. It gives the field
  the uniform structure of its additive group. Then Mathlib's instance
  `IsAdicComplete 𝓂[K] 𝒪[K]` of `Mathlib.NumberTheory.LocalField.Basic` and
  `IsAdicComplete.henselianRing` make the valuation ring Henselian.
- The integer rings have the fields as fraction fields. Separability of
  `FractionRing 𝒪[K] → FractionRing T.Integers` comes from
  `Langlands.CommutativeAlgebra.TameDifferent.isSeparable_fractionRing`, and
  that of `FractionRing 𝒪[K] → FractionRing S.Integers` from the tower.
- `IsGaloisGroup.of_isFractionRing` gives the Galois-group structures of \(G\)
  over `𝒪[K]` and of \(H\) over `S.Integers` on `T.Integers`. Transport
  along the isomorphism \(H\simeq\varphi(H)\) gives that of the subgroup
  `φ.range` of \(G\).

The exponent is
`δ = (emultiplicity (maximalIdeal S.Integers) (differentIdeal 𝒪[K] S.Integers)).toNat`.
`FontaineWintenberger.ideal_eq_pow_emultiplicity` proves that the nonzero
different (Mathlib's `differentIdeal_ne_bot`) is the \(\delta\)-th power of the
maximal ideal.

`FontaineWintenberger.subextension_different_order_mul_inertia_eq_lower_sum`,
applied to \(G\) and `φ.range`, gives
\(|\varphi(H)\cap G_0|\,\delta=\sum_{i<N}(|G_i|-|\varphi(H)\cap G_i|)\) in `ℝ`.
The identifications above turn it into the first identity over `ℚ`.

`FontaineWintenberger.card_inertia_div_card_subgroup_inertia` gives
\(|G_0|/|\varphi(H)\cap G_0|\) as the ramification index
`(maximalIdeal S.Integers).ramificationIdx 𝒪[K]`. This ramification index
equals `localRamificationFactor K E`: both degree formulas
`FontaineWintenberger.local_ramificationIdx_mul_residueDegree_eq_finrank` and
`Langlands.ClassFieldTheory.Local.localRamificationFactor_mul_residueDegree`
give \([E:K]\) with the same residue degree, which is positive.
