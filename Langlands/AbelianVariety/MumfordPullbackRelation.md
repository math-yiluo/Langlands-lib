# Endomorphisms multiplying a polarizing line bundle class

The module `Langlands.AbelianVariety.MumfordPullbackRelation` proves, over any field `k`,
the general form of the relation `π^† = q π⁻¹` between the Frobenius `π` and the Rosati
involution `†` of an abelian variety over `𝔽_q`. The relation is in Mumford, *Abelian
Varieties*, 2nd ed. (1974), §21, printed pp. 203–206. Mumford derives it from
`π^* L ≅ L^q`. The theorem here works for any endomorphism `f` and natural number `n` with
`[f^* L] = n [L]` in the Picard group.

Everything is in the namespace `Langlands.AbelianVariety.MumfordPullbackRelation`. The
common data are:

- prerequisites `P : Prerequisites`;
- an abelian scheme `A` over `Spec k`;
- dual data `W : DualData A`;
- a homomorphism `lam : A ⟶ W.dual P`;
- a presentation of `lam` as the Mumford homomorphism `φ_L` of a line bundle `L` on `A`.
  The presentation consists of the bundle `B` on `Spec k` with `e^* L ⊗ B ≅ O`, the
  inverse `M` of the normalized bundle, their evaluation isomorphisms, and the equation
  `hlam` identifying the scheme map of `lam` with `mumfordSchemeMapOfLineBundle`.

## Results

- `comp_comp_dualMap_eq_nsmul`: if
  `((LineBundle.pullback (hom f)).obj L).classOf = n • L.classOf`, then
  `f ≫ lam ≫ dualMap P W f = n • lam`. In Mumford's notation, `f^∨ ∘ φ_L ∘ f = φ_{f^* L} = n φ_L`.
- `involution_mul_self_eq_natCast`: under the same hypotheses, with `hadd : W.Additivity P`
  and `lam` invertible in the rational category (`HasRationalInverse P W lam`), the Rosati
  involution of `lam` satisfies `f^† f = n` in `End0 A`.
- `involution_eq_smul_inverse`: if moreover `n ≠ 0` and `f` is integral over `ℚ` in
  `End0 A`, then `f` is a unit of `End0 A` and `f^† = n • Ring.inverse f`, i.e.
  `f^† = n f⁻¹`.

## Proofs

`comp_comp_dualMap_eq_nsmul`: a morphism to the dual scheme is determined by the Picard
class of the family it classifies (`MumfordPicardClass.pointClass_injective`). For
`f ≫ φ_L ≫ f^∨` this class is the Mumford class `m^*[f^*L] - p₁^*[f^*L] - p₂^*[f^*L]` of
`f^* L` (`pointClass_comp_mumford_comp_dual`, with `classOf_mumfordFamily` for `f^* L`).
For `n • φ_L` it is `n` times the Mumford class of `L` (`hom_nsmul_eq_pow`,
`pointClass_pow`). The hypothesis `[f^* L] = n [L]` and additivity of pullback of classes
identify the two. The scheme map of `dualMap P W f` is identified with `dualSchemeMap`
through `dualAbelianSchemeMapFromEvaluation_hom`.

`involution_mul_self_eq_natCast`: rationalizing `f ≫ lam ≫ f^∨ = n • lam` gives the
dual-pullback equation that `Langlands.AbelianScheme.Rosati.involution_mul_self_of_pullback`
turns into `f^† f = n` (with `dual0_homToHom0` and `comp0_homToHom0`).

`involution_eq_smul_inverse`: the algebraic lemma
`PositiveFormSimilitude.isUnit_and_eq_smul_inverse` applied to `f^† f = n`.
