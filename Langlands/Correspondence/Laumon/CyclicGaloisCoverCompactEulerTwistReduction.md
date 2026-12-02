# Twist invariance of `χ_c` for cyclic covers, from lattice reductions

The module `Langlands.Correspondence.Laumon.CyclicGaloisCoverCompactEulerTwistReduction`,
namespace `Langlands.Henniart.Laumon`, proves that the finite-coefficient twist invariance
`CyclicGaloisCoverCompactEulerTwistStatement` (module
`Langlands.Correspondence.Laumon.TorsionCyclicGaloisCoverSteps`) follows from two statements
about `ℓ`-adic sheaves:

- `LatticeReductionEulerCharacteristicStatement` (module
  `Langlands.Correspondence.Laumon.LisseTorsionModelInputs`): a finite locally constant sheaf
  that is a lattice reduction (`IsLatticeReduction`) of a lisse `ℓ`-adic sheaf `F` has the
  compactly supported Euler characteristic of `F`;
- `CyclicGaloisCoverLisseTwistStatement` (module
  `Langlands.Correspondence.Laumon.CyclicGaloisCoverLisseTwist`): for a cyclic Galois cover `c`
  with monodromy `ψ`, a character `θ : Q → ℚ̄_ℓ^×` and an automorphism `α` of `Q`, there are
  rank-one lisse sheaves with generic monodromy `θ ∘ ψ` and `θ ∘ α ∘ ψ` and the same compactly
  supported Euler characteristic.

The implication is the Prop-valued definition `CyclicGaloisCoverCompactEulerTwistReductionStatement`
and its proof `cyclicGaloisCoverCompactEulerTwistReduction`. The module does not prove either
hypothesis.

## Notation

- `k` is a finite field, `X : Over (Spec k)` a smooth proper integral curve
  (`[SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]`), `U ⊆ X` a
  nonempty open and `openOver X U` the open `U` as a scheme over `Spec k`.
- `Λ` is a finite field of characteristic `ℓ ≠ char k`, `Q` a finite cyclic group (in universe
  `u`) of order prime to `ℓ`, and `c : Scheme.GaloisCover (ULift Q) U` a finite étale Galois
  cover with group `Q` and connected total space `c.P`.
- For a representation `N` of `Q` over a field `R`, `F_N` is the étale sheaf of `R`-modules
  `(c.associatedModuleFunctorOver R).obj N` attached to `N` by `c`, and `χ_c^R(F_N)` is
  `torsionCompactEulerCharacteristic R (openOver X U).hom F_N`, the Euler characteristic of
  `H^*_c(U_k̄, F_N)` over `R` (module `Langlands.Correspondence.Laumon.EulerPoincare`).
- `Rep.res α M` is `M` with `Q` acting through `α`; `lineRep χ` is the line of a character
  `χ : Q →* L^×`, `restrictRep Λ W` is a representation `W` over `L` with scalars restricted to
  `Λ`, and `baseChangeRep L M` is `L ⊗_Λ M` (module
  `Langlands.Representation.Finite.CyclicTwistAdditive`, namespace
  `Langlands.FiniteRep.CyclicTwist`).
- `ℚ̄_ℓ` is `PadicAlgCl ℓ`, `E` a finite extension of `ℚ_ℓ` inside it and `𝒪_E` its ring of
  integers `PadicAlgCl.integers ℓ E`; `unitsMatrixRep` is the representation on `L^n` through a
  homomorphism into invertible matrices (module
  `Langlands.Correspondence.Laumon.LisseLatticeReductionProof`).
- `K(X)` is the function field of `X`, `K(X)^sep` its separable closure, and
  `curveGenericPoint X.left U : Spec K(X) ⟶ U` the generic point of `U`.

## Contents

Restriction of scalars (for fields `Λ`, `L` with `[Algebra Λ L]`, a finite group `P` and a Galois
cover `c` of a scheme `V` with group `P`):

- `equivariantSectionsRestrictScalarsEquiv c Λ L W W'`: the `Λ`-linear identification of the
  equivariant sections over `W'` with values in `restrictRep Λ W` and the equivariant sections
  with values in `W`, with scalars restricted to `Λ`.
- `equivariantModulePresheafRestrictScalarsIso c Λ L W`: the same identification of presheaves.
- `associatedModuleRestrictScalarsIso c Λ L W`: the sheaf attached to `restrictRep Λ W` is
  isomorphic to the restriction of scalars to `Λ` of the sheaf of `L`-modules attached to `W`.
- `torsionCompactEulerCharacteristic_associatedModule_restrictRep c Λ L f W`: for `Λ` finite and
  `f : V ⟶ Spec k` with `[HasCompactification f]`,
  `χ_c^Λ(F_{restrictRep Λ W}) = [L : Λ] · χ_c^L(F_W)`, where `[L : Λ]` is
  `Module.finrank Λ L`.

Additivity:

- `torsionCompactEulerCharacteristic_associatedModule_add c Λ f hΛ S hS h₂`: for `Λ` finite,
  `f : V ⟶ Spec k` locally of finite type with `[HasCompactification f]`,
  `ringChar Λ ≠ ringChar k`, and a short exact sequence `S` of representations of `P` over `Λ`
  whose middle term is finite-dimensional, `χ_c^Λ(F_{S.X₂}) = χ_c^Λ(F_{S.X₁}) + χ_c^Λ(F_{S.X₃})`.

Monodromy:

- `exists_point_monodromy c η`: for a Galois cover `c` of `V` with group `P`, a morphism
  `η : Spec K ⟶ V` from the spectrum of a field and a separably closed extension `Ω` of `K`, there
  are `x : Spec Ω ⟶ c.P` with `x ≫ c.π = Spec Ω ⟶ Spec K ⟶ V` and a homomorphism
  `ψ : Gal(Ω/K) →* P` with `Spec(σ⁻¹) ≫ x = x ≫ c.smul (ψ σ)` for every `σ`.

Characters and lattice reductions:

- `scalarMatrixUnits L : L^× →* GL_1(L)`, the scalar `1 × 1` matrices, and
  `scalarMatrixUnits_val`: the single entry of the matrix of `t` is `t`.
- `lineRepIsoUnitsMatrixRep L χ`: for a group `G` and `χ : G →* L^×`, `lineRep χ` is isomorphic to
  `unitsMatrixRep` of the scalar matrices of `χ`.
- `isLatticeReduction_unitsMatrixRep`: let `L` be a finite field, `x` and `ψ : Gal(K(X)^sep/K(X))
  →* Q` as in `exists_point_monodromy` for `η = curveGenericPoint X.left U`, `a : Q →* 𝒪_E^×`,
  `φ : 𝒪_E →+* L`, and `F` a lisse `ℓ`-adic sheaf on `U` with a basis vector `b` of its generic
  monodromy on which `σ` acts by `a (ψ σ)`. Then `F_N` for `N` the scalar matrices of `φ ∘ a` is a
  lattice reduction of `F` (`IsLatticeReduction L U ℓ F F_N`).
- `torsionCompactEulerCharacteristic_unitsMatrixRep_twist L k X U ℓ c E φ hLat hTw a α`: given
  the two hypotheses `hLat` and `hTw`, for `Q` cyclic with `c.P` connected, `L` finite,
  `ringChar k ≠ ℓ`, `a : Q →* 𝒪_E^×` and `α : Q ≃* Q`, the sheaves attached to the scalar matrices
  of `φ ∘ a ∘ α` and of `φ ∘ a` have the same `χ_c^L`.
- `torsionCompactEulerCharacteristic_lineRep_twist L k X U ℓ c E φ hLat hTw a χ ha α`: under the
  same hypotheses, if `χ : Q →* L^×` satisfies `φ (a q) = χ q` for all `q`, then
  `χ_c^L(F_{lineRep (χ ∘ α)}) = χ_c^L(F_{lineRep χ})`.

The reduction:

- `cyclicGaloisCoverCompactEulerTwist_of_lattice hLat hTw`:
  `LatticeReductionEulerCharacteristicStatement` and `CyclicGaloisCoverLisseTwistStatement` imply
  `CyclicGaloisCoverCompactEulerTwistStatement`.
- `CyclicGaloisCoverCompactEulerTwistReductionStatement`: the Prop
  `LatticeReductionEulerCharacteristicStatement → CyclicGaloisCoverLisseTwistStatement →
  CyclicGaloisCoverCompactEulerTwistStatement` (all in universe `u`).
- `cyclicGaloisCoverCompactEulerTwistReduction`: its proof.

## Proofs

`associatedModuleRestrictScalarsIso`: an equivariant section with values in `restrictRep Λ W` is
the same function as one with values in `W`; the identification is `Λ`-linear and natural, so it
is an isomorphism of presheaves, hence of sheaves (`fullyFaithfulSheafToPresheaf`). It is
composed with the identifications of the attached sheaves with the sheaves of equivariant sections
(`associatedModuleFunctorOverObjIso`, module
`Langlands.Correspondence.Laumon.GaloisCoverEquivariantSheaf`). The Euler characteristic formula
follows from it by `torsionCompactEulerCharacteristic_congr` and
`torsionCompactEulerCharacteristic_restrictScalars` (module
`Langlands.Correspondence.Laumon.TorsionCompactRestrictScalars`).

`torsionCompactEulerCharacteristic_associatedModule_add`: the representations in `S` are finite
sets, the functor `N ↦ F_N` is exact (`galoisCover_associatedModule_exact`), so it carries `S` to a
short exact sequence of sheaves; these are finite locally constant
(`isFiniteLocallyConstantSheaf_associatedModule`) and hence constructible, and
`torsionCompactEulerCharacteristic_add` (module
`Langlands.Correspondence.Laumon.TorsionCompactEulerAdditivity`) applies.

`exists_point_monodromy`: the cover is surjective and étale, so the point `Spec Ω ⟶ V` lifts to
`x : Spec Ω ⟶ c.P` (`Scheme.exists_fac_of_etale_of_isSepClosed`). For `σ ∈ Gal(Ω/K)`,
`Spec(σ⁻¹) ≫ x` lies above the same point, and the points of `c.P` above it form a `P`-torsor
(weil-conjectures, `exists_fiber_map_smulHom` and `eq_of_fiber_map_smulHom_eq`), so
`Spec(σ⁻¹) ≫ x = x ≫ c.smul g` for a unique `g =: ψ σ`. Uniqueness, together with
`c.one_smul` and `c.mul_smul` (`c.smul (g h) = c.smul h ≫ c.smul g`), makes `ψ` a homomorphism.

`isLatticeReduction_unitsMatrixRep`: the witnesses of `IsLatticeReduction` are `E`, `φ`, `n = 1`,
the basis `b` of the generic monodromy of `F`, the basis `torsionGenericBasis` of the generic
Galois module of `F_N` (evaluation at `x`), and the matrices `A σ = (a (ψ σ))`. The matrix of `σ`
on `F` is the image of `A σ` by hypothesis. On `F_N`, `toMatrix_torsionGenericBasis` (module
`Langlands.Correspondence.Laumon.LisseLatticeReductionProof`) computes the matrix of `σ` as the
matrix of `ψ σ` in `N`, using `Spec(σ) ≫ x = x ≫ c.smul (ψ σ)⁻¹`, which is the monodromy relation
for `σ⁻¹`; this is `φ (A σ)`.

`torsionCompactEulerCharacteristic_unitsMatrixRep_twist`: choose `x` and `ψ` by
`exists_point_monodromy` at the generic point of `U`, and let `θ : Q →* ℚ̄_ℓ^×` be `a` followed by
the inclusion `𝒪_E → ℚ̄_ℓ`. `CyclicGaloisCoverLisseTwistStatement` gives rank-one lisse sheaves
`F` and `F'` with generic monodromy `θ ∘ ψ` and `θ ∘ α ∘ ψ` and equal `ℓ`-adic compactly supported
Euler characteristics. By `isLatticeReduction_unitsMatrixRep` the sheaves attached to the scalar
matrices of `φ ∘ a` and of `φ ∘ a ∘ α` are lattice reductions of `F` and of `F'`, and
`LatticeReductionEulerCharacteristicStatement` identifies their `χ_c^L` with the Euler
characteristics of `F` and `F'`. The lemma `torsionCompactEulerCharacteristic_lineRep_twist`
transports this along `lineRepIsoUnitsMatrixRep`.

`cyclicGaloisCoverCompactEulerTwist_of_lattice`: let `ℓ = ringChar Λ`, a prime different from
`char k`, and

`f(V) = χ_c^Λ(F_{Rep.res α V}) - χ_c^Λ(F_V)`

for representations `V` of `Q` over `Λ`, with values in `ℝ`. It is additive on short exact
sequences of finite-dimensional representations (`IsAdditive`): apply
`torsionCompactEulerCharacteristic_associatedModule_add` to a short exact sequence and to its
restriction along `α`, which is short exact (`Rep.shortExact_res`).

`CyclotomicResidueLift.exists_isPrimitiveRoot` (module
`Langlands.Correspondence.Laumon.CyclotomicResidueLift`) gives a finite extension `L` of `Λ`, a
finite extension `E` of `ℚ_ℓ`, `φ : 𝒪_E →+* L` and `ω ∈ 𝒪_E` with `ω^{|Q|} = 1` and `φ ω` a
primitive `|Q|`-th root of unity; in particular `X^{|Q|} - 1` splits over `L`. The function
`g(W) = f(restrictRep Λ W)` on representations of `Q` over `L` is additive
(`isAdditive_restrict`). For a character `χ : Q →* L^×`, `CyclotomicResidueLift.exists_lift`
writes `χ = φ ∘ a` with `a : Q →* 𝒪_E^×`, and

`g(lineRep χ) = [L : Λ] · (χ_c^L(F_{lineRep (χ ∘ α)}) - χ_c^L(F_{lineRep χ})) = 0`

by `torsionCompactEulerCharacteristic_associatedModule_restrictRep` and
`torsionCompactEulerCharacteristic_lineRep_twist`. Since `X^{|Q|} - 1` splits over `L`, an
additive function vanishing on all lines vanishes on every finite-dimensional representation
(`eq_zero_of_forall_lineRep`), so `g(L ⊗_Λ M) = 0`. The restriction of scalars of `L ⊗_Λ M` is
the product of `[L : Λ]` copies of `M` (`restrictBaseChangeIso`), and `f` is additive on finite
products (`sum_piRep`), so `[L : Λ] · f(M) = 0`. As `[L : Λ] > 0`, `f(M) = 0`, which is the twist
invariance for `M`.

## Origin

The finite-coefficient twist invariance uses the reduction method of Raynaud's proof of
Lemme 2. Raynaud obtains formula (3) for constant `𝔽_ℓ` coefficients on a proper Galois cover
by reducing the `ℓ`-adic character identity (4) modulo `ℓ`. By remark (a), two `ℤ_ℓ[G]`-modules
that are free over `ℤ_ℓ` and become isomorphic over `ℚ_ℓ[G]` have reductions with the same
class in `K(𝔽_ℓ[G])`. The proof here applies lattice reduction to the rank-one sheaves of
characters after splitting a representation into lines over an extension of `Λ` containing
the `|Q|`-th roots of unity.

## Sources

- M. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), §4, Lemme 2, p. 134, remark (a) and
  formula (3), p. 135, and formula (4) and its reduction modulo `ℓ`, p. 136.
