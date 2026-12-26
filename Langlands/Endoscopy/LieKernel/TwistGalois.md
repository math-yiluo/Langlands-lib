# Galois conjugates of a twist and their differentials

Let `F ⊆ K` be fields, `σ ∈ Aut(K/F)`, and `G`, `S` group schemes over `Spec F`. For a
homomorphism `f : G_K ⟶ S_K` of base changes along `Spec K → Spec F`, its Galois conjugate
`descentConjugate f` is `f` transported along `Spec σ`: the base change of `f` along
`Spec σ : Spec K → Spec K`, composed on both sides with the canonical identifications
`(M_K)_σ ≅ M_K` (`descentBaseChangeIso`). The module shows how the conjugate of an
isomorphism `φ : G_K ≅ S_K` behaves when the group isomorphism `ψ : G(K) ≃* S(K)` it induces
on `K`-points satisfies the cocycle-type identity `ψ(σ z) = c σ(ψ z) c⁻¹` for a fixed
`c ∈ S(K)`: the conjugate of `φ` is `φ` followed by the inner automorphism of `c⁻¹`, and on
Lie algebras `Ad(c⁻¹) (dφ (σ x)) = σ (dφ x)`. This is the infinitesimal form of the
statement that an inner twist is Galois equivariant up to the inner automorphisms given by
its cocycle.

Here `σ` acts on `M(K)` by `GaloisPoint.conjugate F K M σ` (functoriality of points in the
coefficient algebra), on the sections of `M_K → Spec K` by `rationalConjugate F K M σ`, and
on `Lie(M)(K)` by `lieKernelMapLinear M σ.toAlgHom`. The point identification `ψ ↔ φ` is
the compatibility of `IsBaseChangePointIso`, written as the hypothesis `hψ`.

## Declarations

For `f : G_K ⟶ H_K` and a section `x` of `G_K`, applying the conjugate of `f` to `σ x`
gives `σ (f x)` by `TwistedElliptic.map_descentConjugate_rationalConjugate` in
[InnerAction](../../Stabilization/TwistedElliptic/InnerAction.md).
The inverse of `baseChangeCoeffEquiv F K M` is `Weighted.GeometricLie.sectionOver K`
by `DiagramGeometricClassProof.baseChangeCoeffEquiv_symm_eq_sectionOver` in
[DiagramGeometricClassProof](../Weighted/DiagramGeometricClassProof.md).

- `basePoints_rationalConjugate` shows that `TransferFactor.basePoints` intertwines `rationalConjugate` on
  sections with `GaloisPoint.conjugate` on `K`-points.
- `descentConjugate_eq_comp_innerIso`: let `K` be algebraically closed, `S` affine, `G` and
  `S` of finite type over `F`, and `G_K` reduced. If `φ : G_K ≅ S_K` induces `ψ` on
  `K`-points and `ψ(σ z) = c σ(ψ z) c⁻¹` for all `z ∈ G(K)`, then the conjugate of `φ` is
  `φ ≫ Int(c⁻¹)`, where `Int(c⁻¹)` is the inner automorphism of `S_K` given by the section
  `sectionOver K c⁻¹`.
- `adjoint_baseChangeIsoDifferential_galois`: under the same hypotheses, with `G` also
  affine, for every `x ∈ Lie(G)(K)`,
  `Ad(c⁻¹) (dφ (σ x)) = σ (dφ x)`, where `dφ` is `Lie.baseChangeIsoDifferential F K φ`.

## Proof

The private lemma `map_conjugate_on_points` gives the section identity for a functor `D` with
identifications `D A ≅ A` and `D B ≅ B` and maps `s` on points described by `D`
(`s (f t) = (D f ≫ i) (τ t)` for a fixed map `τ` of sections): the identity case `f = 𝟙`
describes `s` itself, and the identity follows by cancelling `i_A⁻¹` against `i_A`. It is
applicable to base change along `Spec σ`, where the description of
`rationalConjugate` comes from `rationalConjugate_eq_of_fst` and
`baseChangeSectionHom_comp_descent_fst`: a section of `M_K` is determined by its projection to
`M`, and the conjugate section has the projection of the original one precomposed with
`Spec σ`.

The formula `TransferFactor.basePoints_eq_baseChangeCoeffEquiv'` of
[TorusConjugationDescent](../TransferFactor/TorusConjugationDescent.md) identifies
`TransferFactor.basePoints F K M` on each section with `baseChangeCoeffEquiv F K M`.
Thus `basePoints_rationalConjugate` follows from `baseChangeCoeffEquiv_rationalConjugate`.

For `descentConjugate_eq_comp_innerIso`, two homomorphisms `G_K ⟶ S_K` agree as soon as they
agree on the sections of `G_K` over `Spec K` (`hom_ext_of_basePoints`). Every section is a
conjugate `σ q`, since `rationalConjugate` is bijective. By
`map_descentConjugate_rationalConjugate`, the conjugate of `φ` sends `σ q` to `σ (φ q)`. On the
other side, `comp_innerIso_hom` and `constantPoint_base` write the image of `σ q` under
`φ ≫ Int(c⁻¹)` as `sectionOver K c⁻¹ · φ(σ q) · (sectionOver K c⁻¹)⁻¹`. Applying the
injective `TransferFactor.basePoints F K S` and moving through `basePoints_sectionOver`,
`basePoints_rationalConjugate` and `basePoints_comp_iso` (which turns `φ` into `ψ`),
both sides become expressions in `ψ`, `σ` and `c`, and the hypothesis on `ψ` turns one into
the other up to a group identity.

For the tangent identity, write `x` as the image of an element of `Lie(G_K)(K)` under
`Lie.kernelBaseChangeLinearEquiv`. The Library lemma
`targetMapLinear_descentConjugate_baseChangeGaloisEquiv` says that the tangent map of the
conjugate of `φ` intertwines the Galois actions on the Lie algebras of `G_K` and `S_K`.
Substituting `φ ≫ Int(c⁻¹)` for the conjugate, the tangent map of the composite is the
composite of the tangent maps (`Lie.targetMapLinear_comp`), the tangent map of `Int(c⁻¹)` is
the adjoint action of its constant point (`Lie.targetMapLinear_innerIso`), and the comparison
`Lie.kernelBaseChangeLinearEquiv` carries this adjoint action to `Ad(c⁻¹)`
(`Lie.kernelBaseChangeLinearEquiv_adjoint` and
`Weighted.GeometricLie.affineBaseChangeEquiv_constantPoint_sectionOver`) and the Galois
actions on the Lie algebras of the base changes to `lieKernelMapLinear _ σ.toAlgHom`
(`Lie.baseChangeGaloisEquiv_apply`). What remains is the claimed identity, by
`Lie.baseChangeIsoDifferential_apply`.
