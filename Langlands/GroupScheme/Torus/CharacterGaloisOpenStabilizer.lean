import Langlands.GroupScheme.Torus.WeilProductRestrictionFactorization
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Mathlib.FieldTheory.KrullTopology

/-! # Open stabilizers of the Galois action on the characters of a torus

For a torus `T` over a field `F` and a separable closure `K` of `F`, the fixing subgroup of a
finite subextension of `K / F` acts trivially on the character lattice `X^*(T_K)`. Hence the
stabilizer of a character is open in the Krull topology on `Gal(K/F)`, and, for a homomorphism
`q : W → Gal(K/F)` with dense image (as for the Weil group), the `Gal(K/F)`-orbit of a character
is its `W`-orbit.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

namespace Langlands.GroupScheme

universe u

namespace characterLattice

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- For a torus `T` over `F` and a separable closure `K` of `F`, there is an intermediate field
`E` of `K / F`, finite over `F`, whose fixing subgroup acts trivially on `X^*(T_K)`. -/
theorem exists_finiteDimensional_galoisRepresentation_eq_self [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ g ∈ E.fixingSubgroup,
        ∀ χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T),
          galoisRepresentation F K T g χ = χ := by
  obtain ⟨K', _, _, _, _, hsplit⟩ := torusFiniteGaloisSplitting F T.toGrp hT
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let φ : K' →ₐ[F] K := IsSepClosed.lift
  let e : K' ≃ₐ[F] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  have hfin : FiniteDimensional F φ.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
  have hB : IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap F φ.fieldRange)).obj T).toGrp := by
    let c : Spec (CommRingCat.of φ.fieldRange) ⟶ Spec (CommRingCat.of K') :=
      Spec.map (CommRingCat.ofHom e.toRingHom)
    have hc : c ≫ Spec.map (CommRingCat.ofHom (algebraMap F K')) =
        algebraBaseMap F φ.fieldRange := by
      simp only [c, algebraBaseMap, ← Spec.map_comp]
      congr 1
      ext x
      exact congrArg Subtype.val (e.commutes x)
    rw [← hc]
    exact IsSplitTorus.of_iso
      (GroupScheme.baseChangeCompIso (Spec.map (CommRingCat.ofHom (algebraMap F K'))) c T.toGrp)
      (hsplit.baseChange c)
  exact ⟨φ.fieldRange, hfin, fun g hg χ =>
    WeilProductRestriction.galoisRepresentation_eq_self_of_mem_fixingSubgroup T _ hB hg χ⟩

/-- For a torus `T` over `F`, a separable closure `K` of `F` and characters `χ`, `ψ` of `T_K`, the
set of `σ ∈ Gal(K/F)` with `σ χ = ψ` is open in the Krull topology. For `ψ = χ` it is the
stabilizer of `χ`. -/
theorem isOpen_setOf_galoisRepresentation_eq [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (χ ψ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    IsOpen {σ : K ≃ₐ[F] K | galoisRepresentation F K T σ χ = ψ} := by
  obtain ⟨E, hE, hfix⟩ := exists_finiteDimensional_galoisRepresentation_eq_self (K := K) T hT
  rw [isOpen_iff_forall_mem_open]
  intro τ hτ
  refine ⟨τ • (E.fixingSubgroup : Set (K ≃ₐ[F] K)), ?_, E.fixingSubgroup_isOpen.leftCoset τ,
    ⟨1, E.fixingSubgroup.one_mem, mul_one τ⟩⟩
  rintro _ ⟨g, hg, rfl⟩
  change galoisRepresentation F K T (τ * g) χ = ψ
  rw [map_mul, Module.End.mul_apply, hfix g hg χ]
  exact hτ

/-- For a torus `T` over `F`, a separable closure `K` of `F` and a homomorphism
`q : W → Gal(K/F)` with dense image in the Krull topology, the `Gal(K/F)`-orbit of a character
`χ` of `T_K` is its `W`-orbit: every `σ χ` is `q(w) χ` for some `w ∈ W`. -/
theorem exists_galoisRepresentation_eq_of_denseRange [IsSepClosure F K] {W : Type*} [Group W]
    {q : W →* (K ≃ₐ[F] K)} (hq : DenseRange q)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) (σ : K ≃ₐ[F] K)
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    ∃ w : W, galoisRepresentation F K T (q w) χ = galoisRepresentation F K T σ χ :=
  hq.exists_mem_open
    (isOpen_setOf_galoisRepresentation_eq T hT χ (galoisRepresentation F K T σ χ)) ⟨σ, rfl⟩

end characterLattice

end Langlands.GroupScheme
