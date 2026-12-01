import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionBoundaryRestriction
import Langlands.Correspondence.Laumon.LadicSwanIntegral
import Langlands.LinearAlgebra.FiniteMatrixGroupFixedSpace
import Langlands.Correspondence.Laumon.BoundaryMonodromyRestriction
import Langlands.Correspondence.Laumon.FieldMonodromyLadic
import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut
import Langlands.Correspondence.Laumon.FiniteInertiaPositiveBreakModelProof
import Langlands.Representation.Smooth.FixedVectors.Definitions
import Langlands.LocalField.LaurentSeries

/-!
# A lattice reduction of a lisse sheaf has the same Swan conductors

`latticeReductionSwan` proves `LatticeReductionSwanStatement`: if `F₀` is the reduction of a
lattice of a lisse `ℓ`-adic sheaf `F` (`IsLatticeReduction`), the Swan conductor
`torsionCompletionSwan Λ F₀ D` of the local Galois module of `F₀` at a place `Q` is the Swan
conductor `completionSwan U ℓ F D` of the local monodromy of `F` at `Q`.

Both Swan conductors are integrals over `v > 0` of the codimension of the vectors fixed by the
upper ramification group `G^v` (`ladicSwan_eq_integral` for `F`, the definition of
`torsionCompletionSwan` for `F₀`). For `v > 0`, `G^v` acts on both through the same finite group
`S` of matrices over `𝒪_E`, of order a power of the residue characteristic `p ≠ ℓ`, and the
fixed spaces of `S` over `ℚ̄_ℓ` and over `Λ` have the same dimension
(`Langlands.FiniteMatrixGroup.finrank_fixedSpace_eq`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Module Matrix ValuativeRel MeasureTheory
open Langlands.FiniteImageSplitting (mem_fixedVectors_iff)
open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup)

namespace Langlands.Henniart.Laumon

section Coordinates

variable {G : Type*} [Group G] {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {R : Type*} [CommRing R] {n : ℕ}

/-- **Fixed vectors in coordinates.** If `g` acts on `V` by the matrix `ψ (A g)` in a basis `b`,
for a monoid homomorphism `A` to matrices over `R` and a ring homomorphism `ψ : R →+* k`, the
vectors fixed by a subgroup `H` correspond under `b` to the coordinate vectors fixed by the
matrix group `A(H)`. -/
theorem finrank_fixedVectors_eq_finrank_fixedSpace (ρ : Representation k G V)
    (b : Basis (Fin n) k V) (A : G →* Matrix (Fin n) (Fin n) R) (ψ : R →+* k)
    (hA : ∀ g, LinearMap.toMatrix b b (ρ g) = (A g).map ψ) (H : Subgroup G) :
    finrank k (fixedVectors ρ H) =
      finrank k (FiniteMatrixGroup.fixedSpace ψ (H.map A.toHomUnits)) := by
  have key : ∀ g y, (A g).map ψ *ᵥ y = b.equivFun (ρ g (b.equivFun.symm y)) := by
    intro g y
    have h := LinearMap.toMatrix_mulVec_repr b b (ρ g) (b.equivFun.symm y)
    rwa [hA, ← Basis.equivFun_apply, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] at h
  have hmap : (fixedVectors ρ H).map (b.equivFun : V →ₗ[k] Fin n → k) =
      FiniteMatrixGroup.fixedSpace ψ (H.map A.toHomUnits) := by
    ext y
    rw [Submodule.mem_map_equiv, mem_fixedVectors_iff, FiniteMatrixGroup.mem_fixedSpace]
    constructor
    · intro h s hs
      obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hs
      rw [MonoidHom.coe_toHomUnits, key, h g hg, LinearEquiv.apply_symm_apply]
    · intro h g hg
      apply b.equivFun.injective
      rw [← key, LinearEquiv.apply_symm_apply]
      exact h _ (Subgroup.mem_map_of_mem _ hg)
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-- A map `G → Matrix n n R` whose images under an injective ring homomorphism are the matrices
of a representation in a basis is a monoid homomorphism. -/
def matrixHomOfToMatrix (ρ : Representation k G V) (b : Basis (Fin n) k V)
    (A : G → Matrix (Fin n) (Fin n) R) (ψ : R →+* k) (hψ : Function.Injective ψ)
    (hA : ∀ g, LinearMap.toMatrix b b (ρ g) = (A g).map ψ) :
    G →* Matrix (Fin n) (Fin n) R where
  toFun := A
  map_one' := by
    apply Matrix.map_injective hψ
    change (A 1).map ψ = (1 : Matrix (Fin n) (Fin n) R).map ψ
    rw [← hA, map_one, LinearMap.toMatrix_one, Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  map_mul' g h := by
    apply Matrix.map_injective hψ
    change (A (g * h)).map ψ = (A g * A h).map ψ
    rw [← hA, map_mul, LinearMap.toMatrix_mul, hA, hA, Matrix.map_mul]

/-- The matrix of an endomorphism in a basis transported along a linear equivalence that
intertwines it with a second endomorphism is the matrix of the second one in the original
basis. -/
theorem toMatrix_basis_map {ι : Type*} [Fintype ι] [DecidableEq ι] {V' : Type*}
    [AddCommGroup V'] [Module k V'] (b : Basis ι k V) (e : V ≃ₗ[k] V') (f : V →ₗ[k] V)
    (f' : V' →ₗ[k] V') (h : ∀ x, f' (e x) = e (f x)) :
    LinearMap.toMatrix (b.map e) (b.map e) f' = LinearMap.toMatrix b b f := by
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Basis.map_apply, Basis.map_repr,
    LinearEquiv.trans_apply, h, LinearEquiv.symm_apply_apply]

end Coordinates

section Main

open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)
open Langlands.Ramification.Local (localWildInertia)

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem latticeReductionSwan : LatticeReductionSwanStatement.{u} := by
  intro C _ U _ W _ Q D ℓ _ hℓK Λ _ _ F F₀ hLR
  obtain ⟨E, hE, φ, n, b, b₀, A, hA⟩ := hLR
  -- The prime `ℓ` is invertible in the residue field of `κ((t))`.
  have hℓQ : ((ℓ : ℕ) : placeDecompositionField C W Q) ≠ 0 := by
    intro h
    apply hℓK
    apply (algebraMap C.functionField (placeDecompositionField C W Q)).injective
    rw [map_natCast, h, map_zero]
  have hℓt : ((ℓ : ℕ) : LaurentSeries D.κ) ≠ 0 := by
    intro h
    apply hℓQ
    apply D.ι₀.injective
    rw [map_natCast, h, map_zero]
  have hℓκ : ((ℓ : ℕ) : D.κ) ≠ 0 := by
    intro h
    apply hℓt
    rw [← map_natCast (algebraMap D.κ (LaurentSeries D.κ)), h, map_zero]
  have hℓ : ((ℓ : ℕ) : 𝓀[LaurentSeries D.κ]) ≠ 0 := by
    intro h
    apply hℓκ
    have h' := congrArg (Langlands.LocalField.Laurent.residueEquiv D.κ) h
    rwa [map_natCast, map_zero] at h'
  -- Notation.
  let r : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q) →*
      Gal(SeparableClosure C.functionField/C.functionField) :=
    AlgEquiv.restrictScalarsHom C.functionField
  let f : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q) →*
      Gal(SeparableClosure (LaurentSeries D.κ)/LaurentSeries D.κ) :=
    D.φ.symm.toMulEquiv.toMonoidHom
  have hfφ : ∀ x, f x = D.φ.symm x := fun _ ↦ rfl
  let ψ₁ : PadicAlgCl.integers ℓ E →+* PadicAlgCl ℓ :=
    (algebraMap E (PadicAlgCl ℓ)).comp (PadicAlgCl.integers ℓ E).subtype
  have hψ₁ : Function.Injective ψ₁ :=
    (algebraMap E (PadicAlgCl ℓ)).injective.comp Subtype.val_injective
  let Am : Gal(SeparableClosure C.functionField/C.functionField) →*
      Matrix (Fin n) (Fin n) (PadicAlgCl.integers ℓ E) :=
    matrixHomOfToMatrix (genericMonodromy C U ℓ F).representation b A ψ₁ hψ₁ fun g ↦ (hA g).1
  have hAm : ∀ g, LinearMap.toMatrix b b ((genericMonodromy C U ℓ F).representation g) =
      (Am g).map ψ₁ := fun g ↦ (hA g).1
  have hAm₀ : ∀ g, LinearMap.toMatrix b₀ b₀ ((torsionGenericMonodromy Λ U F₀).ρ g) =
      (Am g).map φ := fun g ↦ (hA g).2
  -- The local torsion module is the generic one, restricted along `r`.
  have he : ∀ h m, torsionBoundaryModuleAddEquiv Λ F₀ Q
      (((torsionBoundaryModule Λ F₀ Q).ρ h).asHom.hom m) =
      (torsionGenericMonodromy Λ U F₀).ρ (r h) (torsionBoundaryModuleAddEquiv Λ F₀ Q m) :=
    torsionBoundaryModuleAddEquiv_ρ Λ F₀ Q
  -- The boundary monodromy in the basis transported from `b`.
  let eL : (boundaryMonodromy C U ℓ W F Q) ≃ₗ[PadicAlgCl ℓ] (genericMonodromy C U ℓ F) :=
    (boundaryMonodromyRestrictionEquiv C U ℓ W F Q).toLinearEquiv
  have heL : ∀ h x, eL ((boundaryMonodromy C U ℓ W F Q).representation h x) =
      (genericMonodromy C U ℓ F).representation (r h) (eL x) := fun h x ↦
    Representation.IntertwiningMap.isIntertwining _ _
      (boundaryMonodromyRestrictionEquiv C U ℓ W F Q).toIntertwiningMap h x
  let b' : Basis (Fin n) (PadicAlgCl ℓ) (boundaryMonodromy C U ℓ W F Q) := b.map eL.symm
  have hA' : ∀ h, LinearMap.toMatrix b' b' ((boundaryMonodromy C U ℓ W F Q).representation h) =
      ((Am.comp r) h).map ψ₁ := by
    intro h
    refine Eq.trans (toMatrix_basis_map b eL.symm _ _ fun x ↦ ?_) (hAm (r h))
    apply eL.injective
    exact (heL h _).trans ((congrArg _ (eL.apply_symm_apply x)).trans
      (eL.apply_symm_apply _).symm)
  have hBn : finrank (PadicAlgCl ℓ) (boundaryMonodromy C U ℓ W F Q) = n :=
    (finrank_eq_card_basis b').trans (Fintype.card_fin n)
  have hA₀ : ∀ h, LinearMap.toMatrix b₀ b₀
      (((torsionGenericMonodromy Λ U F₀).ρ.comp r) h) = ((Am.comp r) h).map φ :=
    fun h ↦ hAm₀ (r h)
  clear_value b' eL Am ψ₁ r
  -- The hypotheses of `ladicSwan_eq_integral`.
  have hc : IsLadicContinuous ℓ (boundaryMonodromy C U ℓ W F Q) :=
    isLadicContinuous_fieldMonodromyRepresentation ℓ
      (fieldGaloisToAut_isHomeomorph _ _).continuous _
  have hd : IsLadicDefinedOverFiniteExtension ℓ (boundaryMonodromy C U ℓ W F Q) :=
    isLadicDefinedOverFiniteExtension_fieldMonodromyRepresentation ℓ
      (fieldGaloisToAut_isHomeomorph _ _) _
  have hf : Topology.IsEmbedding f := D.φ.symm.toHomeomorph.isEmbedding
  have hP : localWildInertia (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) ≤
      f.range := fun x _ ↦ ⟨D.φ x, D.φ.symm_apply_apply x⟩
  rw [completionSwan, ladicSwan_eq_integral hℓ hf hP _ hc hd, torsionCompletionSwan]
  clear_value f
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv' : (0 : ℝ) < v := hv
  let H' := (localAbsoluteUpperRamificationGroup (LaurentSeries D.κ)
    (SeparableClosure (LaurentSeries D.κ)) v).comap f
  let S := H'.map (Am.comp r).toHomUnits
  -- The matrix group `S` is finite.
  have hSfin : (S : Set (Matrix (Fin n) (Fin n) (PadicAlgCl.integers ℓ E))ˣ).Finite := by
    have himg := (finite_image_upper hℓ hf hP _ hc hd hv').image (LinearMap.toMatrix b' b')
    refine Set.Finite.of_finite_image (f := fun s : (Matrix (Fin n) (Fin n)
      (PadicAlgCl.integers ℓ E))ˣ ↦ (s : Matrix (Fin n) (Fin n) _).map ψ₁) (himg.subset ?_)
      fun s _ t _ hst ↦ Units.ext (Matrix.map_injective hψ₁ hst)
    rintro _ ⟨s, hs, rfl⟩
    have hs' : s ∈ S := hs
    have hmem := (Subgroup.mem_map (f := (Am.comp r).toHomUnits) (K := H')).mp hs'
    obtain ⟨h, hmem'⟩ := hmem
    obtain ⟨hh, hsh⟩ := hmem'
    subst hsh
    refine ⟨(boundaryMonodromy C U ℓ W F Q).representation h, ⟨h, hh, rfl⟩, ?_⟩
    exact hA' h
  have : Finite S := hSfin.to_subtype
  -- `S` is a `p`-group, `p` the residue characteristic.
  obtain ⟨p, hpdef⟩ : ∃ p, ringChar 𝓀[LaurentSeries D.κ] = p := ⟨_, rfl⟩
  have hp : Fact p.Prime := ⟨hpdef ▸ CharP.prime_ringChar _⟩
  have hSp : IsPGroup p S := by
    rintro ⟨s, hs⟩
    obtain ⟨h, hh, hsh⟩ := (Subgroup.mem_map (f := (Am.comp r).toHomUnits) (K := H')).mp hs
    subst hsh
    obtain ⟨a, ha⟩ :=
      exists_pow_eq_one_of_mem_upper hℓ hf hP _ hc hd hv' (Subgroup.mem_comap.mp hh)
    rw [hpdef] at ha
    have hrep : (boundaryMonodromy C U ℓ W F Q).representation (h ^ p ^ a) = 1 :=
      (map_pow (boundaryMonodromy C U ℓ W F Q).representation h (p ^ a)).trans ha
    have hpow : (Am.comp r) (h ^ p ^ a) = 1 := by
      apply Matrix.map_injective hψ₁
      calc ((Am.comp r) (h ^ p ^ a)).map ψ₁
          = LinearMap.toMatrix b' b'
              ((boundaryMonodromy C U ℓ W F Q).representation (h ^ p ^ a)) := (hA' _).symm
        _ = LinearMap.toMatrix b' b' 1 := congrArg _ hrep
        _ = 1 := LinearMap.toMatrix_one _
        _ = (1 : Matrix (Fin n) (Fin n) _).map ψ₁ :=
          (Matrix.map_one _ (map_zero ψ₁) (map_one ψ₁)).symm
    have hu : (Am.comp r).toHomUnits (h ^ p ^ a) = 1 := Units.ext hpow
    refine ⟨a, Subtype.ext ?_⟩
    rw [SubgroupClass.coe_pow]
    exact (map_pow (Am.comp r).toHomUnits h (p ^ a)).symm.trans hu
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hSp
  -- The order of `S` is invertible in `ℚ̄_ℓ` and in `Λ`.
  have hpℓ : ℓ.Coprime p := by
    refine (Nat.coprime_primes (Fact.out : ℓ.Prime) hp.out).mpr fun h ↦ hℓ ?_
    rw [h, ← hpdef]
    exact ringChar.Nat.cast_ringChar
  have hpΛ : (p : Λ) ≠ 0 := by
    have hu : IsUnit ((p : ℕ) : ℤ_[ℓ]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hpℓ)
    have hu' := (hu.map (PadicAlgCl.integersPadicIntHom ℓ E)).map φ
    rw [map_natCast, map_natCast] at hu'
    exact hu'.ne_zero
  have hS₁ : (Nat.card S : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hS₂ : (Nat.card S : Λ) ≠ 0 := by
    rw [hk, Nat.cast_pow]
    exact pow_ne_zero _ hpΛ
  -- Both sides in coordinates.
  have hℓdim : finrank (PadicAlgCl ℓ)
      (fixedVectors (boundaryMonodromy C U ℓ W F Q).representation H') =
      finrank (PadicAlgCl ℓ) (FiniteMatrixGroup.fixedSpace ψ₁ S) :=
    finrank_fixedVectors_eq_finrank_fixedSpace _ b' (Am.comp r) ψ₁ hA' H'
  have hΛdim : finrank Λ (fixedVectors ((torsionGenericMonodromy Λ U F₀).ρ.comp r) H') =
      finrank Λ (FiniteMatrixGroup.fixedSpace φ S) :=
    finrank_fixedVectors_eq_finrank_fixedSpace _ b₀ (Am.comp r) φ hA₀ H'
  -- Counting the vectors of the local torsion module fixed by `G^v`.
  have hcard : Nat.card {m : (torsionBoundaryModule Λ F₀ Q).V //
      ∀ g ∈ localAbsoluteUpperRamificationGroup (LaurentSeries D.κ)
        (SeparableClosure (LaurentSeries D.κ)) v,
        ((torsionBoundaryModule Λ F₀ Q).ρ (D.φ g)).asHom.hom m = m} =
      Nat.card (fixedVectors ((torsionGenericMonodromy Λ U F₀).ρ.comp r) H') := by
    refine Nat.card_congr ((torsionBoundaryModuleAddEquiv Λ F₀ Q).toEquiv.subtypeEquiv
      fun m ↦ ?_)
    change _ ↔ torsionBoundaryModuleAddEquiv Λ F₀ Q m ∈ fixedVectors _ H'
    rw [mem_fixedVectors_iff]
    constructor
    · intro hm h hh
      have hm' := hm _ (Subgroup.mem_comap.mp hh)
      rw [hfφ, D.φ.apply_symm_apply h] at hm'
      rw [MonoidHom.comp_apply, ← he, hm']
    · intro hm g hg
      apply (torsionBoundaryModuleAddEquiv Λ F₀ Q).injective
      rw [he]
      refine hm (D.φ g) (Subgroup.mem_comap.mpr ?_)
      rwa [hfφ, D.φ.symm_apply_apply g]
  have : Module.Finite Λ (torsionGenericMonodromy Λ U F₀) := Module.Finite.of_basis b₀
  have hcardV : Nat.card (torsionBoundaryModule Λ F₀ Q).V = Nat.card Λ ^ n := by
    rw [Nat.card_congr (torsionBoundaryModuleAddEquiv Λ F₀ Q).toEquiv,
      Module.natCard_eq_pow_finrank (K := Λ), finrank_eq_card_basis b₀, Fintype.card_fin]
  have hq : (1 : ℝ) < Nat.card Λ := Nat.one_lt_cast.mpr Finite.one_lt_card
  have hq0 : (Nat.card Λ : ℝ) ≠ 0 := by positivity
  have hcardFix : Nat.card (fixedVectors ((torsionGenericMonodromy Λ U F₀).ρ.comp r) H') =
      Nat.card Λ ^ finrank Λ (fixedVectors ((torsionGenericMonodromy Λ U F₀).ρ.comp r) H') := by
    have : Module.Finite Λ (fixedVectors ((torsionGenericMonodromy Λ U F₀).ρ.comp r) H') :=
      FiniteDimensional.finiteDimensional_submodule _
    exact Module.natCard_eq_pow_finrank
  rw [hcard, hcardV, hcardFix, hΛdim,
    ← FiniteMatrixGroup.finrank_fixedSpace_eq ψ₁ φ hψ₁ S hS₁ hS₂, ← hℓdim, hBn, Nat.cast_pow,
    Nat.cast_pow, Real.logb_div (pow_ne_zero _ hq0) (pow_ne_zero _ hq0), Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one hq, mul_one, mul_one]

end Main

end Langlands.Henniart.Laumon
