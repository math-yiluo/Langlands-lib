import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.GroupScheme.IntegralModel.ValuativeIntegralPoints
import Langlands.GroupScheme.TwistedFixedLift

/-! # Unramified integral points along a model homomorphism with the valuative property -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalGalois.Separable

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance diagramUnramifiedIntegersAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger (vR := ValuativeRel.valuation F)
    (vA := fixedFieldValuation F)

local instance diagramUnramifiedIntegersScalarTower :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger (vR := ValuativeRel.valuation F)
    (vA := fixedFieldValuation F)

/-- **Valuative lifting of unramified points.** Let `ψ : X ⟶ Y` be a homomorphism of group
schemes over `𝒪[F]` with the existence part of the valuative criterion. A point of `X` with values
in `F^nr` whose image in `Y` comes from the integers of `F^nr` comes itself from the integers. -/
theorem exists_unramifiedIntegerPoint_lift {X Y : GroupScheme (Spec (CommRingCat.of ↥𝒪[F]))}
    (ψ : X ⟶ Y) (hψ : ValuativeCriterion.Existence ψ.hom.hom.left)
    (z : Lie.AffinePoints X (inertiaFixedField F))
    (c : Lie.AffinePoints Y (fixedFieldIntegers F))
    (h : z ≫ ψ.hom.hom = Lie.affineMap Y
      (IsScalarTower.toAlgHom ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F)) c) :
    ∃ y : Lie.AffinePoints X (fixedFieldIntegers F),
      Lie.affineMap X
        (IsScalarTower.toAlgHom ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F)) y = z := by
  have hsq : z.left ≫ ψ.hom.hom.left = Spec.map (CommRingCat.ofHom
      (algebraMap (fixedFieldIntegers F) (inertiaFixedField F))) ≫ c.left := by
    have h' := congrArg CommaMorphism.left h
    exact h'
  let sq : ValuativeCommSq ψ.hom.hom.left :=
    { R := fixedFieldIntegers F
      K := inertiaFixedField F
      i₁ := z.left
      i₂ := c.left
      commSq := ⟨hsq⟩ }
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (hψ sq).exists_lift
  refine ⟨Over.homMk l ?_, ?_⟩
  · change l ≫ X.X.hom = _
    rw [← Over.w ψ.hom.hom, ← Category.assoc, hl₂]
    exact Over.w c
  · apply Over.OverMorphism.ext
    exact hl₁

/-- **Unramified integral points along a model homomorphism with the valuative property.** Let
`φ : L ⟶ M` be a homomorphism of integral models over `𝒪[F]` extending `f : C ⟶ H`, with the
existence part of the valuative criterion. A geometric point of `C` is an unramified integral
point of `L` exactly when it is defined over `F^nr` and its image is an unramified integral point
of `M`. -/
theorem unramifiedUnit_eq_comap_inf_of_existence {C H : GroupScheme (Spec (CommRingCat.of F))}
    {f : C ⟶ H} (L : IntegralModel ↥𝒪[F] F C) (M : IntegralModel ↥𝒪[F] F H) (φ : L.Hom M f)
    (hφ : ValuativeCriterion.Existence φ.hom.hom.hom.left) :
    unramifiedUnit L = (unramifiedUnit M).comap
        (C.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F))) ⊓
      (C.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range := by
  let K := inertiaFixedField F
  let O := fixedFieldIntegers F
  let ι' : K →ₐ[↥𝒪[F]] SeparableClosure F := K.val.restrictScalars ↥𝒪[F]
  let τ : O →ₐ[↥𝒪[F]] K := IsScalarTower.toAlgHom ↥𝒪[F] O K
  have hθ : unramifiedIntegersToSepClosure F = ι'.comp τ := rfl
  have hι' : Function.Injective ι' := fun a b hab => K.val.injective hab
  have hext (q : C.affinePoints (CommAlgCat.of F K)) :
      L.genericPointMulEquiv (SeparableClosure F)
          (C.affinePointMap (CommAlgCat.ofHom K.val) q) =
        Lie.affineMap L.group ι' (L.genericPointMulEquiv K q) :=
    L.genericPointMulEquiv_affinePointMap K K.val q
  ext g
  rw [Subgroup.mem_inf, Subgroup.mem_comap, mem_unramifiedUnit_iff, mem_unramifiedUnit_iff,
    L.genericPointMulEquiv_naturality (SeparableClosure F) φ g, MonoidHom.mem_range]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨c ≫ φ.hom.hom.hom, by rw [hc, Lie.affineMap_comp_grpHom]⟩, ?_⟩
    refine ⟨(L.genericPointMulEquiv K).symm (Lie.affineMap L.group τ c), ?_⟩
    apply (L.genericPointMulEquiv (SeparableClosure F)).injective
    rw [hext, MulEquiv.apply_symm_apply, hc, hθ, Lie.affineMap_comp]
  · rintro ⟨⟨c, hc⟩, ⟨d₀, rfl⟩⟩
    rw [hext] at hc ⊢
    have hz : L.genericPointMulEquiv K d₀ ≫ φ.hom.hom.hom = Lie.affineMap M.group τ c := by
      apply TwistedFixed.affineMap_injective (H := M.group) ι' hι'
      rw [Lie.affineMap_comp_grpHom, hc, hθ, Lie.affineMap_comp]
    obtain ⟨y, hy⟩ := exists_unramifiedIntegerPoint_lift φ.hom hφ _ c hz
    exact ⟨y, by rw [← hy, hθ, Lie.affineMap_comp]⟩

end Langlands.Endoscopy.Weighted
