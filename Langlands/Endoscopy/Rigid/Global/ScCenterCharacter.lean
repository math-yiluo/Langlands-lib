import Langlands.Endoscopy.Rigid.Global.AdjointTorusLift
import Langlands.Endoscopy.Rigid.Global.SimplyConnectedPairing
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport

/-! # Central factors as inputs to the simply connected correction -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois Multiplicative
open GroupScheme.AlgebraicFundamentalGroup DualTorusLift
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F]

local notation "K" => AlgebraicClosure F

/-- A presentation in which the composite from the simply connected cover
is an isomorphism has zero algebraic fundamental group. -/
theorem fundamentalGroup_zero_of_cover_iso [CharZero F] {X : ReductiveObject F}
    (h : X.IsValid K) [IsIso (X.π ≫ X.d)] (m : fundamentalGroup F X.G K h.reductive) :
    m = 0 := by
  let t := chosenChoice F X.G h.reductive
  let a : Choice F X.G := ⟨t.torus, t.inclusion, t.isMaximal, X.D, X.Gsc, X.d, X.π, h.cover⟩
  refine (changePresentation K t a).injective
    (Eq.trans ?_ ((changePresentation K t a).map_zero).symm)
  obtain ⟨ν, hν⟩ := (a.corootImage K).mkQ_surjective (changePresentation K t a m)
  rw [← hν]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  let J := GroupScheme.baseChange (algebraBaseMap F K)
  let f := CommGroupScheme.groupHom ν ≫ J.map a.inclusion
  apply a.mem_corootImage_of_lift (f ≫ inv (J.map (X.π ≫ X.d)))
  change (f ≫ inv (J.map (X.π ≫ X.d))) ≫ J.map (X.π ≫ X.d) = f
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

namespace CoverDiagram

variable {G : GroupScheme (Spec (CommRingCat.of F))} (B : CoverDiagram G) [CharZero F]

local notation "hc" => B.scPair_valid K

theorem scFundamental_zero (m : fundamentalGroup F B.sc K (hc).reductive) : m = 0 := by
  let : IsIso (B.scPair.π ≫ B.scPair.d) := show IsIso (𝟙 B.sc ≫ 𝟙 B.sc) by infer_instance
  exact fundamentalGroup_zero_of_cover_iso (hc) m

theorem scAugmentation_eq_bot : augmentationImageRed (hc) = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨σ, m, rfl⟩
  rw [B.scFundamental_zero m, map_zero, map_zero, sub_self]
  exact zero_mem _

/-- The character lattice of the plus center for `Z_sc → G_sc` is
the full fundamental group of the adjoint quotient. -/
def scPlusLattice :
    fundamentalGroup F B.adj K (hc).reductive_bar ≃ₗ[ℤ] YbarPlusRed (hc) :=
  LinearEquiv.ofBijective (augmentationImageRed (hc)).mkQ
    ⟨(injective_iff_map_eq_zero _).mpr (by
      intro x hx
      have h := (Submodule.Quotient.mk_eq_zero _).mp hx
      rwa [B.scAugmentation_eq_bot, Submodule.mem_bot] at h),
      (augmentationImageRed (hc)).mkQ_surjective⟩

/-- A central point of the simply connected dual group, interpreted in the
plus center for the simply connected pair. -/
def scPlusCharacter :
    (Multiplicative (fundamentalGroup F B.adj K (hc).reductive_bar) →* ℂˣ) →*
      ReductiveDualPlus (hc) where
  toFun χ := χ.comp B.scPlusLattice.symm.toLinearMap.toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

theorem scPlusCharacter_mk
    (χ : Multiplicative (fundamentalGroup F B.adj K (hc).reductive_bar) →* ℂˣ)
    (x : fundamentalGroup F B.adj K (hc).reductive_bar) :
    B.scPlusCharacter χ (ofAdd (Submodule.Quotient.mk x)) = χ (ofAdd x) := by
  change χ (ofAdd (B.scPlusLattice.symm (B.scPlusLattice x))) = _
  rw [LinearEquiv.symm_apply_apply]

end CoverDiagram

namespace CoverDiagram

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))} (B : CoverDiagram G)
  (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (b : CompatibleChoices B.scPair.q)
  (a : CompatibleChoices B.p)
  {y : Multiplicative (a.source.lattice (AlgebraicClosure F)) →* ℂˣ}
  (c : Factors (a.source.corootImage (AlgebraicClosure F)) a.adjointLattice y)

local notation "hc" => B.scPair_valid K

/-- Transport the simply connected part of one adjustment to a place. The
factorization can vary with the place. -/
def scFactorAt (v : Place F) : B.ScPlusAt v :=
  diagonalPlus ιF (hc) b v (B.scPlusCharacter (a.scFactor B.quotient c))

theorem scFactorAt_apply (v : Place F) (x : a.target.lattice K) :
    B.scFactorAt ιF b a c v (ofAdd (Submodule.Quotient.mk
      (fundamentalCompletion ιF v b.target (hc).reductive_bar
        ((changePresentation K (chosenChoice F B.adj (hc).reductive_bar) a.target).symm
          (a.target.projection K x))))) = c.sc (ofAdd x) := by
  rw [scFactorAt, diagonalPlus_apply, plusProjection_mk, scPlusCharacter_mk]
  exact a.scFactor_apply B.quotient c x

end CoverDiagram

end Langlands.Endoscopy.Rigid.Global
