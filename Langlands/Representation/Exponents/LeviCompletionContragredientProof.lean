import Langlands.Representation.Exponents.LeviCompletionContragredientStatement
import Langlands.Representation.Exponents.LeviOppositeJacquetNormalization
import Langlands.Representation.Category.SmoothUniverseLiftLimits
import Langlands.Representation.Smooth.CompactCompletionDual
import Langlands.Representation.Smooth.CompactCompletionSmooth
import Langlands.Representation.Smooth.FixedVectors.Definitions
import Langlands.Representation.Whittaker.LocalizationDual
import Langlands.Topology.CompactOpen.NeighborhoodBasis

/-! # Proof of contragredient reciprocity from the completion comparison -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme Langlands.CompactCompletion Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz (CompactOpenSubgroup)

section Algebraic

variable {Γ : Type u} [Group Γ] {V : Type v} [AddCommGroup V] [Module ℂ V]

private theorem unipotentFunctionals_eq_fixedDual (N : Subgroup Γ)
    (ρ : Representation ℂ Γ V) :
    Whittaker.functionals N 1 ρ = fixedVectors ρ.dual N := by
  ext ℓ
  constructor
  · intro h n
    apply LinearMap.ext
    intro w
    change ℓ (ρ (n : Γ)⁻¹ w) = ℓ w
    simpa using h n⁻¹ w
  · intro h n w
    have hw := LinearMap.congr_fun (h n⁻¹) w
    change ℓ (ρ ((n : Γ)⁻¹)⁻¹ w) = ℓ w at hw
    simpa using hw

private def localizationDualFixedEquiv (N : Subgroup Γ) (ρ : Representation ℂ Γ V) :
    Module.Dual ℂ (Jacquet.Localization.Coinvariants ρ N 1) ≃ₗ[ℂ] fixedVectors ρ.dual N :=
  (Whittaker.functionalsLocalizationDualEquiv N 1 ρ).symm.trans
    (LinearEquiv.ofEq _ _ (unipotentFunctionals_eq_fixedDual N ρ))

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

set_option maxHeartbeats 1000000 in
private def localizationDualCompletionEquiv (N : Subgroup Γ) (ρ : Representation ℂ Γ V)
    (hρ : IsSmooth ρ) (hcof : CompactOpenCofinal Γ) :
    Module.Dual ℂ (Jacquet.Localization.Coinvariants ρ N 1) ≃ₗ[ℂ]
      completionFixed (smoothContragredient ρ) (isSmooth_smoothContragredient ρ) N := by
  let σ := smoothContragredient ρ
  have hσ : IsSmooth σ := isSmooth_smoothContragredient ρ
  let e := dualCompletionEquiv ρ hρ hcof
  let eFixed := fixedVectorsEquiv (V := Module.Dual ℂ V) (W := completion σ hσ)
    (ρ := ρ.dual) (σ := representation σ hσ) e N
  let eSub := LinearEquiv.ofEq (R := ℂ) (M := completion σ hσ)
    (fixedVectors (representation σ hσ) N)
    (completionFixed σ hσ N) (completionFixed_eq_fixedVectors σ hσ N).symm
  exact ((localizationDualFixedEquiv N ρ).trans eFixed).trans eSub

private theorem localizationDualCompletionEquiv_val (N : Subgroup Γ)
    (ρ : Representation ℂ Γ V) (hρ : IsSmooth ρ) (hcof : CompactOpenCofinal Γ)
    (ℓ : Module.Dual ℂ (Jacquet.Localization.Coinvariants ρ N 1)) :
    (localizationDualCompletionEquiv N ρ hρ hcof ℓ).1 =
      dualCompletionEquiv ρ hρ hcof (ℓ.comp (Jacquet.Localization.mk ρ N 1)) := rfl

end Algebraic

section OppositeModulus

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G P Pbar M N Nbar : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance completionDualPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

private theorem oppositeLeviInverseHalfCharacter_inv
    (hG : IsConnectedReductive G)
    (p : P ⟶ G) (m : M ⟶ P) (n : N ⟶ P)
    (hp : IsParabolicSubgroup p) (hm : IsRationalLeviSubgroup m)
    (hn : LeviSubgroup.IsGeometricUnipotentRadical n)
    (pbar : Pbar ⟶ G) (mbar : M ⟶ Pbar) (nbar : Nbar ⟶ Pbar)
    (hpbar : IsParabolicSubgroup pbar) (hmbar : IsRationalLeviSubgroup mbar)
    (hnbar : LeviSubgroup.IsGeometricUnipotentRadical nbar)
    (hP : mbar ≫ pbar = m ≫ p)
    (hPP : pointImage p ⊓ pointImage pbar = pointImage (m ≫ p))
    (z : rationalPoints M) :
    letI := leviPointTopology m hm
    (leviInverseHalfCharacter p m n hp hn hm).toMonoidHom z⁻¹ =
      (leviInverseHalfCharacter pbar mbar nbar hpbar hnbar hmbar).toMonoidHom z := by
  let := leviPointTopology m hm
  rw [map_inv]
  exact DFunLike.congr_fun
    (leviInducingHalfCharacter_eq_oppositeInverseHalf hG p m n hp hm hn
      pbar mbar nbar hpbar hmbar hnbar hP hPP) z

end OppositeModulus

set_option maxHeartbeats 2000000 in
/-- Completing the ambient smooth contragredient, then taking radical invariants and
applying the opposite Jacquet comparison, recovers the normalized smooth dual. -/
theorem leviCompletionContragredient : LeviCompletionContragredientStatement.{u, v} := by
  intro hequiv hcomp k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P Pbar M N Nbar p m n hp hm hn hmul pbar mbar nbar hpbar hmbar hnbar
    hmulbar hP hPP
  let : TopologicalSpace (rationalPoints M) := leviPointTopology m hm
  have := leviPoints_locallyCompactSpace p m hp hm
  have := leviPoints_nonarchimedeanGroup p m hp hm
  let RepG := SmoothRep.{0, u, v} ℂ (rationalPoints G)
  let r := leviJacquetFunctor.{u, v} p m n hp hn hm hmul
  let rbar := leviJacquetFunctor.{u, v} pbar mbar nbar hpbar hnbar hmbar hmulbar
  let rbarUn := leviUnnormalizedJacquetFunctor.{u, v} pbar mbar nbar hpbar hnbar hmbar
  let NG := pointImage (n ≫ p)
  let e := leviPointsEquiv p m hp hm
  let ebar := leviPointsEquiv pbar mbar hpbar hmbar
  have hcofG : CompactOpenCofinal (rationalPoints G) := fun K =>
    compactOpenSubgroupBasis (rationalPoints G) (K : Set (rationalPoints G))
      (K.isOpen.mem_nhds K.one_mem)
  have hcofM : CompactOpenCofinal (rationalPoints M) := fun K =>
    compactOpenSubgroupBasis (rationalPoints M) (K : Set (rationalPoints M))
      (K.isOpen.mem_nhds K.one_mem)
  obtain ⟨φ, _, _, hφaction, hφmap⟩ := hequiv hcomp k G hG P Pbar M N Nbar
    p m n hp hm hn hmul pbar mbar nbar hpbar hmbar hnbar hmulbar hP hPP
  let D (π : RepG) := localizationDualCompletionEquiv NG π.representation π.isSmooth hcofG
  let norm (π : RepG) :=
    leviJacquetCompletionNormalizationEquiv pbar mbar nbar hpbar hnbar hmbar hmulbar
      π.contragredient
  let L (π : RepG) : Module.Dual ℂ (r.obj π) ≃ₗ[ℂ]
      completion (rbar.obj π.contragredient).representation (rbar.obj π.contragredient).isSmooth :=
    ((D π).trans (φ π.contragredient)).trans (norm π).symm
  let E (π : RepG) : (r.obj π).representation.dual.Equiv
      (representation (rbar.obj π.contragredient).representation
        (rbar.obj π.contragredient).isSmooth) := by
    refine Representation.Equiv.mk (L π) ?_
    intro z
    apply LinearMap.ext
    intro ℓ
    let q := Jacquet.Localization.mk π.representation NG 1
    let x := D π ℓ
    obtain ⟨y, hy, hφy⟩ := hφaction π.contragredient z x
    let c : ℂ := (leviInverseHalfCharacter p m n hp hn hm).toMonoidHom z⁻¹
    have hpre : (((r.obj π).representation.dual z) ℓ).comp q =
        c • π.representation.dual (ebar z : rationalPoints G) (ℓ.comp q) := by
      apply LinearMap.ext
      intro w
      change ℓ ((r.obj π).representation z⁻¹ (q w)) =
        c * ℓ (q (π.representation (ebar z : rationalPoints G)⁻¹ w))
      have hz : (e z⁻¹ : rationalPoints G) = (ebar z : rationalPoints G)⁻¹ := by
        rw [map_inv, Subgroup.coe_inv]
        simp only [e, ebar, leviPointsEquiv_apply_coe, hP]
      change ℓ ((normalizedJacquetFunctor NG (pointImage (m ≫ p))
        (isClosed_pointImage_comp p n hp.isClosedSubgroup hn.1.isClosedSubgroup)
        (pointImage_le_normalizer p m n hn) |>.obj π).representation (e z⁻¹) (q w)) = _
      rw [normalizedJacquetFunctor_obj_apply]
      change ℓ (c • q (π.representation (e z⁻¹ : rationalPoints G) w)) = _
      rw [hz]
      exact ℓ.map_smul c _
    have hD : D π ((r.obj π).representation.dual z ℓ) = c • y := by
      apply Subtype.ext
      change (D π ((r.obj π).representation.dual z ℓ)).1 = c • y.1
      erw [localizationDualCompletionEquiv_val, hpre, map_smul]
      congr 1
      let eDual := dualCompletionEquiv π.representation π.isSmooth hcofG
      have htranslate := LinearMap.congr_fun
        (eDual.toIntertwiningMap.isIntertwining' (ebar z : rationalPoints G)) (ℓ.comp q)
      apply Subtype.ext
      exact (congrArg (fun a => a.1) htranslate).trans hy.symm
    apply Subtype.ext
    funext K
    change ((norm π).symm (φ π.contragredient (D π ((r.obj π).representation.dual z ℓ)))).1 K =
      (rbar.obj π.contragredient).representation z
        (((norm π).symm (φ π.contragredient x)).1 (K.conj z⁻¹))
    rw [hD, map_smul, map_smul, hφy]
    let w := (φ π.contragredient x).1 (K.conj z⁻¹)
    change c • (rbarUn.obj π.contragredient).representation z w =
      (rbar.obj π.contragredient).representation z w
    have hc := oppositeLeviInverseHalfCharacter_inv hG p m n hp hm hn
      pbar mbar nbar hpbar hmbar hnbar hP hPP z
    rw [leviJacquetFunctor_obj_representation_twist]
    exact congrArg (fun χ : ℂˣ =>
      (χ : ℂ) • (rbarUn.obj π.contragredient).representation z w) hc
  have hDmap (π σ : RepG) (f : π ⟶ σ) (ℓ : Module.Dual ℂ (r.obj σ)) :
      D π (dualIntertwining (SmoothRep.hom (r.map f)) ℓ) =
        mapFixed σ.contragredient.isSmooth π.contragredient.isSmooth NG
          (SmoothRep.hom (SmoothRep.contragredientHom f)) (D σ ℓ) := by
    apply Subtype.ext
    have hpre :
        (dualIntertwining (SmoothRep.hom (r.map f)) ℓ).comp
            (Jacquet.Localization.mk π.representation NG 1) =
          dualIntertwining (SmoothRep.hom f)
            (ℓ.comp (Jacquet.Localization.mk σ.representation NG 1)) := by
      apply LinearMap.ext
      intro w
      rfl
    change (D π (dualIntertwining (SmoothRep.hom (r.map f)) ℓ)).1 =
      map σ.contragredient.isSmooth π.contragredient.isSmooth
        (SmoothRep.hom (SmoothRep.contragredientHom f)) (D σ ℓ).1
    erw [localizationDualCompletionEquiv_val, localizationDualCompletionEquiv_val, hpre]
    exact (dualCompletionEquiv_natural π.representation π.isSmooth hcofG
      σ.representation σ.isSmooth (SmoothRep.hom f) _).symm
  have hEmap (π σ : RepG) (f : π ⟶ σ) (ℓ : Module.Dual ℂ (r.obj σ)) :
      E π (dualIntertwining (SmoothRep.hom (r.map f)) ℓ) =
        map (rbar.obj σ.contragredient).isSmooth (rbar.obj π.contragredient).isSmooth
          (SmoothRep.hom (rbar.map (SmoothRep.contragredientHom f))) (E σ ℓ) := by
    apply Subtype.ext
    funext K
    change (φ π.contragredient (D π (dualIntertwining (SmoothRep.hom (r.map f)) ℓ))).1 K =
      SmoothRep.hom (rbarUn.map (SmoothRep.contragredientHom f)) ((φ σ.contragredient (D σ ℓ)).1 K)
    rw [hDmap]
    exact congrArg (fun a => a.1 K)
      (hφmap σ.contragredient π.contragredient (SmoothRep.contragredientHom f) (D σ ℓ))
  let C (π : RepG) := smoothCompletionEquiv
    (rbar.obj π.contragredient).representation (rbar.obj π.contragredient).isSmooth hcofM
  let S (π : RepG) := smoothPartMapEquiv (E π)
  let i (π : RepGᵒᵖ) :
      (r.op ⋙ SmoothRep.contragredientFunctor).obj π ≅
        (SmoothRep.contragredientFunctor ⋙ rbar).obj π :=
    SmoothRep.mkIso ((S π.unop).trans (C π.unop).symm)
  refine ⟨(NatIso.ofComponents i ?_).symm⟩
  intro A B f
  apply ObjectProperty.hom_ext
  ext x
  let g := SmoothRep.hom (rbar.map (SmoothRep.contragredientHom f.unop))
  let y := (C A.unop).symm (S A.unop x)
  change (C B.unop).symm
      (S B.unop (contragredientMap (SmoothRep.hom (r.map f.unop)) x)) = g y
  apply (C B.unop).injective
  refine ((C B.unop).apply_symm_apply _).trans ?_
  apply Subtype.ext
  change E B.unop (dualIntertwining (SmoothRep.hom (r.map f.unop)) x.1) =
    (C B.unop (g y)).1
  rw [hEmap]
  have hy : C A.unop y = S A.unop x := (C A.unop).apply_symm_apply _
  exact (congrArg (map (rbar.obj A.unop.contragredient).isSmooth
      (rbar.obj B.unop.contragredient).isSmooth g)
      (congrArg Subtype.val hy).symm).trans
    (smoothCompletionEquiv_natural (rbar.obj A.unop.contragredient).representation
      (rbar.obj A.unop.contragredient).isSmooth hcofM
      (rbar.obj B.unop.contragredient).representation
      (rbar.obj B.unop.contragredient).isSmooth g y)

end Langlands.Aubert.General.RepresentedParabolic
