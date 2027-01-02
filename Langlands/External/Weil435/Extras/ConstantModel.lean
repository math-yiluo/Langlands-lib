-- Adapted for Lean 4.35.0 from formal-arithmetic-geometry/weil-conjectures@87f502c3c4df317abcd36def111a6a5e41bb1cd3 (WeilConjectures.AlgebraicGeometry.Pullback.PullbackConstantModelConstructible).
/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Finite.Constant.FiniteConstantLocalModel
public import WeilConjectures.AlgebraicGeometry.FiniteLocallyClosedStratification
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import WeilConjectures.ConstructibleSheaf.Pullback
public import WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import WeilConjectures.AlgebraicGeometry.Scalar.ScalarMatrixInverseImage
import WeilConjectures.AlgebraicGeometry.Scalar.ScalarPresentationCokernel
import all WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedLocalizingPullback
public import WeilConjectures.AlgebraicGeometry.Pullback.PullbackConstantModelConstructible

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000
@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local irreducible] CondensedRing.upperStar finiteConstantScalarExtension
  CondensedRing.upperStarComp upperStarFromPoint
  scalarSections scalarConstant scalarCoefficientHom

private theorem finiteScalarModel_cokernel
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ]
    (P : Mod Ab.{u + 1} (scalarRingObj Λ))
    (hP : Mod.IsFinitelyPresented (scalarRingObj Λ) P) :
    ∃ (m n : ℕ) (A : Fin m → Fin n → (𝟙_ Ab.{u + 1} ⟶ scalarRingObj Λ)),
      ∀ X : Scheme.{u}, Nonempty ((finiteConstantScalarExtension Λ X).obj P ≅
        cokernel (scalarMatrix Λ X A)) := by
  obtain ⟨n, m, f, ⟨ef⟩⟩ := hP
  let A (j : Fin m) (k : Fin n) : 𝟙_ Ab.{u + 1} ⟶ scalarRingObj Λ :=
    (MonObj.one : 𝟙_ Ab.{u + 1} ⟶ scalarRingObj Λ) ≫
      (biproduct.ι _ j ≫ f ≫ biproduct.π _ k).hom
  have hf : (biproduct.matrix fun j k ↦
      Mod.regularLift (Mod.regular (scalarRingObj Λ)) (A j k)) = f := by
    apply biproduct.hom_ext'
    intro j
    apply biproduct.hom_ext
    intro k
    erw [biproduct.ι_matrix, biproduct.lift_π]
    apply Mod.regular_hom_ext
    simpa only [A, Category.assoc] using
      Mod.one_comp_regularLift (A := scalarRingObj Λ) _ _
  refine ⟨m, n, A, fun X ↦ ?_⟩
  let a := biproduct.matrix fun j k ↦
    Mod.regularLift (Mod.regular (scalarRingObj Λ)) (A j k)
  obtain ⟨_, _, _, _, _, c, _⟩ := scalar_presentation_cokernel Λ X m n A
    (cokernel a) (cokernel.π a) (cokernel.condition a) (cokernelIsCokernel a)
  exact ⟨(finiteConstantScalarExtension Λ X).mapIso
    (ef ≪≫ cokernel.mapIso f a (Iso.refl _) (Iso.refl _) (by simp only [a, hf,
      Iso.refl_hom, Category.comp_id, Category.id_comp])) ≪≫ c⟩

private theorem finiteScalarModel_pullback
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {V U : Scheme.{u}} (h : V ⟶ U)
    (P : Mod Ab.{u + 1} (scalarRingObj Λ))
    (hP : Mod.IsFinitelyPresented (scalarRingObj Λ) P) :
    Nonempty ((CondensedRing.upperStar Λ h).obj
      ((finiteConstantScalarExtension Λ U).obj P) ≅
        (finiteConstantScalarExtension Λ V).obj P) := by
  obtain ⟨m, n, A, he⟩ := finiteScalarModel_cokernel Λ P hP
  obtain ⟨eU⟩ := he U
  obtain ⟨eV⟩ := he V
  obtain ⟨ec, _⟩ := (scalarMatrix_inverseImage Λ h A).2
  exact ⟨(CondensedRing.upperStar Λ h).mapIso eU ≪≫ ec ≪≫ eV.symm⟩

private theorem restrictionSquareIso
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {V X X' Y : Scheme.{u}}
    (a : V ⟶ X') (b : X' ⟶ Y) (c : V ⟶ X) (d : X ⟶ Y)
    (hc : a ≫ b = c ≫ d)
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    Nonempty ((CondensedRing.upperStar Λ a).obj ((CondensedRing.upperStar Λ b).obj M) ≅
      (CondensedRing.upperStar Λ c).obj ((CondensedRing.upperStar Λ d).obj M)) := by
  exact ⟨((CondensedRing.upperStarComp Λ a b).app M).symm ≪≫
    eqToIso (congrArg (fun f ↦ (CondensedRing.upperStar Λ f).obj M) hc) ≪≫
    (CondensedRing.upperStarComp Λ c d).app M⟩

private theorem iteratedModel_pullback
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {V U X X' Y Y' : Scheme.{u}}
    (v : V ⟶ X') (t : X' ⟶ X) (h : V ⟶ U) (u : U ⟶ X)
    (b : X' ⟶ Y') (s : X ⟶ Y) (g : Y' ⟶ Y)
    (ht : v ≫ t = h ≫ u) (hs : b ≫ g = t ≫ s)
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))
    (P : Mod Ab.{u + 1} (scalarRingObj Λ))
    (hP : Mod.IsFinitelyPresented (scalarRingObj Λ) P)
    (e : HasScalarModelOnRestriction Λ u s M P) :
    HasScalarModelOnRestriction Λ v b ((CondensedRing.upperStar Λ g).obj M) P := by
  obtain ⟨e⟩ := e
  obtain ⟨e₁⟩ := restrictionSquareIso Λ b g t s hs M
  obtain ⟨e₂⟩ := restrictionSquareIso Λ v t h u ht
    ((CondensedRing.upperStar Λ s).obj M)
  obtain ⟨eP⟩ := finiteScalarModel_pullback Λ h P hP
  exact ⟨(CondensedRing.upperStar Λ v).mapIso e₁ ≪≫ e₂ ≪≫
    (CondensedRing.upperStar Λ h).mapIso e ≪≫ eP⟩

private theorem coverModel_pullback
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {X Y Y' : Scheme.{u}}
    (s : X ⟶ Y) (g : Y' ⟶ Y)
    (U : Scheme.Cover.{u} Scheme.proetalePrecoverage X) (i : U.I₀)
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))
    (P : Mod Ab.{u + 1} (scalarRingObj Λ))
    (hP : Mod.IsFinitelyPresented (scalarRingObj Λ) P)
    (e : HasScalarModelOnRestriction Λ (U.f i) s M P) :
    HasScalarModelOnRestriction Λ
      ((U.pullback₂ (pullback.fst s g)).f i) (pullback.snd s g)
      ((CondensedRing.upperStar Λ g).obj M) P := by
  exact iteratedModel_pullback Λ ((U.pullback₂ (pullback.fst s g)).f i)
    (pullback.fst s g) (pullback.fst (U.f i) (pullback.fst s g)) (U.f i)
    (pullback.snd s g) s g pullback.condition.symm pullback.condition.symm M P hP e

/-- Inverse image preserves constructible modules and their specified constant models, for every
commutative condensed coefficient ring `Λ`. -/
theorem constantModelPullbackStatement
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] : ConstantModelPullbackStatement Λ := by
  classical
  intro Y Y' _ _ _ _ g M hM
  constructor
  · exact pullback_constructible Λ g M hM
  · intro S hS U P hP eP a i
    exact coverModel_pullback Λ (S.immersion a) g (U a) i M (P a i) (hP a i) (eP a i)

end AlgebraicGeometry.ProEtale
