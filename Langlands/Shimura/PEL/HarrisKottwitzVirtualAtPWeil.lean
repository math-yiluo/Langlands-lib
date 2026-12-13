import Langlands.Shimura.PEL.HarrisKottwitzVirtualRealization
import Langlands.AlgebraicGeometry.Picard.FiniteWeilFunctorialityProof

/-! # Naturality of the integral dual comparison in a virtual frame -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.GroupScheme Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open Opposite

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {P : Prerequisites.{0}} {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} {Δ : VirtualDieudonne p k}

local notation "R" => CommRingCat.of k
local notation "F" => pDivisibleGroupFunctor R p
local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "M" => Δ.realization.obj G

private theorem torsionMap_eq_kernel {A : AbelianScheme (Spec R)} (f : A ⟶ A) (n : ℕ) :
    (torsionMap (groupHom f) (n : ℤ)).hom.hom = Tate.kernelLevelMap (groupHom f) n := by
  apply (cancel_mono (torsionι A.toGrp (n : ℤ)).hom.hom).mp
  exact (congrArg (fun u => u.hom.hom) (torsionMap_ι (groupHom f) (n : ℤ))).trans
    (Tate.kernelLevelMap_ι (groupHom f) n).symm

private theorem level_eq_kernel (f : B ⟶ B) (m : ℕ) :
    ((F).map f).app m = multiplicationKernelMap f (p ^ m) := by
  apply Additive.toMul.injective
  apply Grp.hom_ext
  have h := comp_multiplicationKernelMap f (p ^ m) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h
  exact (torsionMap_eq_kernel f _).trans h.symm

local instance (G₁ : PDivisibleGroup (CommRingCat.of k) p) (m : ℕ) :
    IsFinite (G₁.inclusions.obj m).X.hom := (G₁.finiteLocallyFree m).1
local instance (G₁ : PDivisibleGroup (CommRingCat.of k) p) (m : ℕ) :
    Flat (G₁.inclusions.obj m).X.hom := (G₁.finiteLocallyFree m).2.1
local instance (G₁ : PDivisibleGroup (CommRingCat.of k) p) (m : ℕ) :
    LocallyOfFinitePresentation (G₁.inclusions.obj m).X.hom := (G₁.finiteLocallyFree m).2.2
variable (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)

/-- The comparison defined on all test schemes intertwines the dual abelian map
and the Cartier dual of the original map on towers. -/
theorem IsWeilDual.map (hi : IsWeilDual (P := P) B Y Δ i) (f : B ⟶ B) :
    (F).map (Y.map P Y f) ≫ i.hom = i.hom ≫ PDivisibleGroup.Hom.dual ((F).map f) Δ.exactness := by
  apply PDivisibleGroup.Hom.ext
  intro m
  rw [PDivisibleGroup.Hom.comp_app, PDivisibleGroup.Hom.comp_app, PDivisibleGroup.Hom.dual_app]
  apply Additive.toMul.injective
  apply Grp.hom_ext
  let T := ((Gd).inclusions.obj m).X
  let χ := schemeDualCharacters ((G).inclusions.obj m)
  apply Additive.ofMul.injective
  apply (χ.app (op T)).addCommGroupIsoToAddEquiv.injective
  change χ.hom.app (op T) (Additive.ofMul
      ((((F).map (Y.map P Y f)).app m).toMul.hom.hom ≫ (i.hom.app m).toMul.hom.hom)) =
    χ.hom.app (op T) (Additive.ofMul
      ((i.hom.app m).toMul.hom.hom ≫ (schemeDualMap (((F).map f).app m)).toMul.hom.hom))
  have he := hi m T (𝟙 _)
  rw [Category.id_comp] at he
  have hf := dualTorsionCharacter_dualMap P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability Y.hasDual Y.hasDual
    Y.inverseBundle Y.evaluation Y.inverseBundle Y.evaluation f (p ^ m) (𝟙 _)
  rw [Category.id_comp] at hf
  dsimp only [χ]
  refine Eq.trans ?_ (schemeDualCharacters_precompose («G» := (G).inclusions.obj m)
    (H := (G).inclusions.obj m) (((F).map f).app m) T (i.hom.app m).toMul.hom.hom).symm
  rw [hi, he]
  erw [pDivisibleGroupFunctor_map_app_toMul, torsionMap_eq_kernel, level_eq_kernel]
  exact hf

/-- The integral dual vector above a linear form in a virtual frame. -/
def weilDualLift :
    letI := Δ.charP
    letI := Δ.perfect
    Module.Dual W (M).X ≃ₗ[W] (Δ.realization.obj Gd).X := by
  letI := Δ.charP
  letI := Δ.perfect
  exact (Δ.dual G).symm.trans
    { toLinearMap := (Δ.realization.mapHom Gd ((G).dual Δ.exactness) i.hom).val
      invFun := (Δ.realization.mapHom ((G).dual Δ.exactness) Gd i.inv).val
      left_inv := fun x => by
        have h := Δ.realization.map_comp _ _ _ i.inv i.hom
        rw [i.inv_hom_id, Δ.realization.map_id] at h
        exact DFunLike.congr_fun h.symm x
      right_inv := fun x => by
        have h := Δ.realization.map_comp _ _ _ i.hom i.inv
        rw [i.hom_inv_id, Δ.realization.map_id] at h
        exact DFunLike.congr_fun h.symm x }

/-- Naturality of the lifted functional for integral endomorphisms. -/
theorem weilDualLift_comp (hi : IsWeilDual (P := P) B Y Δ i) (f : B ⟶ B) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ l : Module.Dual W (M).X,
      weilDualLift i (l.comp (Δ.realization.mapHom G G ((F).map f)).val) =
        (Δ.realization.mapHom Gd Gd ((F).map (Y.map P Y f))).val (weilDualLift i l) := by
  let := Δ.charP
  let := Δ.perfect
  intro l
  have h := congrArg (fun u => (Δ.realization.mapHom Gd ((G).dual Δ.exactness) u).val)
    (IsWeilDual.map i hi f)
  erw [Δ.realization.map_comp, Δ.realization.map_comp] at h
  have hn := Δ.natural G G ((F).map f) ((Δ.dual G).symm l)
  rw [LinearEquiv.apply_symm_apply] at hn
  have he := (Δ.dual G).symm_apply_eq.mpr hn.symm
  exact (congrArg (Δ.realization.mapHom Gd ((G).dual Δ.exactness) i.hom).val he).trans <|
    DFunLike.congr_fun h.symm ((Δ.dual G).symm l)

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum
