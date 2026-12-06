import Langlands.Shimura.PEL.HarrisTaylorCMFullCochainEquiv
import Langlands.Representation.Archimedean.ChevalleyEilenbergSquare
import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientCohomology

/-! # Cohomology of the fixed-level Harris CM form complex -/

noncomputable section

open CategoryTheory NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 1500

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

section RelativeComplexMap

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Kg Lg V : Type} [Group Kg] [LieRing Lg] [LieAlgebra ℂ Lg]
  (P : HarishChandraPair Kg Lg) [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ Kg V} {π : Lg →ₗ⁅ℂ⁆ Module.End ℂ V}
  (hcov : ∀ (k : Kg) (x : Lg) (v : V), ρ k (π x v) = π (P.ad k x) (ρ k v))
  (X : CochainComplex (ModuleCat.{0} ℂ) ℕ) (s : ∀ q, P.cochains ρ π q →ₗ[ℂ] X.X q)
  (hs : ∀ q (c : P.cochains ρ π q) (c' : P.cochains ρ π (q + 1)),
    chevalleyEilenbergDifferential π q c.1 = ⇑c'.1 → (X.d q (q + 1)).hom (s q c) = s (q + 1) c')

private def relativeDifferential {q : ℕ} (u : P.cochains ρ π q) : P.cochains ρ π (q + 1) :=
  ⟨chevalleyEilenbergD π q u.1,
    ⟨chevalleyEilenbergD_mem_relativeCochains π _ u.2.1, fun k x => by
      rw [chevalleyEilenbergD_apply, chevalleyEilenbergD_apply]
      exact P.differential_apply_ad hcov u.2.2 k x⟩⟩

private theorem relativeDifferential_apply {q : ℕ} (u : P.cochains ρ π q) :
    chevalleyEilenbergDifferential π q u.1 = ⇑(relativeDifferential P hcov u).1 :=
  funext fun x => (chevalleyEilenbergD_apply π q u.1 x).symm

include hcov in
private theorem relativeCohomologyToHomology_bijective (he : ∀ q, Function.Bijective (s q))
    (q : ℕ) : Function.Bijective (relativeCohomologyToHomology P X s hs q) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [relativeCohomologyToHomology_mk] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    cases q with
    | zero =>
      change u ∈ (⊥ : Submodule ℂ (P.cocycles ρ π 0))
      rw [Submodule.mem_bot]
      have hu : (⟨u.1, u.2.1⟩ : P.cochains ρ π 0) = 0 := (he 0).1
        ((eq_zero_of_relativeCocycleHomology_eq_zero P X s hs u hx).trans (map_zero _).symm)
      exact Subtype.ext (congrArg (fun c : P.cochains ρ π 0 => c.1) hu)
    | succ q =>
      obtain ⟨b, hb⟩ := exists_d_eq_of_relativeCocycleHomology_eq_zero P X s hs q u hx
      obtain ⟨v, rfl⟩ := (he q).2 b
      have hd : relativeDifferential P hcov v = ⟨u.1, u.2.1⟩ := (he (q + 1)).1
        ((hs q v _ (relativeDifferential_apply P hcov v)).symm.trans hb)
      exact ⟨v.1, v.2, (relativeDifferential_apply P hcov v).trans
        (congrArg (fun c : P.cochains ρ π (q + 1) => ⇑c.1) hd)⟩
  · intro y
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (X.homologyπ q)).1 inferInstance y
    obtain ⟨v, hv⟩ := (he q).2 ((X.iCycles q).hom z)
    have hd : relativeDifferential P hcov v = 0 := (he (q + 1)).1 (by
      rw [map_zero, ← hs q v _ (relativeDifferential_apply P hcov v), hv]
      exact ConcreteCategory.congr_hom (X.iCycles_d q (q + 1)) z)
    have hvd : chevalleyEilenbergDifferential π q v.1 = 0 := by
      rw [relativeDifferential_apply P hcov v, hd]
      rfl
    let u : P.cocycles ρ π q := ⟨v.1, v.2, LinearMap.mem_ker.mpr hvd⟩
    let l := X.liftCycles (relativeCocycleHom P X s q) (q + 1) (by simp)
      (relativeCocycleHom_d P X s hs q)
    have hl : l.hom u = z := by
      apply (ModuleCat.mono_iff_injective (X.iCycles q)).1 inferInstance
      change (l ≫ X.iCycles q).hom u = _
      rw [HomologicalComplex.liftCycles_i]
      exact hv
    refine ⟨Submodule.Quotient.mk u, ?_⟩
    rw [relativeCohomologyToHomology_mk]
    exact congrArg (X.homologyπ q).hom hl

end RelativeComplexMap

namespace PEL.HarrisTaylorCMWeilLevel

open AlgebraInvolution Langlands.Cohomology.CompactScalarExtensionMap
  Langlands.Shimura.KottwitzReal

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  (U : SmallCMLevel D)
  {K W : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup W] [Module K W]
  [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "P" => D.archimedeanPair C
local notation "S" => cmHarrisFullLevelFunctions D U
local notation "Wℂ" => ℂ ⊗[K] W
local notation "ρT" => cmHarrisFullTensorCompactAction D C U ρ
local notation "πT" => cmHarrisFullTensorLieAction D C U ρ
local notation "Ω" => sectionsComplex (cmHarrisFullFormComplex D C U (cmHarrisComplexCoefficientAction D ρ))
local notation "β" => cmHarrisFullCochainSection D C U ρ

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

private local instance : AddCommGroup S := Submodule.addCommGroup _

private local instance : AddCommGroup (S ⊗[ℂ] Wℂ) :=
  TensorProduct.addCommGroup (R := ℂ) («M» := S) (N := Wℂ)

private local instance : LieRing (Module.End ℂ (S ⊗[ℂ] Wℂ)) :=
  @LieRing.ofAssociativeRing _ (Module.End.instRing (R := ℂ) (N₁ := S ⊗[ℂ] Wℂ))

omit [IsCMField F] [Module.Finite K W] in
private theorem fullTensor_covariant (k : D.archimedeanCentralizer C) (x : D.complexLieAlgebra)
    (v : S ⊗[ℂ] Wℂ) : ρT k (πT x v) = πT ((P).ad k x) (ρT k v) := by
  refine tensor_hcov (P) ?_ (D.coefficientKRepresentation_coefficientLie C ρ) k x v
  intro k x w
  apply Subtype.ext
  exact LinearMap.congr_fun (D.rationalKAction_rationalLie C k x) w.val

/-- The cochain comparison induces an equivalence with the cohomology of global forms. -/
def cmHarrisFullCochainCohomologyEquiv (q : ℕ) :
    (P).cohomology ρT πT q ≃ₗ[ℂ] (Ω).homology q :=
  LinearEquiv.ofBijective
    (relativeCohomologyToHomology (P) (Ω) (β) (fun _ => cmHarrisFullCochainSection_d D C U ρ) q)
    (relativeCohomologyToHomology_bijective (P) (fullTensor_covariant D C U ρ) (Ω) (β)
      (fun _ => cmHarrisFullCochainSection_d D C U ρ)
      (fun m => (cmHarrisFullCochainEquiv D C U ρ m).bijective) q)

end PEL.HarrisTaylorCMWeilLevel
end Langlands.Shimura
