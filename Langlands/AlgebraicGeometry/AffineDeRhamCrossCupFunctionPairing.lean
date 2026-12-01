import Langlands.AlgebraicGeometry.AffineCechFunctionCrossPairing
import Langlands.AlgebraicGeometry.AffineDeRhamProductCrossCupH2
import Langlands.AlgebraicGeometry.AffineDeRhamRefinementChartIndependence
import Langlands.AlgebraicGeometry.AffineCechDeRhamStructureH1

/-! # The function pairing on degree-two de Rham classes of a product cover -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open Langlands.Cohomology Langlands.Cohomology.ModuleComplex
open Langlands.AlgebraicGeometry.Picard
open scoped TensorProduct
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

section Refinement

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  [IsSeparated f] {κ : Type u} [Fintype κ] [LinearOrder κ]
  (E : SheafOfModules.free (R := X.ringCatSheaf) κ ≅ Langlands.Scheme.relativeDifferentials f)
  (U V : Scheme.AffineOpenCover.{u} X) [Fintype U.I₀] [Fintype V.I₀]
  (β : V.I₀ → U.I₀) (hβ : ∀ i, coverOpens V i ≤ coverOpens U (β i))

include E in
/-- With a global finite frame of relative differentials, refinement of
affine covers induces isomorphisms on the Čech cohomology of functions. -/
theorem quasiIsoAt_functionRefinement (p : ℕ) :
    QuasiIsoAt ((moduleCechRefinement U V β hβ).app (functions f)) p := by
  have h₀ := quasiIsoAt_framedExteriorRefinement f E 0 U V β hβ p
  have nat := (moduleCechRefinement U V β hβ).naturality (exteriorFormsZeroIso f).hom
  rw [← quasiIsoAt_iff_comp_left ((moduleCechComplex U).mapIso (exteriorFormsZeroIso f)).hom]
  change QuasiIsoAt ((moduleCechComplex U).map (exteriorFormsZeroIso f).hom ≫
    (moduleCechRefinement U V β hβ).app (functions f)) p
  rw [nat]
  exact (quasiIsoAt_iff_comp_right _ ((moduleCechComplex V).map (exteriorFormsZeroIso f).hom) p).mpr h₀

include E in
/-- A degree-two function cocycle whose refinement is a coboundary is a coboundary. -/
theorem functionCochain_mem_range_of_refinement (x : Cochains U (functions f) 2)
    (hx : cechD U (functions f) 2 x = 0)
    (hr : ((moduleCechRefinement U V β hβ).app (functions f)).f 2 x ∈
      LinearMap.range (cechD V (functions f) 1)) :
    x ∈ LinearMap.range (cechD U (functions f) 1) := by
  obtain ⟨hinj, -⟩ := (natCochain_quasiIsoAt_iff_cycle_tests _ 2).mp
    (quasiIsoAt_functionRefinement f E U V β hβ 2)
  have dU₁ : ((moduleCechComplex U).obj (functions f)).d (2 - 1) 2 =
      ModuleCat.ofHom (cechD U (functions f) 1) := moduleCechComplex_d U (functions f) 1
  have dV₁ : ((moduleCechComplex V).obj (functions f)).d (2 - 1) 2 =
      ModuleCat.ofHom (cechD V (functions f) 1) := moduleCechComplex_d V (functions f) 1
  have dU₂ : ((moduleCechComplex U).obj (functions f)).d 2 (2 + 1) =
      ModuleCat.ofHom (cechD U (functions f) 2) := moduleCechComplex_d U (functions f) 2
  have h := hinj x (by rw [dU₂]; exact hx) (by rw [dV₁]; exact hr)
  rw [dU₁] at h
  exact h

end Refinement

section Cocycles

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (U : Scheme.AffineOpenCover.{u} X)

/-- The function cochain of a degree-two de Rham cocycle is a Čech cocycle. -/
lemma cechD_cocyclesTwo_fst (z : cocyclesTwo f U) : cechD U (functions f) 2 z.val.1 = 0 :=
  congrArg Prod.fst (LinearMap.mem_ker.mp z.property)

/-- A degree-one function cocycle vanishes on constant tuples. -/
lemma cocycle_apply_const (a : Cochains U (functions f) 1) (ha : cechD U (functions f) 1 a = 0)
    (i : U.I₀) : a (fun _ => i) = 0 := by
  have h := congrFun ha (fun _ => i)
  rw [cechD_one_apply] at h
  have e₁ : restrictCochain (functions f) a (fun _ : Fin 3 => i) (1 : Fin 3).succAbove =
      restrictCochain (functions f) a (fun _ : Fin 3 => i) (0 : Fin 3).succAbove := rfl
  have e₂ : restrictCochain (functions f) a (fun _ : Fin 3 => i) (2 : Fin 3).succAbove =
      restrictCochain (functions f) a (fun _ : Fin 3 => i) (0 : Fin 3).succAbove := rfl
  rw [e₁, e₂, sub_self, zero_add, Pi.zero_apply] at h
  have hle : inter (coverOpens U) (fun _ : Fin 2 => i) ≤ inter (coverOpens U) (fun _ : Fin 3 => i) :=
    le_iInf fun _ => Langlands.Cohomology.Cech.inter_le_apply (U := coverOpens U)
      (fun _ : Fin 2 => i) 0
  have h' := congrArg (Cech.restrictModule (functions f) hle) h
  rw [map_zero] at h'
  change Cech.restrictModule (functions f) hle (Cech.restrictModule (functions f)
    (inter_le_comp (U := coverOpens U) (fun _ : Fin 3 => i) (0 : Fin 3).succAbove)
    (a (fun _ => i))) = 0 at h'
  rw [Cech.restrictModule_restrictModule] at h'
  exact (Cech.restrictModule_self (functions f) _ (a fun _ => i)).symm.trans h'

end Cocycles

section Pairing

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  [IsSeparated πX] [IsSeparated πY] [Fintype U.I₀] [DecidableEq U.I₀] [Fintype V.I₀]
  [DecidableEq V.I₀] [Smooth πP] [IsSeparated πP]
  (φ : Module.Dual R (Cochains U (functions πX) 1)) (ψ : Module.Dual R (Cochains V (functions πY) 1))
  (hφ : φ ∘ₗ cechD U (functions πX) 0 = 0) (hψ : ψ ∘ₗ cechD V (functions πY) 0 = 0)

local notation "W" => productAffineCover hP U V

include hφ hψ in
/-- The cross pairing of function cochains, evaluated on the function part of
degree-two de Rham classes of the product cover. -/
def functionPairingH2 : H2 πP (W) →ₗ[R] R :=
  (boundariesTwo πP (W)).liftQ
    (crossPairing hπ hP U V φ ψ ∘ₗ LinearMap.fst R _ _ ∘ₗ (cocyclesTwo πP (W)).subtype)
    (fun z hz => by
      obtain ⟨y, hy⟩ := (mem_boundariesTwo_iff πP (W) z).mp hz
      apply LinearMap.mem_ker.mpr
      change crossPairing hπ hP U V φ ψ (z : C2 πP (W)).1 = 0
      rw [← hy, D1_apply]
      exact crossPairing_cechD hπ hP U V φ ψ hφ hψ y.1)

lemma functionPairingH2_class (z : cocyclesTwo πP (W)) :
    functionPairingH2 hπ hP U V φ ψ hφ hψ ((boundariesTwo πP (W)).mkQ z) =
      crossPairing hπ hP U V φ ψ z.val.1 :=
  rfl

/-- On the cross cup of two degree-one classes, the function pairing is the
product of the two functionals on the function cochains of representatives. -/
theorem functionPairingH2_crossCupH1_tmul [Smooth πX] [Smooth πY] [Finite U.I₀] [Finite V.I₀]
    (x : cocycles πX U) (y : cocycles πY V) :
    functionPairingH2 hπ hP U V φ ψ hφ hψ
        (crossCupH1 hπ hP U V ((boundaries πX U).mkQ x ⊗ₜ[R] (boundaries πY V).mkQ y)) =
      φ x.val.1 * ψ y.val.1 := by
  let a := LocalPullbacks.ofMorphism (U := W) (V := U) (⊥ : Ideal R) p₁ hπ Prod.fst
    (productAffineCover_le_fstPreimage hP U V)
  let b := LocalPullbacks.ofMorphism (U := W) (V := V) (⊥ : Ideal R) p₂ (hP.w.symm.trans hπ)
    Prod.snd (productAffineCover_le_sndPreimage hP U V)
  have hclass := cupH1ToH2_class πP (W) (a.cocyclePullback (Ideal.bot_mul _) x)
    (b.cocyclePullback (Ideal.bot_mul _) y)
  have ha := cochainOne_ofMorphism (U := W) (V := U) p₁ hπ Prod.fst
    (productAffineCover_le_fstPreimage hP U V) x.val
  have hb := cochainOne_ofMorphism (U := W) (V := V) p₂ (hP.w.symm.trans hπ) Prod.snd
    (productAffineCover_le_sndPreimage hP U V) y.val
  have hx : cechD U (functions πX) 1 x.val.1 = 0 :=
    congrArg Prod.fst (LinearMap.mem_ker.mp x.property)
  rw [crossCupH1_tmul]
  refine (congrArg (functionPairingH2 hπ hP U V φ ψ hφ hψ) hclass).trans ?_
  rw [functionPairingH2_class]
  change crossPairing hπ hP U V φ ψ
    (cupOneCochain πP (W) (a.cochainOne (Ideal.bot_mul _) x.val)
      (b.cochainOne (Ideal.bot_mul _) y.val)).1 = _
  rw [ha, hb]
  exact crossPairing_crossCochain hπ hP U V φ ψ x.val.1 y.val.1
    (cocycle_apply_const πX U x.val.1 hx)

/-- A degree-two class that refines to the first Chern class of a line bundle
has vanishing function pairing, when the product has a global finite frame of
relative differentials. -/
theorem functionPairingH2_eq_zero_of_refinesToFirstChern {κ : Type u} [Fintype κ]
    [LinearOrder κ]
    (E : SheafOfModules.free (R := P.ringCatSheaf) κ ≅ Langlands.Scheme.relativeDifferentials πP)
    (L : LineBundle P) (c : H2 πP (W)) (hc : RefinesToFirstChern πP (W) L c) :
    functionPairingH2 hπ hP U V φ ψ hφ hψ c = 0 := by
  obtain ⟨V₁, hV₁, ρ, hρ, e, he⟩ := hc
  have := Fintype.ofFinite V₁.I₀
  have : Fintype (W).I₀ := Fintype.ofFinite _
  obtain ⟨z, rfl⟩ := (boundariesTwo πP (W)).mkQ_surjective c
  rw [refinementH2_class, firstChernClass, Submodule.mkQ_apply, Submodule.mkQ_apply] at he
  obtain ⟨y, hy⟩ := (mk_eq_mk_iff πP V₁ _ _).mp he
  have h₁ : ((moduleCechRefinement (W) V₁ ρ hρ).app (functions πP)).f 2 z.val.1 =
      cechD V₁ (functions πP) 1 y.1 := by
    have h := congrArg Prod.fst hy
    rw [D1_apply] at h
    change cechD V₁ (functions πP) 1 y.1 =
      (refinementTwoCochain πP (W) V₁ ρ hρ z.val).1 - (firstChernCocycle πP V₁ L e).1 at h
    rw [firstChernCocycle_fst, sub_zero] at h
    exact h.symm
  obtain ⟨g, hg⟩ := functionCochain_mem_range_of_refinement πP E (W) V₁ ρ hρ z.val.1
    (cechD_cocyclesTwo_fst πP (W) z) ⟨y.1, h₁.symm⟩
  rw [functionPairingH2_class, ← hg]
  exact crossPairing_cechD hπ hP U V φ ψ hφ hψ g

end Pairing

end Langlands.AlgebraicGeometry.AffineCechDeRham
