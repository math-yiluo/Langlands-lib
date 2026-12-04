import Langlands.Cohomology.SiteCech.FiniteOpenCoverTerms
import Langlands.Cohomology.InverseLimit.ReductionTowerCokernel
import Langlands.Cohomology.DivisibleSystem.ReductionAdic

/-! # Reduction diagrams of the cochains of a finite open cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Langlands.Cohomology.DivisibleSystem

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.SiteCech

variable {X : TopCat.{0}} {k : ℕ} (U : Fin k → Opens X)
  (hU : ∀ x : X, ∃ i : Fin k, x ∈ U i) (R : Type) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "P" => finiteOpenCoverCechPresentation U hU
set_option hygiene false in
local notation "F" => finiteOpenCoverCochains U hU R
set_option hygiene false in
local notation "I(" n ")" => Fin ((P).size n)
set_option hygiene false in
local notation "V(" n "," i ")" => (P).index n i
set_option hygiene false in
local notation "e(" L "," n ")" => finiteOpenCoverCochainTermEquiv U hU R L n

variable (ℓ : ℕ) (L : X.Sheaf Mod) (T : ℕᵒᵖ ⥤ X.Sheaf Mod)
  (π : (Functor.const ℕᵒᵖ).obj L ⟶ T)

set_option hygiene false in
local notation "K" => (F).obj L
set_option hygiene false in
local notation "K'" => T ⋙ F
set_option hygiene false in
local notation "p(" i "," O ")" => (π.app i).hom.app (op O)

/-- The projections from the integral sheaf give compatible projections on cochains. -/
def finiteOpenCoverCochainProjection : (Functor.const ℕᵒᵖ).obj K ⟶ K' where
  app i := (F).map (π.app i)
  naturality {i j} f := by
    change 𝟙 K ≫ (F).map (π.app j) = (F).map (π.app i) ≫ (F).map (T.map f)
    rw [Category.id_comp, ← (F).map_comp]
    exact congrArg (F).map (by simpa using π.naturality f)

set_option hygiene false in
local notation "πC" => finiteOpenCoverCochainProjection U hU R L T π

private theorem powSMul_cochain_f (C : CochainComplex Mod ℕ) (m n : ℕ) (x : C.X n) :
    (powSMul ℓ m C).f n x = (ℓ : R) ^ m • x := by
  change (powSMul ℓ m (C.X n)) x = _
  exact powSMul_moduleCat_hom_apply ℓ (C.X n) m x

variable
  (hzero : ∀ (i : ℕᵒᵖ) (n : ℕ) (j : I(n)) (x : L.obj.obj (op V(n,j))),
    p(i,V(n,j)) ((ℓ : R) ^ i.unop • x) = 0)
  (hsurj : ∀ (i : ℕᵒᵖ) (n : ℕ) (j : I(n)), Function.Surjective (p(i,V(n,j))))
  (hker : ∀ (i : ℕᵒᵖ) (n : ℕ) (j : I(n)) (x : L.obj.obj (op V(n,j))),
    p(i,V(n,j)) x = 0 → ∃ y : L.obj.obj (op V(n,j)), (ℓ : R) ^ i.unop • y = x)

include hzero in
private theorem cochainProjection_comp_powSMul_zero (i : ℕᵒᵖ) :
    powSMul ℓ i.unop K ≫ (πC).app i = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (e(T.obj i,n)).injective
  funext j
  change e(T.obj i,n) (((F).map (π.app i)).f n ((powSMul ℓ i.unop K).f n x)) j =
    e(T.obj i,n) 0 j
  rw [map_zero, finiteOpenCoverCochainTermEquiv_map, powSMul_cochain_f, map_smul]
  exact hzero i n j _

include hsurj in
private theorem cochainProjection_surjective (i : ℕᵒᵖ) (n : ℕ) :
    Function.Surjective (((πC).app i).f n) := by
  intro t
  choose x hx using fun j => hsurj i n j (e(T.obj i,n) t j)
  refine ⟨(e(L,n)).symm x, (e(T.obj i,n)).injective ?_⟩
  funext j
  change e(T.obj i,n) (((F).map (π.app i)).f n ((e(L,n)).symm x)) j = _
  rw [finiteOpenCoverCochainTermEquiv_map]
  have h1 : e(((Functor.const ℕᵒᵖ).obj L).obj i,n) ((e(L,n)).symm x) j = x j :=
    congrFun (LinearEquiv.apply_symm_apply (e(L,n)) x) j
  rw [h1]
  exact hx j

include hker in
private theorem cochainProjection_kernel (i : ℕᵒᵖ) (n : ℕ) (x : (K).X n)
    (hx : ((πC).app i).f n x = 0) : ∃ y : (K).X n, (ℓ : R) ^ i.unop • y = x := by
  have hz (j : I(n)) : p(i,V(n,j)) (e(L,n) x j) = 0 := by
    have he := congrArg (fun z => e(T.obj i,n) z j) hx
    change e(T.obj i,n) (((F).map (π.app i)).f n x) j = e(T.obj i,n) 0 j at he
    rw [finiteOpenCoverCochainTermEquiv_map, map_zero] at he
    exact he
  choose y hy using fun j => hker i n j (e(L,n) x j) (hz j)
  refine ⟨(e(L,n)).symm y, (e(L,n)).injective ?_⟩
  funext j
  rw [map_smul, LinearEquiv.apply_symm_apply]
  exact hy j

/-- If the sheaf projections are reductions on every tuple intersection, their
Čech cochains are canonically the reductions of the integral cochain complex. -/
def finiteOpenCoverReductionTowerIso : reductionTower ℓ K ≅ K' := by
  let h0 := cochainProjection_comp_powSMul_zero U hU R ℓ L T π hzero
  exact reductionTowerProjectionIso K ℓ K' πC h0
    (isCokernel_of_degreewise_projection K ℓ K' πC h0
      (cochainProjection_surjective U hU R L T π hsurj)
      (cochainProjection_kernel U hU R ℓ L T π hker))

end Langlands.Cohomology.SiteCech
