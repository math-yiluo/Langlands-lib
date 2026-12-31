import Langlands.Group.MatrixTorusExtension.Restriction
import Langlands.Group.MatrixTorusExtension.Isogeny
import Langlands.Group.MatrixTorusExtension.Product

/-! # A central isogeny realizing the given inclusion on the first factor -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.CommGroupScheme Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Weighted.LatticeExponential (Dual)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Group.MatrixTorusExtension

section Lattice

variable {M N K : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup K]

theorem complete_map [Module.Free ℤ M] (p : M →ₗ[ℤ] N) (hp : Function.Surjective p)
    (r : M →ₗ[ℤ] LinearMap.ker p) (e : LinearMap.ker p ≃ₗ[ℤ] K)
    (d : ℤ) (hd : d ≠ 0) (hr : ∀ x : LinearMap.ker p, r x = d • x) :
    let F := p.prod (e.toLinearMap.comp r)
    Function.Injective F ∧ ∀ x, ∃ y, F y = d • x := by
  intro F
  constructor
  · apply (injective_iff_map_eq_zero F).mpr
    intro y hy
    let z : LinearMap.ker p := ⟨y,congrArg Prod.fst hy⟩
    have h : e (r z) = 0 := congrArg Prod.snd hy
    rw [hr,map_eq_zero_iff e e.injective] at h
    exact congrArg Subtype.val ((smul_eq_zero.mp h).resolve_left hd)
  · rintro ⟨x,k⟩
    obtain ⟨y,rfl⟩ := hp x
    let z := e.symm k - r y
    refine ⟨d • y + z.val,Prod.ext ?_ ?_⟩
    · change p (d • y + z.val) = d • p y
      rw [map_add,map_smul,show p z = 0 from z.property,add_zero]
    · change e (r (d • y + z.val)) = d • k
      rw [map_add,map_smul,hr,← smul_add,show r y + z = e.symm k by unfold z; abel,
        map_smul,e.apply_symm_apply]

end Lattice

variable {n n₁ : ℕ} {Y Y₁ : Type} [AddCommGroup Y] [AddCommGroup Y₁]
  {H : Subgroup (ComplexGL n)} {j : Dual Y →* ComplexGL n}
  {H₁ : Subgroup (ComplexGL n₁)} {j₁ : Dual Y₁ →* ComplexGL n₁}
  {f : Y₁ →ₗ[ℤ] Y}

open DiagonalTorusLie
local notation "CBase" => Spec (CommRingCat.of ℂ)

structure Cover (A : Model H j) (B : Model H₁ j₁) (f : Y₁ →ₗ[ℤ] Y) where
  C : CommGroupScheme CBase
  hC : IsSplitTorus C.toGrp
  φ : A.G ⊗ C.toGrp ⟶ B.G
  t : prod A.S C ⟶ B.S
  square : incl A.i C ≫ φ = CommGroupScheme.groupHom t ≫ B.i
  pullback : ∀ x : characterLattice B.S, prodInl A.S C ≫ t ≫ x = A.restrict B f x
  central : IsCentralIsogeny φ

variable (A : Model H j) (B : Model H₁ j₁)

private theorem roots_map {C : CommGroupScheme CBase} (hC : IsSplitTorus C.toGrp)
    [IsAffineHom (A.G ⊗ C.toGrp).X.hom] [LocallyOfFiniteType (A.G ⊗ C.toGrp).X.hom]
    (hr : Set.BijOn f {y | IsCurveRoot H₁ j₁ y} {y | IsCurveRoot H j y})
    (F : characterLattice B.S →ₗ[ℤ] characterLattice (prod A.S C)) (hi : Function.Injective F)
    (hF : ∀ x ∈ GroupScheme.roots B.i, coordinates A.S C (F x) = (A.restrict B f x,0)) :
    Set.BijOn F (GroupScheme.roots B.i) (GroupScheme.roots (incl A.i C)) := by
  have h (x) (hx : x ∈ GroupScheme.roots B.i) : F x = prodFst A.S C ≫ A.restrict B f x :=
    (coordinates A.S C).injective ((hF x hx).trans (coords_fst _).symm)
  have hp := A.restrict_roots B hr
  refine ⟨fun x hx => ?_,hi.injOn,fun y hy => ?_⟩
  · rw [h x hx]
    exact fst_root _ A.hS hC (hp.mapsTo hx)
  · obtain ⟨α,hα,rfl⟩ := exists_root_of_mem_roots_tensor_comm C A.i A.hS hC hy
    obtain ⟨x,hx,rfl⟩ := hp.surjOn hα
    exact ⟨x,hx,h x hx⟩

theorem Model.cover [Module.Free ℤ Y] [Module.Free ℤ Y₁] [Module.Finite ℤ Y₁]
    (hj : IsChart H j) (hf : Function.Surjective f)
    (hr : Set.BijOn f {y | IsCurveRoot H₁ j₁ y} {y | IsCurveRoot H j y})
    (hn : ∀ w₁ ∈ H₁, w₁ ∈ Subgroup.normalizer (j₁.range : Set _) →
      ∃ w ∈ H, Compatible j j₁ f w w₁) : Nonempty (Cover A B f) := by
  obtain ⟨r,d,hd,hker,hinv,hzero⟩ := A.projection B hj hf hr hn
  let p := A.restrict B f
  let I := Fin (Module.finrank ℤ (LinearMap.ker p))
  let C := splitTorus.commGroupScheme CBase I
  have hC : IsSplitTorus C.toGrp := isSplitTorus_splitTorus I
  let e : LinearMap.ker p ≃ₗ[ℤ] characterLattice C :=
    (Module.finBasis ℤ (LinearMap.ker p)).equivFun.trans
      (splitTorus.characterLatticeEquiv ℂ I).toIntLinearEquiv.symm
  let L := p.prod (e.toLinearMap.comp r)
  obtain ⟨hi,hs⟩ := complete_map p (A.restrict_surjective B hf) r e d hd hker
  let F := (coordinates A.S C).symm.toLinearMap.comp L
  have he (x) : coordinates A.S C (F x) = (p x,e (r x)) := (coordinates A.S C).apply_symm_apply (L x)
  have hiF : Function.Injective F := (coordinates A.S C).symm.injective.comp hi
  have hG := DirectProduct.isConnectedReductive_tensor A.hG hC.isConnectedReductive
  have := hG.isAffineHom
  have := hG.smooth
  have hmax := product_maximal A.i A.hG A.hi hC
  have : IsClosedImmersion (incl A.i C).hom.hom.left := hmax.2.1
  have hroots := roots_map A B hC hr F hiF fun x hx => by rw [he,hzero x hx,e.map_zero]
  have hfull (x) : ∃ y, F y = d • x := by
    obtain ⟨y,hy⟩ := hs (coordinates A.S C x)
    refine ⟨y,(coordinates A.S C).injective ?_⟩
    rw [he,map_smul]
    exact hy
  have hlift (u : normalizerPoints B.i) : ∃ v : normalizerPoints (incl A.i C), ∀ x,
      F (weylAction B.i u x) = weylAction (incl A.i C) v (F x) := by
    obtain ⟨w,hw⟩ := A.intertwine B hj hn u
    obtain ⟨v,hv⟩ := product_action (C := C) A.i w
    refine ⟨v,fun x => ?_⟩
    change (coordinates A.S C).symm (A.restrict B f (weylAction B.i u x),e (r (weylAction B.i u x))) =
      weylAction (incl A.i C) v ((coordinates A.S C).symm (p x,e (r x)))
    rw [hw,hinv,hv]
  obtain ⟨φ,t,hsq,ht,hφ⟩ := centralIsogenyOfWeights hG B.hG (A.hS.tensor hC) B.hS
    (incl A.i C) B.i hmax B.hi F hiF ⟨d,hd,hfull⟩ hroots hlift
  refine ⟨C,hC,φ,t,hsq,fun x => ?_,hφ⟩
  rw [← ht]
  exact congrArg Prod.fst (he x)

end Langlands.Group.MatrixTorusExtension
