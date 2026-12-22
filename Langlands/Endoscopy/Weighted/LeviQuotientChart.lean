import Langlands.Endoscopy.Weighted.GeneratorJet
import Langlands.Endoscopy.Weighted.KostantLevi

/-! # Comparing toral jets in ambient and Levi coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V]

/-- Character coordinates for a root datum of the Levi on the full ambient lattice. -/
structure LeviQuotientChart (D : BasedDatum) (S : Set D.I) (P : RootDatum ι U V) where
  weight : D.X ≃ₗ[ℤ] U
  index : ι ≃ S
  root (i : ι) : weight (D.datum.root (index i)) = P.root i
  pairing (i : ι) (χ : D.X) :
    P.toLinearMap (weight χ) (P.coroot i) = D.datum.toLinearMap χ (D.datum.coroot (index i))

namespace LeviQuotientChart

variable {D : BasedDatum} {S : Set D.I} {P : RootDatum ι U V}
  (C : LeviQuotientChart D S P)

/-- The full Weyl quotient uses the identity chart. -/
def full (D : BasedDatum) : LeviQuotientChart D Set.univ D.datum where
  weight := LinearEquiv.refl ℤ _
  index := (Equiv.Set.univ D.I).symm
  root _ := rfl
  pairing _ _ := rfl

section Pinning
open _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
universe u

/-- Forget the pinning while retaining the lattice and root identifications. -/
def ofPinning {L : Type u} [Field L] {M : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom M.X.hom] {p : SplitPinning M} (B : LeviCoordinates p D S) :
    LeviQuotientChart D S p.rootDatum :=
  ⟨B.weight, B.index, B.root, B.pairing⟩
end Pinning

/-- Transport a lattice automorphism from the ambient coordinates. -/
def conjugate : (D.X ≃ₗ[ℤ] D.X) →* (U ≃ₗ[ℤ] U) where
  toFun w := (C.weight.symm.trans w).trans C.weight
  map_one' := by ext x; exact C.weight.apply_symm_apply x
  map_mul' a b := by
    ext x
    change C.weight (a (b (C.weight.symm x))) =
      C.weight (a (C.weight.symm (C.weight (b (C.weight.symm x)))))
    rw [LinearEquiv.symm_apply_apply]

theorem conjugate_apply (w : D.X ≃ₗ[ℤ] D.X) (χ : D.X) :
    C.conjugate w (C.weight χ) = C.weight (w χ) := by
  change C.weight (w (C.weight.symm (C.weight χ))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem weyl_image : (leviWeyl D S).map C.conjugate =
    ((RootPairing.Equiv.weightHom P).domRestrict P.weylGroup).range := by
  have href (i : ι) : C.conjugate (D.datum.reflection (C.index i)) = P.reflection i := by
    ext x
    obtain ⟨χ, rfl⟩ := C.weight.surjective x
    rw [conjugate_apply, RootPairing.reflection_apply, RootPairing.reflection_apply,
      map_sub, map_smul, C.root]
    exact congrArg (fun n : ℤ => C.weight χ - n • P.root i) (C.pairing i χ).symm
  rw [P.range_weylGroup_weightHom, leviWeyl, MonoidHom.map_closure]
  apply congrArg Subgroup.closure
  ext w
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := C.index.surjective ⟨j, hj⟩
    exact ⟨i, by rw [← href, hi]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨_, (C.index i).property, rfl⟩, href i⟩

variable (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]

/-- The two algebras of polynomial functions in character coordinates. -/
def functions : toralAlgebra k D.X ≃ₐ[k] toralAlgebra k U :=
  AlgEquiv.ofAlgHom (toralMap k C.weight.toLinearMap) (toralMap k C.weight.symm.toLinearMap)
    (toralAlgHom_ext k fun x => by simp) (toralAlgHom_ext k fun x => by simp)

@[simp] theorem functions_linear (χ : D.X) :
    C.functions k (toralLinear k χ) = toralLinear k (C.weight χ) :=
  toralMap_linear k C.weight.toLinearMap χ

private theorem intertwine {a : leviWeyl D S} {w : P.weylGroup}
    (hw : C.conjugate a.val = w.val.weightEquiv) (f : toralAlgebra k D.X) :
    C.functions k (leviAction k S a f) = toralAction k P w (C.functions k f) := by
  have he : (C.functions k).toAlgHom.comp (leviAction k S a) =
      (toralAction k P w).comp (C.functions k).toAlgHom := by
    apply toralAlgHom_ext
    intro χ
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, leviAction_linear,
      functions_linear, functions_linear, toralAction_linear]
    exact congrArg (toralLinear k) ((C.conjugate_apply a.val χ).symm.trans
      (DFunLike.congr_fun hw _))
  exact DFunLike.congr_fun he f

theorem invariant_iff (f : toralAlgebra k D.X) :
    (∀ a, leviAction k S a f = f) ↔ C.functions k f ∈ toralInvariants k P := by
  constructor
  · intro hf w
    have hm : w.val.weightEquiv ∈ (leviWeyl D S).map C.conjugate := by
      rw [C.weyl_image]
      exact ⟨w, rfl⟩
    obtain ⟨a, ha, hw⟩ := hm
    rw [← C.intertwine k (a := ⟨a, ha⟩) (w := w) hw, hf]
  · intro hf a
    have hm := Subgroup.mem_map_of_mem C.conjugate a.property
    rw [C.weyl_image] at hm
    obtain ⟨w, hw⟩ := hm
    exact (C.functions k).injective ((C.intertwine k (a := a) (w := w) hw.symm f).trans (hf w))

/-- Point of the split toral space in the Levi coordinates. -/
def lift (X : ToralPoint D K) : toralAlgebra k U →ₐ[k] K :=
  (toralValue k X).comp (C.functions k).symm.toAlgHom

@[simp] theorem lift_functions (X : ToralPoint D K) (f : toralAlgebra k D.X) :
    C.lift k X (C.functions k f) = toralValue k X f := by simp [lift]

@[simp] theorem lift_linear (X : ToralPoint D K) (χ : D.X) :
    C.lift k X (toralLinear k (C.weight χ)) = X χ := by
  rw [← functions_linear, lift_functions, toralValue_linear]

/-- Point of the actual invariant quotient. -/
def point (X : ToralPoint D K) : toralInvariants k P →ₐ[k] K :=
  (C.lift k X).comp (toralInvariants k P).val

theorem jet_iff (v : AddValuation K (WithTop ℝ)) (n : ℕ) (X Y : ToralPoint D K) :
    LeviInvariantJet k S v n X Y ↔ JetValues v (n : ℝ) (C.point k X) (C.point k Y) := by
  constructor
  · intro h f
    exact h ((C.functions k).symm f.val) ((C.invariant_iff k _).mpr
      (by rw [AlgEquiv.apply_symm_apply]; exact f.property))
  · intro h f hf
    have he := h ⟨_, (C.invariant_iff k f).mp hf⟩
    change _ ≤ v (C.lift k X (C.functions k f) - C.lift k Y (C.functions k f)) at he
    rwa [lift_functions, lift_functions] at he

theorem integral [Finite k] {v : AddValuation K (WithTop ℝ)} {X : ToralPoint D K}
    (h : ∀ χ, 0 ≤ v (X χ)) (f : toralInvariants k P) : 0 ≤ v (C.point k X f) :=
  toralValue_integral h ((C.functions k).symm f.val)

end LeviQuotientChart
end Langlands.Endoscopy.Weighted
