import Langlands.Endoscopy.ConnectedCentreBoundary
import Langlands.Endoscopy.Weighted.DiagramCentersProof

/-! # Actions on the lattice of a central enlargement for a matching torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard ConnectedCentreDatum

universe u v

variable (D : BasedDatum.{u,v,v}) {Γ : Type*} [Group Γ]

/-- A character action and a pinned action differing pointwise by the Weyl group. -/
structure LieTorusTwist (Γ : Type*) [Group Γ] where
  pin : Γ →* D.datum.Aut
  torus : Γ →* D.datum.Aut
  weyl : ∀ g, ∃ w : D.datum.weylGroup, torus g = w.val * pin g

namespace LieTorusTwist

variable {D} (A : LieTorusTwist D Γ)

/-- The untwisted pair. -/
def pinned : LieTorusTwist D Γ where
  pin := A.pin
  torus := A.pin
  weyl g := ⟨1, (one_mul (A.pin g)).symm⟩

/-- The action on original cocharacters is contragredient. -/
def original : Representation ℤ Γ D.Y where
  toFun g := (A.torus g⁻¹).coweightMap
  map_one' := by
    rw [inv_one, map_one]
    rfl
  map_mul' g h := by
    rw [mul_inv_rev, map_mul]
    rfl

private theorem span_mem (a : D.datum.Aut) (q : Q D) : a.weightMap q.val ∈ Q D := by
  have h : Q D ≤ (Q D).comap a.weightMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change a.weightMap (D.datum.root i) ∈ Q D
    rw [RootPairing.Hom.root_weightMap_apply]
    exact (D.datum.rootSpanMem ℤ _).property
  exact h q.property

private theorem diff_mem (g : Γ) (x : X D) :
    (A.torus g).weightMap (restrict D x) - (A.pin g).weightMap x.2 ∈ Q D := by
  obtain ⟨w, hw⟩ := A.weyl g
  rw [hw]
  change w • ((A.pin g).weightMap (restrict D x)) - (A.pin g).weightMap x.2 ∈ Q D
  rw [← sub_add_sub_cancel _ ((A.pin g).weightMap (restrict D x))]
  apply (Q D).add_mem (DiagramCentersProof.weyl_sub_mem _ w _)
  rw [← map_sub]
  change (A.pin g).weightMap (x.1.val + x.2 - x.2) ∈ Q D
  rw [add_sub_cancel_right]
  exact span_mem (A.pin g) x.1

/-- Act on the two characters of a compatible pair by the torus and pinned
coordinates respectively, expressed in the coordinates `(q,x)`. -/
def charMap (g : Γ) : X D →ₗ[ℤ] X D where
  toFun x := (⟨_, A.diff_mem g x⟩, (A.pin g).weightMap x.2)
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change (A.torus g).weightMap (restrict D (x + y)) - (A.pin g).weightMap (x.2 + y.2) =
        _ - _ + (_ - _)
      rw [map_add, map_add, map_add]
      abel
    · exact map_add (A.pin g).weightMap x.2 y.2
  map_smul' n x := by
    apply Prod.ext
    · apply Subtype.ext
      change (A.torus g).weightMap (restrict D (n • x)) - (A.pin g).weightMap (n • x.2) =
        n • (_ - _)
      rw [map_smul, map_smul, map_smul, smul_sub]
    · exact map_smul (A.pin g).weightMap n x.2

@[simp] theorem restrict_charMap (g : Γ) (x : X D) :
    restrict D (A.charMap g x) = (A.torus g).weightMap (restrict D x) :=
  sub_add_cancel _ _

@[simp] theorem snd_charMap (g : Γ) (x : X D) :
    (A.charMap g x).2 = (A.pin g).weightMap x.2 := rfl

private theorem ext_pair {x y : X D} (h : restrict D x = restrict D y) (h' : x.2 = y.2) : x = y :=
  (pullbackEquiv D).injective (Subtype.ext (Prod.ext h h'))

/-- The character action on the enlargement. -/
def chars : Representation ℤ Γ (X D) where
  toFun := A.charMap
  map_one' := by
    apply LinearMap.ext
    intro x
    apply ext_pair
    · rw [restrict_charMap, map_one]
      rfl
    · rw [snd_charMap, map_one]
      rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    rw [Module.End.mul_apply]
    apply ext_pair
    · rw [restrict_charMap, restrict_charMap, restrict_charMap, map_mul]
      rfl
    · rw [snd_charMap, snd_charMap, snd_charMap, map_mul]
      rfl

/-- Dual action on the enlarged cocharacters. -/
def cochars : Representation ℤ Γ (Y D) where
  toFun g := (A.chars g⁻¹).dualMap
  map_one' := by
    rw [inv_one, map_one]
    rfl
  map_mul' g h := by
    rw [mul_inv_rev, map_mul]
    rfl

theorem intertwine (g : Γ) (y : D.Y) :
    embed D (A.original g y) = A.cochars g (embed D y) := by
  apply LinearMap.ext
  intro x
  change D.datum.toLinearMap (restrict D x) ((A.torus g⁻¹).coweightEquiv y) =
    D.datum.toLinearMap (restrict D (A.charMap g⁻¹ x)) y
  rw [restrict_charMap, ← RootPairing.Equiv.toLinearMap_weightEquiv]
  rfl

theorem quotient_chars (g : Γ) (q : Q D) :
    A.chars g (quotientChars D q) = A.pinned.chars g (quotientChars D q) := by
  change A.charMap g _ = A.pinned.charMap g _
  apply ext_pair
  · rw [restrict_charMap, restrict_charMap, restrict_quotientChars, map_zero, map_zero]
  · rfl

theorem quotient_cochars (g : Γ) (y : Y D) :
    quotientCochar D (A.cochars g y) = quotientCochar D (A.pinned.cochars g y) := by
  apply LinearMap.ext
  intro q
  exact congrArg y (A.quotient_chars g⁻¹ q)

theorem pinned_fixed {g : Γ} (hg : A.pin g = 1) (b : Y D) :
    A.pinned.cochars g b = b := by
  have eq : A.pin g⁻¹ = 1 := by rw [map_inv, hg, inv_one]
  apply LinearMap.ext
  intro x
  apply congrArg b
  change A.pinned.charMap g⁻¹ x = x
  apply ext_pair
  · rw [restrict_charMap, show A.pinned.torus g⁻¹ = 1 from eq]
    rfl
  · rw [snd_charMap, show A.pinned.pin g⁻¹ = 1 from eq]
    rfl

theorem central_fixed {g : Γ} (hg : A.pin g = 1) (y : Module.Dual ℤ D.X) :
    A.cochars g ((LinearMap.snd ℤ (Q D) D.X).dualMap y) =
      (LinearMap.snd ℤ (Q D) D.X).dualMap y := by
  apply LinearMap.ext
  intro x
  change y (A.charMap g⁻¹ x).2 = y x.2
  rw [snd_charMap, map_inv, hg, inv_one]
  rfl

theorem inertia_weyl {g : Γ} (hg : A.pin g = 1) :
    ∃ w : D.datum.weylGroup, ∀ y, A.original g⁻¹ y = w.val.coweightMap y := by
  obtain ⟨w, hw⟩ := A.weyl g
  rw [hg, mul_one] at hw
  refine ⟨w, fun y => ?_⟩
  change (A.torus g⁻¹⁻¹).coweightMap y = _
  rw [inv_inv, hw]

end LieTorusTwist
end Langlands.Endoscopy.Weighted
