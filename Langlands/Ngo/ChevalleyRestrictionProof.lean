import Langlands.Ngo.ChevalleyConjugacy
import Langlands.Ngo.ChevalleyIntegral

/-! # Chevalley restriction of adjoint invariants -/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo

namespace Chevalley

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "T" => p.torus.toGrp
local notation "S" => toralAlgebra k (characterLattice p.torus)
local notation "C" => Lie.functionAlgebra G
local notation "W" => toralInvariants k p.rootDatum

private theorem adjoint_one {A : Type u} [CommRing A] [Algebra k A]
    (v : Additive (lieKernel G A)) : adjoint G A 1 v = v :=
  congrArg (fun f : Module.End A (Additive (lieKernel G A)) => f v) (adjoint G A).map_one'

private theorem relative_action {A : Type u} [CommRing A] [Algebra k A]
    (a b : Lie.AffinePoints G A) {v w : Additive (lieKernel G A)}
    (h : adjoint G A a v = adjoint G A b w) : adjoint G A (b⁻¹ * a) v = w := by
  rw [adjoint_mul, h, ← adjoint_mul, inv_mul_cancel, adjoint_one]

private theorem compatible {L : Type u} [Field L] [Algebra k L] (g : Lie.AffinePoints G L)
    {ξ : lieKernel T L} {x : S →ₐ[k] L} (hx : IsToralTangent ξ x) (f : W)
    (A : Type u) [CommRing A] [Algebra k A] (i j : L →ₐ[k] A)
    (h : i.comp (Lie.evaluation G L (adjoint G L g (toralVector p ξ))) =
      j.comp (Lie.evaluation G L (adjoint G L g (toralVector p ξ)))) :
    i (x f.val) = j (x f.val) := by
  rw [conjugation_map, conjugation_map] at h
  have hv := (Lie.evaluation G A).injective h
  exact conjugacy p _ (tangent_map p hx i) (tangent_map p hx j) (relative_action _ _ hv) f

private theorem extend (hc : GoodCharacteristic k p.base) (f : W) :
    ∃ F : C, Extends p F f.val := by
  refine extends_of_generic p hc f.val ?_
  intro L _ _ g ξ x hx hinj
  have : IsIntegrallyClosed C := symmetric_normal (k := k) (Lie.identityCotangent G)
  exact descend (k := k) _ hinj (x f.val) (integral p g hx f.val)
    (compatible p g hx f)

variable {r : Lie.functionAlgebra G →ₐ[k] toralAlgebra k (characterLattice p.torus)} (hr : IsToralRestriction p r)

include hr in
private theorem restrict_injective (hc : GoodCharacteristic k p.base) {F H : adjointInvariants G}
    (h : r F.val = r H.val) : F = H := by
  obtain ⟨L, _, _, g, ξ, hinj⟩ := dominance p hc
  obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
  apply Subtype.ext
  apply hinj
  rw [F.property, H.property]
  have hr' : (e L ξ).comp r = Lie.evaluation G L (toralVector p ξ) := hr L ξ _ (he L ξ)
  rw [← hr']
  exact congrArg (e L ξ) h

include hr in
private theorem restrict_extension {F : C} {s : S} (h : Extends p F s) : r F = s := by
  obtain ⟨ξ, hξ⟩ := exists_universal p
  have hv := h S 1 ξ _ hξ
  rw [adjoint_one] at hv
  have hr' : r = Lie.evaluation G S (toralVector p ξ) := hr S ξ _ hξ
  rw [hr']
  exact hv

include hr in
private theorem bijective (hc : GoodCharacteristic k p.base) :
    ∃! e : adjointInvariants G ≃ₐ[k] W, IsChevalleyRestriction p e := by
  let m : adjointInvariants G →ₐ[k] W := (r.comp (adjointInvariants G).val).codRestrict W
    (restriction_mem p hr)
  have hi : Function.Injective m := fun _ _ h => restrict_injective p hr hc (congrArg Subtype.val h)
  have hs : Function.Surjective m := by
    intro f
    obtain ⟨F, hF⟩ := extend p hc f
    exact ⟨⟨F, invariant p hF hc⟩, Subtype.ext (restrict_extension p hr hF)⟩
  refine ⟨AlgEquiv.ofBijective m ⟨hi, hs⟩, ⟨r, hr, fun _ => rfl⟩, ?_⟩
  rintro e ⟨r', hr', he⟩
  obtain rfl := (existsUnique_restriction p).unique hr' hr
  exact AlgEquiv.ext fun f => Subtype.ext (he f)

end Chevalley

/-- Restriction to the pinned torus identifies adjoint and Weyl invariants under
Ngô's characteristic bound (Théorème 1.1.1). -/
theorem chevalleyRestriction : ChevalleyRestrictionStatement.{u} := by
  intro k _ G _ p hc
  obtain ⟨r, hr, _⟩ := Chevalley.existsUnique_restriction p
  exact Chevalley.bijective p hr hc

end Langlands.Ngo
