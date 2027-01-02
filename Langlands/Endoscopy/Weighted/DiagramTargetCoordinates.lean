import Langlands.Endoscopy.Weighted.DiagramCut
import Langlands.Endoscopy.TwistedTransferFactor.TorusQuotient
import Langlands.Endoscopy.Weighted.DiagramCoverTori

/-! # Target character coordinates from the twist on the source -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open Nonstandard TwistedTransferFactor DiagramCentersProof

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace DiagramTorusMaps
variable {D D' E A B : BasedDatum.{0,0,0}} (T : DiagramTorusMaps D D' E A B)

theorem pull_injective : Function.Injective T.pull := by
  intro x y h
  have he := congrArg T.back h
  rw [T.back_pull, T.back_pull] at he
  have := HasUniqueDiv.of_isTorsionFree ℤ D'.X
  exact nsmul_right_injective T.quotient.positive.ne' he

/-- The invariants are the entire image, integrally, even for a nonsaturated
image of one minus the twist. -/
theorem exists_pull_iff (x : D.X) : (∃ y, T.pull y = x) ↔ T.θ.weightEquiv x = x := by
  have hpair (z : D.X) (v : D.Y) :
      D.datum.toLinearMap (T.θ.weightEquiv z) (diagramTwist (D := D) T.θ v) =
        D.datum.toLinearMap z v := by
    rw [RootPairing.Equiv.toLinearMap_weightEquiv, diagramTwist, LinearEquiv.apply_symm_apply]
  constructor
  · rintro ⟨y, rfl⟩
    apply D.datum.toPerfPair.injective
    apply LinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := (diagramTwist (D := D) T.θ).surjective v
    change D.datum.toLinearMap (T.θ.weightEquiv (T.pull y)) _ = D.datum.toLinearMap (T.pull y) _
    rw [hpair, pull, weightPull_pair, weightPull_pair]
    exact congrArg (D'.datum.toLinearMap y) (pi_twist T.quotient v).symm
  · intro hx
    have hker : LinearMap.ker T.π.toIntLinearMap ≤ LinearMap.ker (D.datum.toLinearMap x) := by
      intro z hz
      obtain ⟨m, hm, v, hv⟩ := (T.quotient.kernel z).mp hz
      have he := hpair x v
      rw [hx] at he
      have h : m • D.datum.toLinearMap x z = 0 := by
        rw [← map_nsmul, hv, map_sub, he, sub_self]
      rw [nsmul_eq_mul, mul_eq_zero] at h
      exact h.resolve_left (Int.ofNat_ne_zero.mpr hm.ne')
    let L := T.π.toIntLinearMap.liftOfSurjective T.quotient.onto ⟨D.datum.toLinearMap x, hker⟩
    refine ⟨D'.datum.toPerfPair.symm L, D.datum.toPerfPair.injective ?_⟩
    apply LinearMap.ext
    intro z
    change D.datum.toLinearMap (T.pull _) z = D.datum.toLinearMap x z
    rw [pull, weightPull_pair]
    change D'.datum.toPerfPair (D'.datum.toPerfPair.symm L) _ = _
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.equivOfSurjective_apply (g := D.datum.toLinearMap x)
      T.quotient.onto hker (m := z)

variable {K : Type*} [Field K] {S U : CommGroupScheme (Spec (CommRingCat.of K))}
  {τ : S ≅ S} {f : characterLattice U →+ characterLattice S}
  (hf : InvariantLatticeMap τ f) (u : D.X ≃+ characterLattice S)
  (hu : ∀ x, τ.inv ≫ u x = u (T.θ.weightEquiv x))

include hf hu in
theorem exists_image_iff (x : D.X) : (∃ y, f y = u x) ↔ ∃ z, T.pull z = x := by
  rw [hf.2, T.exists_pull_iff, ← u.injective.eq_iff, ← hu]
  constructor
  · intro h
    exact (congrArg (fun z => τ.inv ≫ z) h.symm).trans (by simp)
  · intro h
    exact (congrArg (fun z => τ.hom ≫ z) h.symm).trans (by simp)

private def targetRange : D'.X →+ f.range :=
  (u.toAddMonoidHom.comp T.pull.toAddMonoidHom).codRestrict f.range fun x =>
    (T.exists_image_iff hf u hu (T.pull x)).mpr ⟨x, rfl⟩

/-- The coordinates on the quotient torus induced by source coordinates
intertwining the two twists. -/
def targetCoordinates : D'.X ≃+ characterLattice U :=
  (AddEquiv.ofBijective (T.targetRange hf u hu) (by
    constructor
    · intro x y h
      exact T.pull_injective (u.injective (congrArg Subtype.val h))
    · rintro ⟨χ, hχ⟩
      obtain ⟨x, rfl⟩ := u.surjective χ
      obtain ⟨y, rfl⟩ := (T.exists_image_iff hf u hu x).mp hχ
      exact ⟨y, rfl⟩)).trans (AddMonoidHom.ofInjective hf.1).symm

theorem targetCoordinates_pull (x : D'.X) :
    f (T.targetCoordinates hf u hu x) = u (T.pull x) := by
  exact AddMonoidHom.apply_ofInjective_symm hf.1 (T.targetRange hf u hu x)

theorem targetCoordinates_unique (v : D'.X ≃+ characterLattice U)
    (h : ∀ x, f (v x) = u (T.pull x)) : v = T.targetCoordinates hf u hu := by
  ext x
  exact hf.1 ((h x).trans (T.targetCoordinates_pull hf u hu x).symm)

end DiagramTorusMaps
namespace DiagramCoverTori
variable {F K : Type} [Field F] [Field K] [Algebra F K] {D : BasedDatum.{0,0,0}}
  {p a h b q r : DiagramPinned F K} (X : DiagramCoverTori D p a h b q r)
  (s : DiagramPinned F K) (e : RootPairing.Equiv s.datum.datum D.datum)
  (f : s.pin.torus ⟶ p.pin.torus)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- A ground-field torus map realizing the projection realizes the transpose
on characters in the same coordinates. -/
theorem pull_of_torus (hp : ∀ y, X.π y = e.coweightEquiv y ≫ (𝕋).map f) (x : p.datum.X) :
    X.maps.pull x = e.weightEquiv ((𝕋).map f ≫ x) := by
  apply D.datum.toPerfPair.injective
  apply LinearMap.ext
  intro y
  change D.datum.toLinearMap (X.maps.pull x) y = D.datum.toLinearMap (e.weightEquiv _) y
  rw [DiagramTorusMaps.pull, DiagramTorusMaps.weightPull_pair,
    RootPairing.Equiv.toLinearMap_weightEquiv]
  change p.pin.rootDatum.toLinearMap x (X.π y) = s.pin.rootDatum.toLinearMap _ _
  rw [hp, p.pin.isRootDatum.1, s.pin.isRootDatum.1]
  exact congrArg (gmEndEquiv K) (Category.assoc (e.coweightEquiv y) ((𝕋).map f) x)

end DiagramCoverTori
end Langlands.Endoscopy.Weighted
