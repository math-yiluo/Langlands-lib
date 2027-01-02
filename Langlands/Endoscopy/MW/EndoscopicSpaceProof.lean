import Langlands.Endoscopy.MW.EndoscopicSpace
import Langlands.Endoscopy.MW.CentralProductProof
import Langlands.Endoscopy.MW.CentreGaloisProof
import Langlands.GroupScheme.IntegralModel.UnramifiedBuildingSemilinearAction

/-! # Extension along the central restriction of the torus map -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison CentralFibre
universe u

attribute [local instance] SplitPinning.towerAffine SplitPinning.towerFiniteType

namespace EndoscopicSpace

theorem factor {X Y : Type u} [Group X] [Group Y] (θ : MulAut X)
    (ξ : Subgroup.center X →* Subgroup.center Y)
    (h : ∀ z, ξ (Subgroup.centerCongr θ z) = ξ z) :
    ∃ f : Coinvariants θ →* Subgroup.center Y, ∀ z : Subgroup.center X, f z = ξ z := by
  have hk : (difference θ).range ≤ ξ.ker := by
    rintro _ ⟨z, rfl⟩
    change ξ (z / Subgroup.centerCongr θ z) = 1
    rw [map_div, h, div_eq_mul_inv, mul_inv_cancel]
  exact ⟨QuotientGroup.lift _ ξ hk, fun _ => rfl⟩

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {p : SplitPinning (baseChanged F k G)} {α : G ≅ G}
  {H : GroupScheme (Spec (CommRingCat.of F))}

local notation "β" => CategoryTheory.Functor.mapIso (baseChange (baseMap F k)) α
local notation "ρ" => rationalConjugate F k G

/-- Inner pinning corrections leave the translated central factor unchanged. -/
theorem translate_galois {A : (k ≃ₐ[F] k) →* Equiv.Perm (GeometricCentre p α)}
    (hA : ActsOnCentre p α A) (σ : k ≃ₐ[F] k) {v : SpaceGroup k G} (hv : IsCorrection p σ v)
    (e x : Origins p β) (z : Subgroup.center (SpaceGroup k G)) :
    A σ ((classSpace e).left z (classOf x)) =
      (classSpace e).left (Subgroup.centerCongr (ρ σ) z) (A σ (classOf x)) := by
  obtain ⟨y, hy, hy'⟩ := hA σ v hv x
  obtain ⟨w, hw, hw'⟩ := hA σ v hv (translate z x)
  rw [class_left, hw', hy', class_left]
  apply congrArg classOf
  apply Subtype.ext
  let t := Subgroup.centerCongr (ρ σ) z
  change w.val = t.val * y.val
  rw [hw, hy]
  change v * ρ σ (z.val * x.val) * (spaceTwist k α v)⁻¹ =
    t.val * (v * ρ σ x.val * (spaceTwist k α v)⁻¹)
  have ht : v * ρ σ z.val = t.val * v := Subgroup.mem_center_iff.mp t.property v
  rw [map_mul, ← mul_assoc v, ht, mul_assoc t.val, mul_assoc t.val]

variable [IsAlgClosed k] [LocallyOfFiniteType G.X.hom]

theorem compatible {A : (k ≃ₐ[F] k) →* Equiv.Perm (GeometricCentre p α)}
    (hA : ActsOnCentre p α A) (e : Origins p β)
    {ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H)}
    (hξ : ∀ σ z, rationalConjugate F k H σ (ξ z).val = (ξ (Subgroup.centerCongr (ρ σ) z)).val)
    {f : Coinvariants (spaceTwist k α) →* Subgroup.center (SpaceGroup k H)}
    (hf : ∀ z : Subgroup.center (SpaceGroup k G), f z = ξ z) :
    CentralProduct.Compatible (classSpace e) f (rationalConjugateAction F k H) A := by
  intro σ a
  obtain ⟨v, hv⟩ := (centreGalois p α).1 σ
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (difference (spaceTwist k α)).range a
  refine ⟨Subgroup.centerCongr (ρ σ) z, ?_, ?_⟩
  · change rationalConjugate F k H σ (f z).val = (f (Subgroup.centerCongr (ρ σ) z)).val
    rw [hf, hf, hξ]
  · refine Quot.ind ?_
    intro x
    exact translate_galois hA σ hv e x z

omit [IsAlgClosed k] [LocallyOfFiniteType G.X.hom] in
private theorem assemble
    (B : TwistedSpace (Coinvariants (spaceTwist k α)) (GeometricCentre p α))
    (hB : ∀ (z : Subgroup.center (SpaceGroup k G)) (x : Origins p β),
      ∃ y : Origins p β, y.val = z.val * x.val ∧ B.left z (classOf x) = classOf y)
    {A : (k ≃ₐ[F] k) →* Equiv.Perm (GeometricCentre p α)} (hA : ActsOnCentre p α A)
    {ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H)}
    {f : Coinvariants (spaceTwist k α) →* Subgroup.center (SpaceGroup k H)}
    (hf : ∀ z : Subgroup.center (SpaceGroup k G), f z = ξ z)
    (hc : CentralProduct.Compatible B f (rationalConjugateAction F k H) A) :
    ∃ S : EndoscopicSpace p α H, S.IsInduced ξ := by
  obtain ⟨e⟩ := B.nonempty
  let T := CentralProduct.spaceAt B f e
  let D := CentralProduct.action hc
  let S : EndoscopicSpace p α H := ⟨f, B, A, T, D⟩
  have hT : CentralProduct.Multiplies B f T :=
    CentralProduct.multiplies B f e
  have hD : CentralProduct.Acts B f (rationalConjugateAction F k H) A D := fun _ _ _ => rfl
  refine ⟨S, hf, hB, hA, hT, CentralProduct.inner hT, ?_, ?_, ?_⟩
  · intro σ g x
    exact hD σ g x
  · intro σ g x
    exact CentralProduct.respects hT hD σ g x
  · intro g x
    exact CentralProduct.fixed hD g x

end EndoscopicSpace
open EndoscopicSpace

theorem endoscopicSpace : EndoscopicSpaceStatement.{u} := by
  intro F k _ _ _ _ G _ _ p α H ξ hθ hξ
  obtain ⟨f, hf⟩ := factor (spaceTwist k α) ξ hθ
  obtain ⟨A, hA, _⟩ := (centreGalois p α).2.2
  obtain ⟨e⟩ := exists_fibre p ((baseChange (baseMap F k)).mapIso α)
  refine EndoscopicSpace.assemble (classSpace e) ?_ hA hf (compatible hA e hξ hf)
  intro z x
  exact ⟨translate z x, rfl, class_left e x z⟩

end Langlands.Endoscopy.MW
