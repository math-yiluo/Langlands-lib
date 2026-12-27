import Langlands.Endoscopy.Weighted.PinningCoverExtension

/-! # Restricting a Lie splitting with a change of conjugator -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.LieSplitting
open Principal StableOrbit Langlands.GroupTheory
set_option maxHeartbeats 900000

variable {Γ S X A S₀ X₀ : Type*} [Group Γ] [TopologicalSpace Γ]
  [Group S] [MulDistribMulAction Γ S] [MulAction Γ X] [MulAction S X] [SMulDistribClass Γ S X]
  {x : MulAction.fixedPoints Γ X} [CommGroup A] [MulDistribMulAction Γ A]
  [Group S₀] [MulDistribMulAction Γ S₀] [MulAction Γ X₀] [MulAction S₀ X₀]
  [SMulDistribClass Γ S₀ X₀] {x₀ : MulAction.fixedPoints Γ X₀} {p : LieSplitting S x A}

/-- The smaller group has the induced stabilizer. Only the conjugator
modulo the stabilizer and the two pinned products need lift. -/
structure Restriction (p : LieSplitting S x A) (S₀ : Type*) [Group S₀]
    [MulDistribMulAction Γ S₀] [MulAction S₀ X₀] [SMulDistribClass Γ S₀ X₀]
    (x₀ : MulAction.fixedPoints Γ X₀) where
  ι : S₀ →* S
  inj : Function.Injective ι
  equiv : ∀ σ : Γ, ∀ a, ι (σ • a) = σ • ι a
  stab : ∀ a, a ∈ isotropy S₀ x₀ ↔ ι a ∈ isotropy S x
  u : isotropy S x
  g : S₀
  pin : ι g = p.g * u.val
  r : Γ → S₀
  n : Γ → S₀
  coroot : ∀ σ, ι (r σ) = (p.r σ).val
  word : ∀ σ, ι (n σ) = u.val⁻¹ * p.n σ * u.val

namespace Restriction
variable (D : Restriction p S₀ x₀)

def stabilizer : isotropy S₀ x₀ →* isotropy S x :=
  (D.ι.comp (isotropy S₀ x₀).subtype).codRestrict _ (fun a => (D.stab _).mp a.property)

include p in
theorem comm (a b : isotropy S x) : a.val * b.val = b.val * a.val :=
  congrArg Subtype.val (p.e.injective (by rw [map_mul,map_mul,mul_comm] : p.e (a*b) = p.e (b*a)))

/-- Stabilizer coordinates for the smaller splitting, with commutativity
inherited via the inclusion into the larger stabilizer. -/
def Coordinates (_ : Restriction p S₀ x₀) := ↥(isotropy S₀ x₀)

instance coordinatesGroup : CommGroup D.Coordinates :=
  { (inferInstance : Group (isotropy S₀ x₀)) with
    mul_comm := fun a b => Subtype.ext (D.inj (by
      change D.ι ((a : isotropy S₀ x₀).val * (b : isotropy S₀ x₀).val) =
        D.ι ((b : isotropy S₀ x₀).val * (a : isotropy S₀ x₀).val)
      rw [map_mul,map_mul]
      exact comm (p := p) (D.stabilizer a) (D.stabilizer b))) }

instance coordinatesAction : MulDistribMulAction Γ D.Coordinates :=
  inferInstanceAs (MulDistribMulAction Γ (isotropy S₀ x₀))

def root (σ : Γ) : isotropy S₀ x₀ :=
  ⟨D.r σ,(D.stab _).mpr (by rw [D.coroot]; exact (p.r σ).property)⟩

theorem product (σ : Γ) : D.ι (D.r σ * D.n σ) =
    D.u.val⁻¹ * ((p.r σ).val * p.n σ) * D.u.val := by
  rw [map_mul,D.coroot,D.word,← mul_assoc,← mul_assoc,
    ← Subgroup.coe_inv,comm (p := p) (p.r σ) D.u⁻¹]
  simp only [Subgroup.coe_inv,mul_assoc]

theorem cocycle (σ : Γ) : D.ι (D.r σ * D.n σ * (D.g⁻¹ * σ • D.g)) =
    D.u.val⁻¹ * (p.raw σ).val * σ • D.u.val := by
  rw [map_mul,D.product,map_mul,map_inv,D.equiv,D.pin,smul_mul',mul_inv_rev]
  change _ = D.u.val⁻¹ * ((p.r σ).val * p.n σ * (p.g⁻¹ * σ • p.g)) * σ • D.u.val
  group

/-- Injectivity reflects the splitting identity, local constancy and the
stabilizer condition. The new raw cocycle is conjugated by the offset. -/
def splitting : LieSplitting S₀ x₀ D.Coordinates where
  h g := IsLocallyConstant.desc _ D.ι (by
    simpa only [Function.comp_def,D.equiv] using p.h (D.ι g)) D.inj
  e := MulEquiv.refl _
  he _ _ := rfl
  g := D.g
  r := D.root
  n := D.n
  lc := by
    change IsLocallyConstant (fun σ => D.r σ * D.n σ)
    apply IsLocallyConstant.desc _ D.ι _ D.inj
    simpa only [Function.comp_def,D.product] using
      p.lc.comp (fun z => D.u.val⁻¹ * z * D.u.val)
  splitting σ τ := by
    apply D.inj
    change D.ι (D.r (σ * τ) * D.n (σ * τ)) =
      D.ι (D.r σ * D.n σ * (D.g⁻¹ * σ • D.g) * σ • (D.r τ * D.n τ) * (D.g⁻¹ * σ • D.g)⁻¹)
    rw [D.product,map_mul,map_mul,D.cocycle,D.equiv,D.product,map_inv,map_mul,map_inv,
      D.equiv,D.pin,smul_mul',p.splitting]
    simp only [raw,smul_mul',smul_inv',mul_inv_rev]
    group
  mem σ := (D.stab _).mpr (by
    change D.ι (D.r σ * D.n σ * (D.g⁻¹ * σ • D.g)) ∈ _
    rw [D.cocycle]
    exact (D.u⁻¹ * p.raw σ * σ • D.u).property)

theorem raw_image (σ : Γ) : D.stabilizer (D.splitting.raw σ) = D.u⁻¹ * p.raw σ * σ • D.u :=
  Subtype.ext (D.cocycle σ)

end Restriction
end Langlands.Endoscopy.Weighted.LieSplitting
