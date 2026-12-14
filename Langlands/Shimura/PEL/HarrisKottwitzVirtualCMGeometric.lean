import Langlands.AbelianVariety.FiniteField.FullDegreeFrobenius
import Langlands.AbelianScheme.CMFrobeniusTateRange
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMModel
import Langlands.Shimura.PEL.HarrisKottwitzVirtualDiagonalIsogeny

/-! # The geometric special fibre of a virtual CM model -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme
open Langlands.AbelianVariety Langlands.PrimeLocalIntegers

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualCMModel

open private Langlands.AbelianVariety.extendOrderHom from
  Langlands.AbelianVariety.FiniteField.FullDegreeFrobenius

variable {M : Type} [Field M] [NumberField M] [IsCMField M]
  {p : ℕ} [hp : Fact p.Prime] {θ : ℂ ≃+* PadicAlgCl p} {r : ℕ} {g : M}
  (T : VirtualCMModel θ r g)

/-- The factor of the virtual generator realized by the model. -/
def factor : CMFrobeniusPowerFactor p r g where
  s := T.s
  positive := T.positive
  π := T.π
  t := T.unit
  power := T.power
  weil := T.weil
  denominator := by
    obtain ⟨d, h, _, hi⟩ := T.denominator
    exact ⟨d, h, hi⟩

private theorem lift_exists : ∃ f : M →ₐ[ℚ] End0 T.trait.special,
    ∀ x : 𝓞 M, f x = endToEnd0 T.trait.special (T.trait.specialAction x) :=
  Langlands.AbelianVariety.extendOrderHom ((endToEnd0 T.trait.special).comp T.trait.specialAction)

variable (k : Type) [Field k] [Algebra (ResidueField T.trait.R) k]
local notation "bmap" => Spec.map (CommRingCat.ofHom (algebraMap (ResidueField T.trait.R) k))

/-- The special fibre with residue field extended to the comparison field. -/
abbrev geometric := (baseChange (bmap)).obj T.trait.special

/-- The rational field action extending the integral CM action. -/
def geometricAction : M →+* End0 (T.geometric k) :=
  ((rationalBaseChangeEnd (bmap) T.trait.special).comp T.lift_exists.choose).toRingHom

theorem geometricAction_integral (x : 𝓞 M) :
    T.geometricAction k (x : M) = endToEnd0 (T.geometric k)
      (CategoryTheory.End.of ((baseChange (bmap)).map (T.trait.specialAction x).asHom)) := by
  change rationalBaseChangeEnd (bmap) T.trait.special (T.lift_exists.choose x) = _
  rw [T.lift_exists.choose_spec x]
  exact rationalBaseChangeEnd_ofEnd _ _ _

theorem geometric_dimension : (T.geometric k).HasRelativeDimension (CM.degree T.Φ) :=
  T.trait.special.hasRelativeDimension_baseChange _ T.trait.special_dimension _

/-- The integral power identity gives the same exponent on the geometric fibre. -/
def witness : FrobeniusPowerWitness p (r * T.s) T.trait.special (k := k)
    (T.geometricAction k (T.π : M)) where
  b := T.b
  d := T.d
  d_pos := T.d_pos
  card := T.card.symm
  power := by
    let f := rationalBaseChangeEnd (bmap) T.trait.special
    have he : T.geometricAction k (T.π : M) =
        f (endToEnd0 _ (T.trait.specialAction T.π)) := by
      exact congrArg f (T.lift_exists.choose_spec T.π)
    have hf : f (endToEnd0 _ (fieldFrobenius T.trait.special)) =
        endToEnd0 (T.geometric k) (baseChangedFieldFrobenius (L := k) T.trait.special) :=
      rationalBaseChangeEnd_ofEnd _ _ _
    rw [he, ← map_pow, ← map_pow, ← map_pow, T.frobenius, map_pow, map_pow, hf]

local notation "loc" => CoefficientExtension.of (R := PrimeLocalIntegers p)

variable [IsAlgClosure (ResidueField T.trait.R) k] [CharP k p]

theorem tateRange (φ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k))
    (hS : (p : Γ(Spec (CommRingCat.of k), ⊤)) = 0)
    (hφ : φ = Scheme.iterateFrobenius (Spec (CommRingCat.of k)) hp.out hS r)
    {Y : AbelianScheme (Spec (.of k))} (v : loc ((baseChange φ).obj Y) ≅ loc Y)
    (ρ : M →+* End0 Y) (hρ : Function.Injective ρ)
    (hcen : ∀ x : End0 Y, x ∈ Subalgebra.center ℚ (End0 Y) → x ∈ ρ.range)
    (hg : ρ g = endPToEnd0 p Y (virtualFrobeniusP φ hS r hφ v))
    (hr : 0 < r) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    VirtualReference.TateRange ℓ (T.geometricAction k (T.π : M)) (ρ (T.π : M)) :=
  T.factor.intertwiners_le_range φ hS hφ v ρ hρ hcen hg hr T.trait.special _
    (T.witness k) ℓ hℓ

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualCMModel
