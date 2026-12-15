import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMGeometric
import Langlands.Shimura.PEL.HarrisTaylorCMPeriodTransport

/-! # The rational period form on the geometric CM fibre -/


noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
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

open Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Global HarrisTaylorCMWeilLevel
set_option synthInstance.maxHeartbeats 200000
set_option backward.defeqAttrib.useBackward true

local notation "s" => Spec.map (CommRingCat.ofHom (residue T.trait.R))

private theorem model_lift : ∃ f : M →ₐ[ℚ] End0 T.trait.model,
    ∀ x : 𝓞 M, f x = endToEnd0 T.trait.model (T.trait.action x) :=
  Langlands.AbelianVariety.extendOrderHom ((endToEnd0 T.trait.model).comp T.trait.action)

/-- Extend the order action over the trait to rational endomorphisms. -/
def modelAction : M →ₐ[ℚ] End0 T.trait.model := T.model_lift.choose

/-- The complex point determined by the specified comparison of fields. -/
def complexPoint : ComplexBase ⟶ Spec (.of T.trait.R) :=
  Spec.map (CommRingCat.ofHom (θ.symm.toRingHom.comp T.trait.embedding))

abbrev complexFibre := (baseChange T.complexPoint).obj T.trait.model

/-- The induced action on the complex fibre. -/
def complexAction : M →ₐ[ℚ] End0 T.complexFibre :=
  (rationalBaseChangeEnd T.complexPoint T.trait.model).comp T.modelAction

theorem complexAction_integral (x : 𝓞 M) :
    T.complexAction x = endToEnd0 T.complexFibre
      (baseChangeOrderAction T.complexPoint T.trait.model T.trait.action x) := by
  change rationalBaseChangeEnd T.complexPoint T.trait.model (T.model_lift.choose x) = _
  rw [T.model_lift.choose_spec x]
  exact rationalBaseChangeEnd_ofEnd _ _ _

omit [IsCMField M] in
private theorem order_ext {D : Type} [Ring D] [Algebra ℚ D] (u v : M →ₐ[ℚ] D)
    (h : ∀ x : 𝓞 M, u x = v x) : u = v := by
  ext z
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 M) z
  have hy' : algebraMap (𝓞 M) M y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  apply (hy'.isUnit.map u).mul_right_cancel
  rw [← map_mul, div_mul_cancel₀ _ hy', show u (algebraMap (𝓞 M) M y) = v _ from h y,
    ← map_mul, div_mul_cancel₀ _ hy']
  exact h x

variable (k : Type) [Field k] [Algebra (ResidueField T.trait.R) k]
local notation "bmap" => Spec.map (CommRingCat.ofHom (algebraMap (ResidueField T.trait.R) k))

theorem modelAction_geometric :
    (rationalBaseChangeEnd (bmap) T.trait.special).comp
      ((rationalBaseChangeEnd (s) T.trait.model).comp T.modelAction) =
      (T.geometricAction k).toRatAlgHom := by
  apply order_ext
  intro x
  change rationalBaseChangeEnd (bmap) T.trait.special
    (rationalBaseChangeEnd (s) T.trait.model (T.model_lift.choose x)) = T.geometricAction k x
  have he : rationalBaseChangeEnd (s) T.trait.model (endToEnd0 T.trait.model (T.trait.action x)) =
      endToEnd0 T.trait.special (T.trait.specialAction x) := rationalBaseChangeEnd_ofEnd _ _ _
  rw [T.model_lift.choose_spec x, he, T.geometricAction_integral]
  exact rationalBaseChangeEnd_ofEnd _ _ _

private theorem away_unit (n : Langlands.GroupScheme.Tate.Index (fun m => m.Coprime p)) :
    IsUnit (n.val : Γ(Spec (.of T.trait.R), ⊤)) := by
  have h : IsUnit (n.val : T.trait.R) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff _ p]
    exact hp.out.coprime_iff_not_dvd.mp n.property.2.symm
  simpa only [map_natCast] using h.map (Scheme.ΓSpecIso (.of T.trait.R)).commRingCatIsoToRingEquiv.symm

variable (P : Prerequisites.{0})

/-- The generic polarization specialized twice to the chosen geometric fibre. -/
def geometricPolarization : InitialPolarization P (T.geometric k) :=
  (((InitialPolarization.ofDvr P T.trait.model).pull (s)).pull (bmap))

variable [IsAlgClosed k] (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

local notation "pt" => Over.mk (𝟙 (Spec (.of k)))

/-- Transport the normalized rational period form, keeping its complex presentation. -/
theorem exists_geometricPeriod (u : ComplexExponentialSystem) :
    ∃ (f : u.RegularPeriodFrame T.complexAction)
      (Ω : ComplexRiemannForm (u.obj T.complexFibre).periodLattice),
      Nonempty ((T.geometricPolarization k P).RegularAway (T.geometricAction k).toRatAlgHom
        (u.normalizedRegularForm T.complexAction f Ω) compatibility hAway (pt)) := by
  let J := InitialPolarization.ofDvr P T.trait.model
  let f := regularCMFrame T.complexAction
    (T.trait.model.hasRelativeDimension_baseChange _ T.trait.dimension T.complexPoint)
    T.Φ.two_mul_card.symm u
  obtain ⟨Ω, ⟨F⟩⟩ := exists_periodForm T.complexAction (J.pull T.complexPoint)
    compatibility hAway u f
  refine ⟨f, Ω, ?_⟩
  rw [← T.modelAction_geometric k]
  let ψ := u.normalizedRegularForm T.complexAction f Ω
  let t := Over.mk (𝟙 ComplexBase)
  let a : HarrisGeometricPoint (Spec (.of T.trait.R)) :=
    { Ω := ℂ, hom := ((Over.map T.complexPoint).obj t).hom }
  let b : HarrisGeometricPoint (Spec (.of T.trait.R)) :=
    { Ω := k, hom := ((Over.map (s)).obj ((Over.map (bmap)).obj (pt))).hom }
  let G := J.regularAwayPull T.modelAction ψ compatibility hAway T.complexPoint t F
  let H := J.regularAwaySpecialize T.modelAction ψ compatibility hAway T.away_unit
    ((Over.map T.complexPoint).obj t) ((Over.map (s)).obj ((Over.map (bmap)).obj (pt)))
    a b rfl rfl G
  let I := (J.regularAwayPull T.modelAction ψ compatibility hAway (s)
    ((Over.map (bmap)).obj (pt))).symm H
  exact ⟨((J.pull (s)).regularAwayPull ((rationalBaseChangeEnd (s) T.trait.model).comp
    T.modelAction) ψ compatibility hAway (bmap) (pt)).symm I⟩

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualCMModel
