import Langlands.Stabilization.Geometric.LocalAuxiliaryCharacter
import Langlands.Stabilization.Geometric.LocalSupplementaryHeight

/-! # Supplementary values on full-character stable geometric distributions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open Langlands.Global Endoscopy.Global AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open AuxiliaryHeight HarishChandraSchwartz TraceFormula.Ordinary

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {X M : SourceSpace k} {Y : StableSpace k}
  {B R : Type} [AddCommGroup B] [AddCommGroup R]
  {A : Type*} [AddCommGroup A] [Module ℂ A] {S : Submodule ℂ X.tests.Q}

namespace SupplementaryDatum.RealizesAt

variable [CharZero k] {F : Type} [Field F] [NumberField F] {G : Setting F}
  {d : G.Datum} {v : FinitePlace F} {e : LocalWeightedDatum M (WeilAt k)}
  {H : AuxiliaryHeight e.Y B} {T : Submodule ℂ H.orbital}
  {q : B → A →ₗ[ℂ] S} {U : stableGeom e.Y →ₗ[ℂ] Dist X.tests}
  {a : SupplementaryDatum d v e} {ε : A →ₗ[ℂ] T}
  [TotallyDisconnectedSpace (rationalPoints e.Y.J)]
  {D : HeightChart (rationalPoints e.Y.J) R} {Z : FullCentre e.Y} {h : H.HeightComparison D}

theorem ker_le (r : a.RealizesAt q U ε) (inc : T ≤ Z.orbital h) :
    LinearMap.ker (Z.projectCharacter h) ≤ LinearMap.ker (H.byStableHeight q U) := by
  intro δ hd
  apply LinearMap.ext
  intro f
  exact (r.1 f δ).symm.trans (Z.pairing_zero h hd (inc (ε f).property))

/-- Factor the supplementary functional on height slices through the full
character projection on the stable geometric arguments. -/
def descend (r : a.RealizesAt q U ε) (inc : T ≤ Z.orbital h) :
    Z.characterGeom h →ₗ[ℂ] Module.Dual ℂ A :=
  ((LinearMap.ker (Z.projectCharacter h)).liftQ (H.byStableHeight q U) (r.ker_le inc)).comp
    (Z.projectCharacter h).quotKerEquivRange.symm.toLinearMap

theorem descend_project (r : a.RealizesAt q U ε) (inc : T ≤ Z.orbital h) (δ : stableGeom e.Y) :
    r.descend inc ((Z.projectCharacter h).rangeRestrict δ) = H.byStableHeight q U δ := by
  let t := Z.projectCharacter h
  change (LinearMap.ker t).liftQ (H.byStableHeight q U) (r.ker_le inc)
    (t.quotKerEquivRange.symm ⟨t δ, _⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

omit [CharZero k] in
private theorem from_projection {Y' : StableSpace k} [TotallyDisconnectedSpace (rationalPoints Y'.J)]
    {H' : AuxiliaryHeight Y' B} {D' : HeightChart (rationalPoints Y'.J) R}
    {Z' : FullCentre Y'} {h' : H'.HeightComparison D'}
    (p : Z'.characterGeom h' → Prop)
    (hp : ∀ δ, p ((Z'.projectCharacter h').rangeRestrict δ)) (w : Z'.characterGeom h') : p w := by
  obtain ⟨δ, hw⟩ := LinearMap.range_eq_top.mp (Z'.projectCharacter h').range_rangeRestrict w
  exact hw ▸ hp δ

theorem character_value (r : a.RealizesAt q U ε) (inc : T ≤ Z.orbital h)
    (w : Z.characterGeom h) (f : A) :
    Z.extendCharacter h w (Submodule.inclusion inc (ε f)) = r.descend inc w f := by
  refine from_projection (fun t => Z.extendCharacter h t (Submodule.inclusion inc (ε f)) =
    r.descend inc t f) (fun δ => ?_) w
  exact (Z.extendCharacter_project h δ (Submodule.inclusion inc (ε f))).trans
    ((r.1 f δ).trans (LinearMap.congr_fun (r.descend_project inc δ) f).symm)

theorem character_lift (r : a.RealizesAt q U ε) (inc : T ≤ Z.orbital h)
    (w : Z.characterGeom h) (δ : stableGeom e.Y) (hw : (Z.projectCharacter h).rangeRestrict δ = w)
    (f : A) :
    Z.extendCharacter h w (Submodule.inclusion inc (ε f)) =
      ∑ᶠ b, U (H.stablePart b δ) (q b f).val := by
  subst w
  rw [r.character_value, r.descend_project, H.byStableHeight_apply]

theorem character_fibre (r : a.RealizesAt q U ε) (inc : T ≤ Z.orbital h)
    (w : Z.characterGeom h) (δ : stableGeom e.Y) (hw : (Z.projectCharacter h).rangeRestrict δ = w)
    {c : H.fibres.T} (hd : δ.val ∈ geometricAt e.Y.tests (classFilter H.parameter.index c))
    (f : A) :
    Z.extendCharacter h w (Submodule.inclusion inc (ε f)) = U δ (q (H.height c) f).val := by
  subst w
  rw [r.character_value, r.descend_project, H.byStableHeight_fibre q U δ hd]

theorem character_basis (r : a.RealizesAt q U ε) (inc : T ≤ Z.orbital h) {J : Type*}
    (b : Module.Basis J ℂ (Z.characterGeom h)) (f : A) (u : Z.orbital h) :
    u = Submodule.inclusion inc (ε f) ↔
      ∀ j, Z.extendCharacter h (b j) u = r.descend inc (b j) f := by
  refine ⟨fun hu j => hu.symm ▸ r.character_value inc (b j) f, fun hv => ?_⟩
  have he : (Z.extendCharacter h).flip u =
      (Z.extendCharacter h).flip (Submodule.inclusion inc (ε f)) :=
    b.ext fun i => (hv i).trans (r.character_value inc (b i) f).symm
  exact Z.character_ext h (LinearMap.congr_fun he)

theorem descend_zero (r : a.RealizesAt q U ε) (inc : T ≤ Z.orbital h)
    (hn : ¬ (d.localize (.inr v)).IsElliptic) : r.descend inc = 0 := by
  refine LinearMap.ext fun w => LinearMap.ext fun f => ?_
  refine (r.character_value inc w f).symm.trans ?_
  let l := (Z.extendCharacter h w).comp (Submodule.inclusion inc)
  exact (congrArg l (LinearMap.congr_fun (r.2 hn) f)).trans (map_zero l)

/-- The correction inherits the full character from the two classes
in its difference formula. -/
theorem correction_mem (inc : T ≤ Z.orbital h) (c : A →ₗ[ℂ] Z.compactOrbital h)
    (θ : A →ₗ[ℂ] H.orbital) (he : ∀ f, (c f).val = (ε f).val + θ f) (f : A) :
    θ f ∈ Z.orbital h := by
  rw [show θ f = (c f).val - (ε f).val by rw [he, add_sub_cancel_left]]
  exact (Z.orbital h).sub_mem (Z.compactOrbital_le h (c f).property) (inc (ε f).property)

theorem character_correction (r : a.RealizesAt q U ε) (inc : T ≤ Z.orbital h)
    (c : A →ₗ[ℂ] Z.compactOrbital h) (θ : A →ₗ[ℂ] H.orbital)
    (he : ∀ f, (c f).val = (ε f).val + θ f) (w : Z.characterGeom h) (f : A) :
    r.descend inc w f = w.val (c f) -
      Z.extendCharacter h w ⟨θ f, correction_mem inc c θ he f⟩ := by
  have hc : Submodule.inclusion (Z.compactOrbital_le h) (c f) =
      Submodule.inclusion inc (ε f) + ⟨θ f, correction_mem inc c θ he f⟩ :=
    Subtype.ext (he f)
  refine (r.character_value inc w f).symm.trans ?_
  exact eq_sub_iff_add_eq.mpr (((Z.extendCharacter h w).map_add _ _).symm.trans
    ((congrArg (Z.extendCharacter h w) hc.symm).trans (Z.extendCharacter_compact h w (c f))))

end SupplementaryDatum.RealizesAt
end Langlands.Stabilization.Geometric
