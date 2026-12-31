import Langlands.Endoscopy.Classification.ProperInducingBlocks
import Langlands.Endoscopy.Classification.ProperLineQuotient
import Langlands.Endoscopy.Classification.ProperWeilTopology

/-! # When a specified Weil pullback gives inducing coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind CoTempered Langlands.Weil.Local Langlands.Correspondence
open Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v w i r o
variable {p : ℕ} [Fact p.Prime] {F E : PadicField.{u} p}
    {K : Option (Quadratic (localWeilGroup F))}

theorem UnitChart.Realizes.unique {D : ECR.Catalog.{u,v,w}} {U : UnitChart E D}
    {e : ReciprocityCandidate E} {q : localWeilGroup E →* D.U} (h : U.Realizes e q) :
    ∃! A : UnitChart E D, A.Realizes e q := by
  refine ⟨U,h,?_⟩
  rintro ⟨a,ha⟩ h'
  obtain ⟨b,hb⟩ := U
  have he : a = b := by
    apply MulEquiv.ext
    intro x
    obtain ⟨z,rfl⟩ := reciprocityHom_surjective E e x
    exact (h' z).trans (h z).symm
  subst a
  rfl

namespace PacketTable

theorem LineDeterminants.unique {B : PacketTable.{u,v,w,i,u,max u r,o} K}
    {ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) (B.C.dim b)}
    {a b : localWeilGroup E →* B.C.U} (ha : B.LineDeterminants ρ a) (hb : B.LineDeterminants ρ b)
    (hn : B.lineKernel = ⊥) : a = b := by
  apply MonoidHom.ext
  intro z
  apply div_eq_one.mp
  apply lineKernel_eq_bot.mp hn
  intro c h
  rw [map_div,ha c h,hb c h,div_eq_one.mpr rfl]

namespace TwistCoordinates

/-- Prescribe the pullback of units as well as the tensor catalogue. -/
def Along {B : PacketTable.{u,v,w,i,u,max u r,o} K}
    {ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) (B.C.dim b)}
    (M : B.TensorCatalog ρ) (e : ReciprocityCandidate E) (q : localWeilGroup E →* B.C.U) : Prop :=
  ∃ H : TwistCoordinates (F := F) (E := E) M e, H.chart.Realizes e q

section Ordinary
variable {B : PacketTable.{u,v,w,i,u,max u r,o} (W := localWeilGroup F) none}
    {ρ : ∀ b, ARep nonarchimedean (localWeilGroup F) (B.C.dim b)}
    (R : B.OrdinaryCatalog) (M : B.TensorCatalog ρ) (e : ReciprocityCandidate F)
    (hp : ∀ x, B.Presents x) (hρ : ∀ b, aClassOf (ρ b) = aClassOf (R.rep b))
    (hd : B.LineDeterminants R.rep R.toUnits)
include hp hρ hd

/-- The unit map occurring in `OrdinaryDeterminants` is forced by its values on lines. -/
theorem ordinary_iff : Along (F := F) (E := F) M e R.toUnits ↔
    Nonempty (PacketCoordinates B) ∧ (∀ G h, Continuous (M.weil G h).symm) ∧
    B.OrdinaryDeterminants ∧ B.lineKernel = ⊥ := by
  have hunit := hd.existsUnique_iff (R.boundedLines M hp) e (ContinuousMulEquiv.refl _) R.continuous
  constructor
  · rintro ⟨H,hu⟩
    exact ⟨⟨H.packet⟩,H.continuous,H.determinants,(hunit.mp hu.unique).2⟩
  rintro ⟨⟨A⟩,hc,d,hn⟩
  obtain ⟨_,a,ha,h⟩ := R.ordinary_iff.mp d
  have he := h.lines.unique hd hn
  obtain ⟨U,hU,_⟩ := hunit.mpr ⟨he ▸ ha,hn⟩
  exact ⟨⟨A,d,hc,U,(R.twists_of_units e hU).congr hρ⟩,hU⟩

theorem ordinary_singletons_iff : Along (F := F) (E := F) M e R.toUnits ↔
    Nonempty (PacketCoordinates B) ∧ (∀ G h, Continuous (M.weil G h).symm) ∧
    (∀ L J, B.C.det (L + J) = B.C.det L * B.C.det J) ∧ Function.Surjective R.toUnits ∧
    B.WeilDeterminants R.rep R.toUnits ∧ B.lineKernel = ⊥ := by
  rw [ordinary_iff R M e hp hρ hd]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨d,hn⟩
    obtain ⟨mul,a,ha,h⟩ := R.ordinary_iff.mp d
    have he := h.lines.unique hd hn
    subst a
    exact ⟨mul,ha,h,hn⟩
  rintro ⟨mul,hs,h,hn⟩
  exact ⟨R.ordinary_of_singletons mul hs h,hn⟩

end Ordinary
section Quadratic
variable {D : Quadratic (localWeilGroup F)}
    {B : PacketTable.{u,v,w,i,u,max u r,o} (some D)}
    {J : Extension F} {s : QuadraticWeilLift F J}
    {ρ : ∀ b, ARep nonarchimedean (weilSubgroup F J) (B.C.dim b)}
    (R : ECR.WeilCatalog B.C s) (M : B.TensorCatalog ρ) (e : ReciprocityFamily F)
local notation "EP" => J.asPadicField (p := p)
local notation "j" => standaloneWeilEquiv F J
local notation "eP" => intermediateReciprocityCandidate F e J

/-- In the quadratic case it suffices to compare determinants of size one.
No normalization of reciprocity is needed for the existence criterion. -/
theorem quadratic_iff (hp : ∀ x, B.Presents x) (hρ : ∀ b, aClassOf (ρ b) = R.realize b)
    (hd : B.LineDeterminants ρ R.pull.toUnits) :
    Along (F := F) (E := EP) (M.rebase j) eP (UnitChart.standalone R.pull) ↔
      Nonempty (PacketCoordinates B) ∧ (∀ G h, Continuous (M.weil G h).symm) ∧
      Function.Surjective R.pull.toUnits ∧ B.lineKernel = ⊥ := by
  have test (hc : ∀ G h, Continuous (M.weil G h).symm) :=
    hd.existsUnique_iff (M.lines_of_inverse j (hc _ _) hp) eP j R.pull.continuous
  constructor
  · rintro ⟨H,hu⟩
    have hc (G) (h) : Continuous (M.weil G h).symm := by
      have h' : Continuous fun z => (M.weil G h).symm ((j) ((j).symm z)) :=
        (H.continuous G h).comp (j).symm.continuous
      simpa only [(j).apply_symm_apply] using h'
    exact ⟨⟨H.packet⟩,hc,(test hc).mp hu.unique⟩
  rintro ⟨⟨A⟩,hc,hs,hn⟩
  obtain ⟨U,hu,_⟩ := (test hc).mpr ⟨hs,hn⟩
  exact ⟨⟨A,(by intro h; cases h),fun G h => (hc G h).comp (j).continuous,
    U,quadratic_twists R e hu hρ⟩,hu⟩

/-- For normalized reciprocity every realizing chart has the prescribed field action. -/
theorem quadratic_action (he : NormalizedReciprocity F e) {U : UnitChart EP B.C}
    (hu : U.Realizes eP (UnitChart.standalone R.pull)) : IsGeometricReciprocity EP eP ∧
      ∀ x, U.units (Units.map s.fieldAction.toMonoidHom x) = B.C.conjugate (U.units x) := by
  refine ⟨intermediateGeometricProof p F e he J,?_⟩
  let := (fieldData F J).topology
  have h (z) : U.units (reciprocityUnits F e J z) = R.pull.toUnits z := by
    obtain ⟨w,rfl⟩ := (j).surjective z
    exact hu w
  intro x
  obtain ⟨z,rfl⟩ := reciprocityUnits_surjective F e J x
  rw [← s.reciprocity_action e he,h,h,R.pull.action]

end Quadratic
end TwistCoordinates
end PacketTable
end Langlands.Endoscopy.Classification
