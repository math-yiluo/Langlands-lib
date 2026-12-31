import Langlands.Endoscopy.SimultaneousTransfer.CycleLabels
import Langlands.Endoscopy.LocalDuality.ComponentsProof

/-! The `AtCycle` condition in `RowAt.ProjectsTo` includes row diagrams for a geometric datum with
`TransferFactor.Toral.IsTorusCorrespondence`. This hypothesis enters the component criteria
through the cycle label. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.RegularModel
open Langlands.GroupScheme AlgebraicFundamentalGroup LocalDuality Weighted
open private LocalDuality.restriction_eval from Langlands.Endoscopy.LocalDuality.TorusRestrictionProof

universe u v
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

private theorem factor_character {A : Type u} {B : Type v} [CommGroup A] [CommGroup B]
    [Finite B] (f : A →* B) (χ : A →* ℂˣ) (hk : f.ker ≤ χ.ker) :
    ∃ ψ : B →* ℂˣ, ∀ x, ψ (f x) = χ x := by
  have : NeZero (Monoid.exponent B) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let e := QuotientGroup.quotientKerEquivRange f
  let g := QuotientGroup.lift f.ker χ hk
  obtain ⟨ψ, hψ⟩ := MonoidHom.domRestrict_surjective ℂ f.range (g.comp e.symm.toMonoidHom)
  refine ⟨ψ, fun x => ?_⟩
  have h := DFunLike.congr_fun hψ (e (QuotientGroup.mk x))
  change ψ (f x) = g (e.symm (e (QuotientGroup.mk x))) at h
  rw [e.symm_apply_apply] at h
  exact h

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G} (m : RegularModel α p)
  (hG : IsConnectedReductive G) (hT : IsTorus m.Z)

local notation "K" => AlgebraicClosure F
local notation "σG" => fundamentalGroupGalois F G (AlgebraicClosure F) hG
local notation "ρ" => torusAction F (AlgebraicClosure F) m.full
local notation "S" => m.classSubgroup hG (throughTorus_of_torus m hT)
local notation "H" => TorusH1 F (AlgebraicClosure F) m.full

private abbrev torusClassesIso := (torusDuality F K m.full hT).1.2.2.1.exists.choose
private abbrev torusCharacterIso := (torusDuality F K m.full hT).1.2.2.2.exists.choose
local notation "dT" => torusClassesIso m hT
local notation "eT" => torusCharacterIso m hT

private def obstruction : H →* ReductiveClasses F K G hG :=
  (reductiveClassesMap F K hT.isConnectedReductive_of_fieldSplitting hG m.i).comp
    ((torusToReductive F K m.full hT).comp (dT).toMonoidHom)

private theorem mem_iff (x : H) : x ∈ S ↔ m.obstruction hG hT x = 1 := by
  have hf (y : H) : HasReductiveInvariant F K G hG (schemeH1Map F K m.i y)
      (m.obstruction hG hT y) := by
    have ht := (reductiveInvariant_holds F K).2 m.full hT (dT)
      (torusDuality F K m.full hT).1.2.2.1.exists.choose_spec y
    exact ((reductiveInvariant_holds F K).1 m.Z hT.isConnectedReductive_of_fieldSplitting).2.2
      G hG m.i y _ ht
  have h1 := hf 1
  rw [map_one] at h1
  have hn : (schemeH1Map F K m.i (1 : H)).val = TwistedConjugacy.neutral _ _ :=
    congrArg (Quotient.mk _) (Subtype.ext (funext fun _ =>
      map_one (affinePointsTarget m.Z m.i (CommAlgCat.of F K))))
  obtain ⟨uniq, sep, _⟩ := (reductiveInvariant_holds F K).1 G hG
  rw [mem_classSubgroup]
  constructor
  · intro hx
    have he : schemeH1Map F K m.i x = schemeH1Map F K m.i (1 : H) :=
      Subtype.ext (hx.trans hn.symm)
    exact (uniq _).unique (hf x) (he.symm ▸ h1)
  · intro hx
    have h := hf x
    rw [hx] at h
    exact (congrArg Subtype.val (sep _ _ _ h h1)).trans hn

/-- Image of the fixed dual centre in the component group of the fixed dual torus. -/
def centralImage : Subgroup (LocalDuality.Components ρ) :=
  ((component ρ).comp (fixedCentreRestriction F K m.full hT G hG m.i)).range

/-- Local duality restricted to the subgroup of rational classes. -/
def componentCharacter : LocalDuality.Components ρ →* (↥(S) →* ℂˣ) :=
  (MonoidHom.domRestrictHom (S) ℂˣ).comp (eT).toMonoidHom

private theorem pairing_centre (z : fixedDual σG) (x : H) :
    (eT) (component ρ (fixedCentreRestriction F K m.full hT G hG m.i z)) x =
    torsionRestriction σG z (m.obstruction hG hT x) := by
  have he := (torusDuality F K m.full hT).1.2.2.2.exists.choose_spec
  have hd := (torusDuality F K m.full hT).1.2.2.1.exists.choose_spec
  exact (he _ x _).mpr ((hd _ x _).mp
    (LocalDuality.restriction_eval F K m.full hT G hG m.i z ((dT) x)))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem centre_surjective : Finite (ReductiveClasses F K G hG) ∧
    Function.Surjective (torsionRestriction σG) := by
  have : Module.Finite ℤ (fundamentalGroup F G K hG) := by
    let a := chosenChoice F G hG
    have hs := isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus a.isMaximal.1
    have : Module.Finite ℤ (a.lattice K) := hs.finite_cocharacterLattice
    exact Module.Finite.of_surjective (a.projection K) (a.corootImage K).mkQ_surjective
  have := (componentDuality σG).1
  exact ⟨inferInstance, torsionRestriction_surjective σG⟩

theorem componentCharacter_ker : (m.componentCharacter hG hT).ker = m.centralImage hG hT := by
  ext c
  constructor
  · intro hc
    have hk : (m.obstruction hG hT).ker ≤ ((eT) c).ker := by
      intro x hx
      exact DFunLike.congr_fun (MonoidHom.mem_ker.mp hc) ⟨x, (m.mem_iff hG hT x).mpr hx⟩
    obtain ⟨hfinite, hs⟩ := centre_surjective (F := F) hG
    obtain ⟨ψ, hψ⟩ := factor_character _ _ hk
    obtain ⟨z, rfl⟩ := hs ψ
    refine ⟨z, (eT).injective (MonoidHom.ext fun x => ?_)⟩
    exact (m.pairing_centre hG hT z x).trans (hψ x)
  · rintro ⟨z, rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply MonoidHom.ext
    intro x
    exact (m.pairing_centre hG hT z x.val).trans (by
      rw [(m.mem_iff hG hT _).mp x.property, map_one]; rfl)

theorem componentCharacter_surjective : Function.Surjective (m.componentCharacter hG hT) := by
  intro χ
  obtain ⟨ψ, hψ⟩ := m.extend_character hG (m.throughTorus_of_torus hT) χ
  obtain ⟨c, rfl⟩ := (eT).surjective ψ
  exact ⟨c, MonoidHom.ext hψ⟩

/-- The dual component quotient indexing the distinct characters of rational classes. -/
def centralQuotient : (LocalDuality.Components ρ ⧸ m.centralImage hG hT) ≃* (↥(S) →* ℂˣ) :=
  (QuotientGroup.quotientMulEquivOfEq (m.componentCharacter_ker hG hT).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (m.componentCharacter_surjective hG hT))

theorem centralQuotient_apply (s : fixedDual ρ) :
    m.centralQuotient hG hT (QuotientGroup.mk (component ρ s)) =
      (descendedTate F K m.full hT s).comp (S).subtype := rfl

end Langlands.Endoscopy.SimultaneousTransfer.RegularModel

namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
open Langlands.GroupScheme LocalDuality
open scoped PointInstances
universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {p : Regular Z.X.α} (hT : IsTorus (Z.X.D.model p).Z)

local notation "m" => Z.X.D.model p
local notation "ρ" => torusAction F (AlgebraicClosure F) (RegularModel.full (m))
local notation "C" => LocalDuality.Components ρ ⧸ RegularModel.centralImage (m) Z.X.D.reductive hT
local notation "dual" => RegularModel.centralQuotient (m) Z.X.D.reductive hT

/-- A row evaluated by a dual cycle projecting to the specified component
modulo the fixed dual centre. -/
def RowAt.ProjectsTo (r : Z.RowAt p) (c : C) : Prop :=
  ∃ (D : DualChange (m).full) (Q : WeilProjection (m).full D.Y),
    r.AtCycle D (MonoidHom.id _) ∧ Q.Adjoint hT D.j D.P ∧
      QuotientGroup.mk' ((m).centralImage Z.X.D.reductive hT)
        (component ρ (Q.point hT D.cycle)) = c

theorem RowAt.ProjectsTo.label {r : Z.RowAt p} {c : C} (h : r.ProjectsTo hT c) :
    r.CycleLabel ((dual) c) := by
  obtain ⟨D, Q, hd, hq, rfl⟩ := h
  exact hd.tate hT Q hq

theorem fullVariation_of_components (h : ∀ c : C, ∃ r : Z.RowAt p, r.ProjectsTo hT c) :
    Z.FullVariation p := by
  apply fullVariation_of_labels
  apply Set.eq_univ_of_forall
  intro χ
  obtain ⟨c, rfl⟩ := (dual).surjective χ
  obtain ⟨r, hr⟩ := h c
  exact ⟨r, hr.label hT⟩

theorem fullVariation_iff_components (h : ∀ r : Z.RowAt p, ∃ c, r.ProjectsTo hT c) :
    Z.FullVariation p ↔ ∀ c : C, ∃ r : Z.RowAt p, r.ProjectsTo hT c := by
  have hl (r : Z.RowAt p) : ∃ χ, r.CycleLabel χ := by
    obtain ⟨c, hc⟩ := h r
    exact ⟨_, hc.label hT⟩
  refine ⟨fun hv c => ?_, fullVariation_of_components hT⟩
  have ha : (dual) c ∈ Z.cycleLabels p := by rw [(fullVariation_iff_labels hl).mp hv]; trivial
  obtain ⟨r, hr⟩ := ha
  obtain ⟨d, hd⟩ := h r
  have he : d = c := (dual).injective ((hd.label hT).unique hr)
  exact ⟨r, he ▸ hd⟩

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
