import Langlands.Covering.KazhdanPatterson.KPFixedCentreFamily
import Langlands.Covering.KazhdanPatterson.KPTraceFibreLift

/-! # A common expansion of central traces containing a prescribed family -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open Langlands.Analysis Langlands.Analysis.OperatorIdeals _root_.MeasureTheory Langlands.Global
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
  {Ω : Subgroup.center D.cocycle.Extension →* ℂˣ} {ε : A →* ℂˣ}

open scoped _root_.InnerProductSpace
local notation "H" => Lp ℂ 2 ν

/-- A fixed orthogonal family in a central sector giving a trace expansion
simultaneously for all trace-class operators with discrete range in the sector. -/
def IsKPSectorExpansion (hν : IsKPQuotientRightInvariant D σ ν) (ε : A →* ℂˣ)
    (Ω : Subgroup.center D.cocycle.Extension →* ℂˣ) (C : Set (Submodule ℂ H)) : Prop :=
  (∀ X ∈ C, IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧ HasKPCentralAction ν hν Ω X) ∧
  C.Pairwise (fun X Y => X ⟂ Y) ∧
  ∀ T : H →L[ℂ] H, IsTraceClass T → (∀ x, T x ∈ discretePart (kpL2RightAction ν hν)) →
    (∀ x, T x ∈ kpGenuineL2 ν hν ε) → (∀ x, T x ∈ kpCentralEigenspace hν Ω) →
    HasSum (fun i : C => kpDiscreteTraceWeight C T i.val) (operatorTrace T)

variable {F C : Set (Submodule ℂ (Lp ℂ 2 ν))} {P : Submodule ℂ (Lp ℂ 2 ν) → Prop}

/-- An orthogonal spanning family selected by a further condition is exactly
the part of some common central trace expansion satisfying that condition. -/
theorem IsKPDiscreteFamily.exists_sectorExpansion
    (hF : IsKPDiscreteFamily hν ε (fun X => HasKPCentralAction ν hν Ω X ∧ P X) F) :
    ∃ C, IsKPSectorExpansion hν ε Ω C ∧ F = {X ∈ C | P X} := by
  obtain ⟨B,hFB,hB,ho,hd⟩ := exists_orthogonal_irreducible_family_superset (kpL2RightAction ν hν)
    (fun g x => (kpL2RightTranslate ν hν g).norm_map x) F (fun X hx => (hF.1 X hx).1.2) hF.2.1
  let C := {X ∈ B | IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧ HasKPCentralAction ν hν Ω X}
  have hCB : C ⊆ B := fun _ h => h.1
  refine ⟨C,⟨fun X hx => hx.2,ho.mono hCB,?_⟩,?_⟩
  · intro T ht hr hg hz
    have hs := hasSum_kpDiscreteTraceWeight hB ho hd ht hr
    have hs' : HasSum (fun i : C => kpDiscreteTraceWeight B T i.val) (operatorTrace T) := by
      refine (Subtype.val_injective.hasSum_iff ?_).mpr hs
      intro X hx
      by_contra hn
      obtain ⟨hb,hg'⟩ := kpDiscreteTraceWeight_support hB hg hn
      exact hx ⟨⟨X,hb,hg',kpDiscreteTraceWeight_central hz hg' hn⟩,rfl⟩
    apply hs'.congr_fun
    intro i
    let : CompleteSpace i.val := (hB _ (hCB i.property)).1.completeSpace_coe
    rw [kpDiscreteTraceWeight_eq hB T (hCB i.property),
      kpDiscreteTraceWeight_eq (fun X hx => hB X (hCB hx)) T i.property]
  · ext X
    constructor
    · intro hx
      obtain ⟨hg,hz,hp⟩ := hF.1 X hx
      exact ⟨⟨hFB hx,hg,hz⟩,hp⟩
    rintro ⟨⟨hb,hg,hz⟩,hp⟩
    by_contra hn
    have hperp : X ≤ (sSup F).topologicalClosureᗮ := by
      rw [Submodule.orthogonal_closure, sSup_eq_iSup', ← Submodule.iInf_orthogonal]
      exact le_iInf fun i => (ho hb (hFB i.property) (fun he => hn (he.symm ▸ i.property))).le
    have hz' := le_inf (hF.2.2 X hg ⟨hz,hp⟩) hperp
    rw [Submodule.inf_orthogonal_eq_bot] at hz'
    exact hg.2.2.1 (bot_unique hz')

/-- After isolation one can sum over the original family, with its original
indices, when every weight outside the selected condition vanishes. -/
theorem kpSectorSum_restrict (he : F = {X ∈ C | P X}) {w : Submodule ℂ H → ℂ} {a : ℂ}
    (hs : HasSum (fun i : C => w i.val) a) (hz : ∀ X ∈ C, ¬ P X → w X = 0) :
    HasSum (fun i : F => w i.val) a := by
  subst F
  let j : {X ∈ C | P X} → C := fun i => ⟨i.val,i.property.1⟩
  have hj : Function.Injective j := fun _ _ he => Subtype.ext (congrArg (fun x : C => x.val) he)
  refine (hj.hasSum_iff ?_).mpr hs
  intro i hi
  exact hz i.val i.property fun hp => hi ⟨⟨i.val,i.property,hp⟩,rfl⟩

end Langlands.KazhdanPatterson
