import Langlands.Endoscopy.Classification.ProperHeadLabels
import Langlands.Endoscopy.Classification.ComponentCosets
import Langlands.Representation.Character.SeparationProof
import Langlands.Representation.Character.CornerTrace
import Langlands.Representation.Hecke.DoubleCosetSandwich

/-! # Detecting inducing labels at a single compact open level -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Classification Langlands.Correspondence Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i f h o g r

namespace LocalGroup
open Hecke HeckeAlgebra CharacterSeparation
variable {L : LocalGroup.{g}} (d d' : L.Irr.{g,r})

/-- The level can be chosen from the reference representation alone. -/
structure DetectingLevel where
  K : OpenSubgroup L.X
  compact : IsCompact (K : Set L.X)
  visible : fixedVectors (L.model d).representation K.toSubgroup ≠ ⊥

theorem detectingLevel_nonempty : Nonempty (DetectingLevel d) := by
  have := nontrivial_of_isIrreducible d.val.exists_eq.choose_spec.choose
  obtain ⟨v,hv⟩ := exists_ne (0 : L.model d)
  obtain ⟨K,hK,hvK,_⟩ := exists_compactOpen_fixed d.property.1 d.property.1 v v
  exact ⟨K,hK,fun e => hv ((Submodule.mem_bot ℂ).mp (e ▸ hvK))⟩

variable (K : OpenSubgroup L.X) (hK : IsCompact (K : Set L.X))

def levelTrace : Corner L.haar K hK →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ _).comp (cornerAction L.haar (L.model d).representation d.property.1 K hK).toLinearMap

theorem levelTrace_theta (a : Corner L.haar K hK) :
    levelTrace d K hK a = L.theta d (Character.cornerTestFunction L.haar K hK a) :=
  (distribution_corner L.haar (L.model d).representation d.property K hK a).symm

theorem levelTrace_one : levelTrace d K hK 1 =
    (Module.finrank ℂ (fixedVectors (L.model d).representation K.toSubgroup) : ℂ) := by
  have := d.property.2 K
  unfold levelTrace
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, Module.End.one_eq_id,
    LinearMap.trace_id]

variable {d d' K hK}

/-- The corner unit detects whether the second representation has fixed vectors.
The full corner then identifies the two simple modules and their ambient classes. -/
theorem irr_eq_of_levelTrace (hv : fixedVectors (L.model d).representation K.toSubgroup ≠ ⊥)
    (ht : ∀ a, levelTrace d K hK a = levelTrace d' K hK a) : d = d' := by
  let ρ := (L.model d).representation
  let σ := (L.model d').representation
  have hi : ρ.IsIrreducible := d.val.exists_eq.choose_spec.choose
  have hj : σ.IsIrreducible := d'.val.exists_eq.choose_spec.choose
  have hρ : IsAdmissible ρ := d.property
  have hσ : IsAdmissible σ := d'.property
  have := hρ.2 K
  have := hσ.2 K
  have hu := ht 1
  rw [levelTrace_one, levelTrace_one, Nat.cast_inj] at hu
  have hw : fixedVectors σ K.toSubgroup ≠ ⊥ := fun e =>
    hv (Submodule.finrank_eq_zero.mp (hu.trans (Submodule.finrank_eq_zero.mpr e)))
  let _ := cornerModule L.haar ρ hρ.1 K hK
  let _ := cornerModule L.haar σ hσ.1 K hK
  have := cornerModule_isScalarTower L.haar ρ hρ.1 K hK
  have := cornerModule_isScalarTower L.haar σ hσ.1 K hK
  have := CompactCoefficientClass.isSimpleModule_fixedVectors L.haar ρ hρ.1 K hK hi hv
  have := CompactCoefficientClass.isSimpleModule_fixedVectors L.haar σ hσ.1 K hK hj hw
  obtain ⟨φ⟩ := nonempty_linearEquiv_of_trace_eq (A := Corner L.haar K hK)
    (M := fixedVectors ρ K.toSubgroup) (N := fixedVectors σ K.toSubgroup) ht
  have : Nontrivial (fixedVectors ρ K.toSubgroup) := Submodule.nontrivial_iff_ne_bot.mpr hv
  obtain ⟨a,ha⟩ := exists_ne (0 : fixedVectors ρ K.toSubgroup)
  refine irr_eq_of_equiv (nonempty_equiv_of_cornerAction_eq_zero_iff L.haar K hK
    hρ.1 hi hσ.1 hj a (φ a) (fun e => ha (Subtype.ext e))
    (fun e => ha (φ.map_eq_zero_iff.mp (Subtype.ext e))) ?_)
  intro e
  have hφ : φ (cornerAction L.haar ρ hρ.1 K hK e a) =
      cornerAction L.haar σ hσ.1 K hK e (φ a) := φ.map_smul e a
  rw [← hφ, φ.map_eq_zero_iff]

namespace DetectingLevel
variable (P : DetectingLevel d) (d' : L.Irr.{g,r})

def joint (x : L.X) : ℂ × ℂ :=
  let a := Corner.doubleCoset P.K P.compact L.haar x
  (levelTrace d P.K P.compact a, levelTrace d' P.K P.compact a)

structure Samples where
  n : ℕ
  points : Fin n → L.X
  independent : LinearIndependent ℂ (P.joint d' ∘ points)
  spans : Submodule.span ℂ (Set.range (P.joint d' ∘ points)) =
    Submodule.span ℂ (Set.range (P.joint d'))

open private LocalGroup.CosetBasis.select from Langlands.Endoscopy.Classification.ComponentCosets

theorem samples_nonempty : Nonempty (P.Samples d') := by
  obtain ⟨n,x,h,e⟩ := LocalGroup.CosetBasis.select (P.joint d')
  exact ⟨n,x,h,e⟩

variable {P d'} (S : P.Samples d')

theorem Samples.bound : S.n ≤ 2 := by
  simpa only [Fintype.card_fin, Module.finrank_prod, Module.finrank_self] using
    S.independent.fintype_card_le_finrank

def Samples.Agree : Prop := ∀ j, (P.joint d' (S.points j)).1 = (P.joint d' (S.points j)).2

theorem Samples.agree_iff : S.Agree ↔ d = d' := by
  refine ⟨fun h => ?_, by rintro rfl; exact fun _ => rfl⟩
  let F : ℂ × ℂ →ₗ[ℂ] ℂ := LinearMap.fst ℂ _ _ - LinearMap.snd ℂ _ _
  have hs : Submodule.span ℂ (Set.range (P.joint d')) ≤ LinearMap.ker F := by
    rw [← S.spans]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h j))
  have he : ⊤ ≤ LinearMap.ker (levelTrace d P.K P.compact - levelTrace d' P.K P.compact) := by
    rw [← Corner.span_range_doubleCoset P.K P.compact L.haar]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact hs (Submodule.subset_span (Set.mem_range_self x))
  exact irr_eq_of_levelTrace (hK := P.compact) P.visible fun a =>
    sub_eq_zero.mp (LinearMap.mem_ker.mp (he (Submodule.mem_top : a ∈ ⊤)))

end DetectingLevel
end LocalGroup

namespace PacketTable.GeneralLinear
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p}
    {e : ReciprocityCandidate F} {c : SupercuspidalMap.{f,0,max f h} F}
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,f,max f h,o} K} (T : B.GeneralLinear)
    (R : ∀ b, WeilRow F (B.C.lDim b))
local instance cornerTopology (F : PadicField.{f} p) : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
variable (ι : ∀ n, (T.group n).X ≃ₜ* Langlands.GeneralLinear n F.Carrier)
    (hc : SupercuspidalDeterminantCompatibility F e c)

/-- Per block the level need only see the matrix head, pulled back to the given group. -/
structure HeadSamples where
  level : ∀ b, LocalGroup.DetectingLevel (headLabels B R T.group ι hc b)
  sample : ∀ b, (level b).Samples (T.rep b)

theorem headSamples_nonempty : Nonempty (T.HeadSamples R ι hc) := by
  let P := fun b => (LocalGroup.detectingLevel_nonempty (headLabels B R T.group ι hc b)).some
  exact ⟨P,fun b => ((P b).samples_nonempty (T.rep b)).some⟩

variable {T R ι hc}

theorem HeadSamples.coherent_iff (S : T.HeadSamples R ι hc) :
    T.CoherentRows c R ι ↔ ∀ b, (S.sample b).Agree := by
  refine (coherent_iff_labels B R T.group ι hc T.rep).trans ?_
  exact ⟨fun h b => (S.sample b).agree_iff.mpr (congrFun h b).symm,
    fun h => funext fun b => ((S.sample b).agree_iff.mp (h b)).symm⟩

end PacketTable.GeneralLinear
end Langlands.Endoscopy.Classification
