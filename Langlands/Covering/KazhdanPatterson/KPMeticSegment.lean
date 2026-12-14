import Langlands.Covering.KazhdanPatterson.KPMeticFactor
import Langlands.Covering.KazhdanPatterson.KPWeakClassSegment
import Langlands.Covering.KazhdanPatterson.CoverParabolicCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPLiftDeterminantTwist
import Langlands.Representation.Classification.HeadTargetTransport

open CategoryTheory MeasureTheory
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open GeneralLinear
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
private abbrev meticSegmentTopology (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
  LocalFieldData.ofInstances F
local notation "T₀" => meticSegmentTopology F

section General
variable (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
local notation "G" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- The factor is a head of a covered segment starting at zero. The ordinary segment
is the expansion of a block which describes the entire weak line of the covered base. -/
def KPMeticSegmentMatch {r : ℕ} (P : KPGenuineSmoothRep.{0,0} (G r) (D r).topology ε)
    (Δ : Segment.{0,0} T₀) (A : KPCuspidalSegment.{0,0} hn hA K H c D ε) : Prop :=
  A.val.degree = r ∧ A.val.start = 0 ∧
  (∃ (χ : Subgroup.center (G A.val.degree).Extension →* ℂˣ)
     (Q : KPGenuineSmoothRep.{0,0} (G A.val.degree) (D A.val.degree).topology ε),
     HEq Q P ∧ IsKPSegmentHead hn hA K H c D ε A.val χ Q) ∧
  (∃ δ : Segment.{0,0} T₀, Δ = δ.expand A.val.length A.val.length_pos ∧
    ∀ k : ℤ, KPWeakClassHasHead hn K H c D ε (A.weakClassAt k) (δ.twist (k * (δ.length : ℝ))))

theorem meticScalar_of_reindexed_equiv {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear r F) V) (ω : Fˣ →* ℂˣ) (hω : HasScalarCharacter ρ scalar ω)
    (Δ : Segment.{0,0} T₀) (h : r = Δ.degree)
    (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F))
    (e : ρ.Equiv (π.representation.comp (reindex (finCongr h)).toMonoidHom)) :
    HasScalarCharacter π.representation scalar ω := by
  subst r
  rw [reindex_finCongr_rfl] at e
  exact meticScalar_of_equiv e hω

omit [NeZero n] in
private theorem transport_metic_head (A : KPCuspidalSegment.{0,0} hn hA K H c D ε)
    (χ : Subgroup.center (G A.val.degree).Extension →* ℂˣ)
    (P Q : KPGenuineSmoothRep.{0,0} (G A.val.degree) (D A.val.degree).topology ε)
    (hQ : IsKPSegmentHead hn hA K H c D ε A.val χ Q)
    (hi : Nonempty (P ≅ Q)) : IsKPSegmentHead hn hA K H c D ε A.val χ P := by
  let := (D A.val.degree).topology
  let i := hi.some
  let e := SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso i.symm)
  obtain ⟨m, τ, hτ, hh⟩ := hQ
  exact ⟨m, τ, hτ, Langlands.Classification.IsIrreducibleHead.of_targetEquiv hh e⟩



omit [NeZero n] in
private theorem scalar_of_head (A : KPCuspidalSegment.{0,0} hn hA K H c D ε)
    (χ : Subgroup.center (G A.val.degree).Extension →* ℂˣ)
    (Q : KPGenuineSmoothRep.{0,0} (G A.val.degree) (D A.val.degree).topology ε)
    (hQ : IsKPSegmentHead hn hA K H c D ε A.val χ Q) :
    letI := (D A.val.degree).topology
    HasScalarCharacter Q.obj.representation (Subgroup.center (G A.val.degree).Extension).subtype χ := by
  let := (D A.val.degree).topology
  exact IsKPSegmentHead.hasCentralCharacter hn hA K H c D ε hQ

private theorem realize_by_uniqueness {C X : Type*} {g p : C → Prop}
    {Z : C → X → Prop} {B L L' : X → Prop} {R : X → X → Prop}
    {x : X} {Head : C → X → Prop}
    (hc : ∃ c, g c ∧ p c ∧ Z c x ∧ ∀ y, B y → Z c y → L y → R x y)
    (hex : ∀ c, g c → p c → (∃ y, Head c y) ∧ ∀ y, Head c y → L' y)
    (hb : ∀ c y, Head c y → B y) (hz : ∀ c y, Head c y → Z c y)
    (hl : ∀ y, L' y → L y) (ht : ∀ c y, Head c y → R x y → Head c x) :
    ∃ c, Head c x := by
  obtain ⟨c, hg, hp, -, hu⟩ := hc
  obtain ⟨⟨y, hy⟩, h⟩ := hex c hg hp
  exact ⟨c, ht c y hy (hu y (hb c y hy) (hz c y hy) (hl y (h y hy)))⟩

omit [NeZero n] in
/-- The cosocle assertion for all compatible characters identifies the given genuine
factor with a head, completing a match from weak-line and expansion data. -/
theorem KPMeticSegmentMatch.of_cosocle (A : KPCuspidalSegment.{0,0} hn hA K H c D ε)
    (hf : ∀ χ Q, IsKPSegmentHead hn hA K H c D ε A.val χ Q →
      KPMeticFactor (G A.val.degree) (D A.val.degree) ε Q)
    {r : ℕ} (hr : A.val.degree = r) (hz : A.val.start = 0)
    (P : KPGenuineSmoothRep.{0,0} (G r) (D r).topology ε)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear r F) V) (ω : Fˣ →* ℂˣ)
    (hu : letI := (D r).topology
      ∃ χ : Subgroup.center (G r).Extension →* ℂˣ,
        (∀ a, χ ⟨inl (G r) a, (G r).inl_mem_center a⟩ = ε.val a) ∧
        (∀ x, χ ⟨_, scalarPowerLift_mem_center (G r) n hA x⟩ = ω x) ∧
        HasScalarCharacter P.obj.representation (Subgroup.center (G r).Extension).subtype χ ∧
        ∀ Q : KPGenuineSmoothRep.{0,0} (G r) (D r).topology ε,
          KPMeticFactor (G r) (D r) ε Q →
          HasScalarCharacter Q.obj.representation (Subgroup.center (G r).Extension).subtype χ →
          IsKPCharacterLift hn (K r) H c (D r) ε Q.obj.representation ρ → Nonempty (P ≅ Q))
    (Δ : Segment.{0,0} T₀)
    (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F))
    (h₂ : A.val.degree = Δ.degree)
    (h : r = Δ.degree)
    (e : ρ.Equiv (π.representation.comp (reindex (finCongr h)).toMonoidHom))
    (hex : ∀ χ : Subgroup.center (G A.val.degree).Extension →* ℂˣ,
      (∀ a, χ ⟨inl (G A.val.degree) a, (G A.val.degree).inl_mem_center a⟩ = ε.val a) →
      (∀ x, χ ⟨_, scalarPowerLift_mem_center (G A.val.degree) n hA x⟩ = ω x) →
      (∃ Q : KPGenuineSmoothRep.{0,0} (G A.val.degree) (D A.val.degree).topology ε, IsKPSegmentHead hn hA K H c D ε A.val χ Q) ∧
      ∀ Q : KPGenuineSmoothRep.{0,0} (G A.val.degree) (D A.val.degree).topology ε, IsKPSegmentHead hn hA K H c D ε A.val χ Q →
        IsKPCharacterLift hn (K A.val.degree) H c (D A.val.degree) ε
          (letI := (D A.val.degree).topology; Q.obj.representation)
          (π.representation.comp (reindex (finCongr h₂)).toMonoidHom))
    (δ : Segment.{0,0} T₀) (hΔ : Δ = δ.expand A.val.length A.val.length_pos)
    (hw : ∀ k : ℤ, KPWeakClassHasHead hn K H c D ε (A.weakClassAt k) (δ.twist (k * (δ.length : ℝ)))) :
    KPMeticSegmentMatch hn hA K H c D ε P Δ A := by
  subst r
  let := (D A.val.degree).topology
  have hh : ∃ χ, IsKPSegmentHead hn hA K H c D ε A.val χ P := by
    refine realize_by_uniqueness (C := Subgroup.center (G A.val.degree).Extension →* ℂˣ) (x := P) (R := fun X Y => Nonempty (X ≅ Y))
      (Head := IsKPSegmentHead hn hA K H c D ε A.val)
      (g := fun χ => ∀ a, χ ⟨inl (G A.val.degree) a, (G A.val.degree).inl_mem_center a⟩ = ε.val a)
      (p := fun χ => ∀ x, χ ⟨_, scalarPowerLift_mem_center (G A.val.degree) n hA x⟩ = ω x)
      (Z := fun χ Q => HasScalarCharacter Q.obj.representation (Subgroup.center (G A.val.degree).Extension).subtype χ)
      (B := KPMeticFactor (G A.val.degree) (D A.val.degree) ε)
      (L := fun Q => IsKPCharacterLift hn (K A.val.degree) H c (D A.val.degree) ε Q.obj.representation ρ)
      (L' := fun Q => IsKPCharacterLift hn (K A.val.degree) H c (D A.val.degree) ε Q.obj.representation
        (π.representation.comp (reindex (finCongr h₂)).toMonoidHom))
      hu hex hf (scalar_of_head hn hA K H c D ε A) ?_
      (fun χ => transport_metic_head hn hA K H c D ε A χ P)
    intro Q hL
    exact IsKPCharacterLift.of_linear_equiv hn (K A.val.degree) H c (D A.val.degree) ε hL e
  exact ⟨rfl, hz, ⟨hh.choose, P, HEq.rfl, hh.choose_spec⟩, δ, hΔ, hw⟩

end General
end Langlands.KazhdanPatterson
