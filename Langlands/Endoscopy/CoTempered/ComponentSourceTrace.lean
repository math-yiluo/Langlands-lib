import Langlands.Endoscopy.CoTempered.ComponentSplitTrace
import Langlands.Endoscopy.CoTempered.DualSplittingProof
import Langlands.Representation.Clifford.Twist

/-! # Detecting the component sign from the old splitting -/

noncomputable section
set_option maxHeartbeats 1800000
open CategoryTheory MeasureTheory
universe g r j h

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted

namespace ComponentFamily
variable {G : Type g} [Group G] {K : Subgroup G} (D : IndexTwo K)
    {V : Type r} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
    {W : Type h} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G W}
    {J : Type j} [Fintype J] {U : J → Type r} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] {τ : ∀ i, Representation ℂ G (U i)}
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K] [SigmaCompactSpace K]
    (μ : Measure K) [μ.IsHaarMeasure]

/-- A splitting on the source of the comparison suffices. -/
theorem outside_of_source_trace (S : Summands σ τ)
    (e : Representation.Equiv (σ.comp K.subtype) (ρ.comp K.subtype))
    (irr : ∀ i, Representation.IsIrreducible ((τ i).comp K.subtype))
    (sep : ∀ i k, Nonempty (Representation.Equiv ((τ i).comp K.subtype)
      ((τ k).comp K.subtype)) → i = k)
    {t : ℂ} (ht : t ≠ 0) (tr : TraceAgreement D μ σ ρ t) (x : V) :
    e (σ D.ε x) = t • ρ D.ε (e x) := by
  have rev : TraceAgreement D μ ρ σ t⁻¹ := by
    obtain ⟨a,b,h⟩ := tr
    exact ⟨b,a, by rw [h, inv_smul_smul₀ ht]⟩
  have eq := outside_of_split_trace D S e.symm μ irr sep rev (e x)
  rw [Representation.Equiv.symm_apply_apply] at eq
  calc
    _ = e (t • e.symm (ρ D.ε (e x))) := by rw [eq, smul_inv_smul₀ ht]
    _ = _ := by rw [map_smul, Representation.Equiv.apply_symm_apply]

end ComponentFamily

namespace DualImages
variable {G : Type g} [Group G] [TopologicalSpace G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
    {J : Type j} [Fintype J] {U : J → Type r} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] {τ : ∀ i, Representation ℂ G (U i)} (S : Summands σ τ)
    {L : LocalGroup.{g}} (b : L.X ≃ₜ* G)
    (F : SmoothRep.{0,g,r} ℂ L.X ⥤ SmoothRep.{0,g,r} ℂ L.X) [F.Additive]
    (hs : IsSmooth σ) (A : J → SmoothRep.{0,g,r} ℂ L.X)
    (src : ∀ i, Representation.Equiv ((τ i).comp b.toMonoidHom) (A i).representation)

local notation "T" => F.obj (SmoothRep.pullback b (SmoothRep.of σ hs))

include S src in
/-- Apply the functor to the old splitting before identifying the total
representation with the opposite induction. -/
theorem imageSplitting {U' : J → Type r} [∀ i, AddCommGroup (U' i)] [∀ i, Module ℂ (U' i)]
    (δ : ∀ i, Representation ℂ L.X (U' i))
    (part : ∀ i, (F.obj (A i)).representation.Equiv (δ i)) :
    Nonempty (Summands (T).representation δ) := by
  let Q : ObjectProperty (SmoothRep.{0,g,r} ℂ G) := ⊤
  let P := SmoothRep.pullbackFunctor.{g,g,r} b
  let : P.Additive := ⟨by intros; rfl⟩
  exact dualSplitting.{g,r,r,j,0,0,0,0,0,0,0}.1 S _ δ {
    Q := Q
    smooth := hs
    mem := trivial
    partSmooth := fun i => isSmooth_subrepresentation hs (S.inc i).range
    partMem := fun _ => trivial
    F := Q.ι ⋙ P ⋙ F
    total := Representation.Equiv.refl _
    part := fun i => (SmoothRep.equivOfIso (F.mapIso (rangeIso S b hs A src i))).trans (part i) }

variable [LocallyCompactSpace L.identity.toSubgroup] [SigmaCompactSpace L.identity.toSubgroup]
    (D : IndexTwo L.identity.toSubgroup) (M : L.AubertModels.{g,r})
    {W : Type r} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ L.X W)
    (a c : J → L.Irr.{g,r}) (label : ∀ i, M.dual (a i) = c i)
    (χ : L.X →* ℂˣ) (hχ : L.identity.toSubgroup ≤ χ.ker)
    (parts : ∀ i, (F.obj (A i)).representation.Equiv (twist χ (M.sharp (a i)).representation))
    (irr : ∀ i, (SmoothRep.restrictSubgroup L.identity.toSubgroup (M.sharp (a i))).IsIrreducible)
    (sep : ∀ i k, Nonempty (Representation.Equiv
      ((M.sharp (a i)).representation.comp L.identity.toSubgroup.subtype)
      ((M.sharp (a k)).representation.comp L.identity.toSubgroup.subtype)) → i = k)
    {B : ρ.IntertwiningMap ρ}
    {R : Representation.IntertwiningMap (σ.comp b.toMonoidHom) (σ.comp b.toMonoidHom)}
    {O : AubertModel.{g,r,h} ρ B (σ.comp b.toMonoidHom) R}
    (P : O.TerminalComparison (isSmooth_comp b.toMonoidHom b.continuous hs) F)
    (range : L.identity.toSubgroup ≤ O.restrict.range)
    (μ : Measure L.identity.toSubgroup) [μ.IsHaarMeasure]
    (tr : ComponentFamily.TraceAgreement D μ
      (F.obj (SmoothRep.pullback b (SmoothRep.of σ hs))).representation ρ (χ D.ε : ℂ))

include S src parts irr sep range tr hχ in
theorem outside_of_images (x : T) :
    P.comparison ((T).representation D.ε x) = (χ D.ε : ℂ) • ρ D.ε (P.comparison x) := by
  obtain ⟨S'⟩ := imageSplitting S b F hs A src
    (fun i => twist χ (M.sharp (a i)).representation) parts
  apply ComponentFamily.outside_of_source_trace D μ S' (P.onComponent range)
    _ _ (Units.ne_zero _) tr x
  · intro i
    rw [Clifford.twist_comp_subtype hχ]
    exact irr i
  · intro i k
    rw [Clifford.twist_comp_subtype hχ, Clifford.twist_comp_subtype hχ]
    exact sep i k

/-- The test on the induced representation and the assignment on the old
summands give the new splitting without assuming any target splitting. -/
def ofSourceTrace : DualImages S ρ (fun i => (L.model (c i)).representation) :=
  ofCommonCharacter S M b F hs ρ a c A src label χ (ComponentAssignment.open_kernel D χ hχ) parts
    (P.signedEquiv D range χ (fun k => hχ k.property)
      (outside_of_images S b F hs A src D M ρ a χ hχ parts irr sep P range μ tr))

theorem ofSourceTrace_total (x : T) :
    (ofSourceTrace S b F hs A src D M ρ a c label χ hχ parts irr sep P range μ tr).total x =
      P.comparison x := rfl

include S src parts irr sep P range tr hχ in
theorem fullEndomorphisms_of_source_trace (stable : O.Q.IsStableUnderRetracts) :
    O.FullEndomorphisms :=
  P.fullEndomorphisms_of_component D stable range χ (fun k => hχ k.property)
    (outside_of_images S b F hs A src D M ρ a χ hχ parts irr sep P range μ tr)

end DualImages
end Langlands.Endoscopy.CoTempered
