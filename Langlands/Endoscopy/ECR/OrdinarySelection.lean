import Langlands.Endoscopy.ECR.IntegralOccurrence
import Langlands.Endoscopy.ECR.OuterOccurrence
import Langlands.Representation.Smooth.Factorization.TwoFactorExternalTensorProof

/-! # Selection of an outer type in the ordinary Grothendieck group -/

noncomputable section
namespace Langlands.Endoscopy.ECR.OrdinarySelection
open SmoothRep SmoothRep.IrreducibleGrothendieckProof SmoothRep.FiniteLengthGrothendieckGroup VirtualRepresentation
open MixedProductTensor ProductFactorization TwistedExtension OccurrenceTest
open scoped Classical TensorProduct
universe a b u r v
variable {H : Type a} {K : Type b} [Group H] [Group K] [TopologicalSpace H] [TopologicalSpace K]
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ H R)
    {A : SmoothRep.{0,max a b,u} ℂ (H × K)} {B : SmoothRep.{0,b,u} ℂ K}

private def value (A : SmoothRep.{0,max a b,u} ℂ (H × K)) :
    FiniteLengthGrothendieckGroup.{0,b,u} ℂ K :=
  if h : ∃ B : IrreducibleObject.{0,b,u} ℂ K, (middleType τ B.val.representation).accepts A then
    ofRepresentation h.choose.val (hasFiniteLength_of_isIrreducible h.choose.property)
  else 0

private theorem value_eq (hi : B.IsIrreducible) (hf : B.HasFiniteLength)
    (e : (middleType τ B.representation).accepts A) :
    value τ A = ofRepresentation B hf := by
  have h : ∃ C : IrreducibleObject.{0,b,u} ℂ K, (middleType τ C.val.representation).accepts A :=
    ⟨⟨B,hi⟩,e⟩
  rw [value, dite_eq_left h]
  exact ofRepresentation_eq_of_equiv _ _ (h.choose_spec.some.trans e.some.symm)

private def weight : IrreducibleIsoClass.{0,max a b,u} ℂ (H × K) →
    FiniteLengthGrothendieckGroup.{0,b,u} ℂ K :=
  Quotient.lift (fun A : IrreducibleObject.{0,max a b,u} ℂ (H × K) => value τ A.val) (by
    rintro A C ⟨e⟩
    by_cases h : ∃ B : IrreducibleObject.{0,b,u} ℂ K, (middleType τ B.val.representation).accepts A.val
    · obtain ⟨B,hB⟩ := h
      have hf := hasFiniteLength_of_isIrreducible B.property
      exact (value_eq τ B.property hf hB).trans
        (value_eq τ B.property hf ((middleType τ B.val.representation).invariant (equivOfIso e) hB)).symm
    · have hc : ¬ ∃ B : IrreducibleObject.{0,b,u} ℂ K, (middleType τ B.val.representation).accepts C.val :=
        fun ⟨B,hB⟩ => h ⟨B,(middleType τ B.val.representation).invariant (equivOfIso e.symm) hB⟩
      rw [value, dite_eq_right h, value, dite_eq_right hc])

/-- Select the class of an irreducible middle multiplicity space on each simple factor,
with zero for a multiplicity space having no such model in the given universe. -/
def project (K : Type b) [Group K] [TopologicalSpace K] :
    FiniteLengthGrothendieckGroup.{0,max a b,u} ℂ (H × K) →ₗ[ℤ]
      FiniteLengthGrothendieckGroup.{0,b,u} ℂ K :=
  (extend (weight τ)).comp factorMap

private theorem project_simple (hi : A.IsIrreducible) (hf : A.HasFiniteLength) :
    project τ K (ofRepresentation A hf) = value τ A := by
  rw [project, LinearMap.comp_apply, factorMap_ofRepresentation, compositionFactors_irreducible A hi,
    extend_generator]
  rfl

theorem project_hit (hi : A.IsIrreducible) (hf : A.HasFiniteLength) (hb : B.IsIrreducible)
    (hf' : B.HasFiniteLength) (e : (middleType τ B.representation).accepts A) :
    project τ K (ofRepresentation A hf) = ofRepresentation B hf' :=
  (project_simple τ hi hf).trans (value_eq τ hb hf' e)

theorem project_miss (hi : A.IsIrreducible) (hf : A.HasFiniteLength)
    (h : ¬ (outerType K τ).accepts A) : project τ K (ofRepresentation A hf) = 0 := by
  rw [project_simple τ hi hf, value, dite_eq_right]
  exact fun ⟨B,e⟩ => h (middle_implies_outer _ B.property e)

variable {S : Type v} [AddCommGroup S] [Module ℂ S] {σ : Representation ℂ H S}
    (e : (external σ B.representation).Equiv A.representation)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible)

include e hi in
theorem tensor_miss (hs : σ.IsIrreducible) (hne : ¬ Nonempty (τ.Equiv σ)) :
    ¬ (outerType K τ).accepts A := by
  apply not_nontrivial_iff_subsingleton.mpr
  have h := MiddleIdentification.no_match e hs hi hne
  exact ⟨fun f g => (h f).trans (h g).symm⟩

include e ha hi in
theorem tensor_hit (j : τ.Equiv σ) : (middleType τ B.representation).accepts A := by
  refine ⟨MiddleIdentification.equiv (Representation.Equiv.trans (σ := external σ B.representation)
    ?_ e) ha hi⟩
  refine Representation.Equiv.mk (TensorProduct.congr j.toLinearEquiv (LinearEquiv.refl ℂ B)) ?_
  intro g
  apply TensorProduct.ext'
  intro x y
  exact congrArg (fun z => z ⊗ₜ[ℂ] B.representation g.2 y) (j.toIntertwiningMap.isIntertwining _ _ g.1 x)

include e ha hi in
/-- The ordinary projection on any simple tensor constituent, including a constituent
that is exchanged with another under the twisting automorphism. -/
theorem project_tensor (hA : A.IsIrreducible) (hf : A.HasFiniteLength) (hs : σ.IsIrreducible)
    (hB : B.IsIrreducible) (hf' : B.HasFiniteLength) :
    project τ K (ofRepresentation A hf) = if Nonempty (τ.Equiv σ) then ofRepresentation B hf' else 0 := by
  split
  next h => exact project_hit τ hA hf hB hf' (tensor_hit τ e ha hi h.some)
  next h => exact project_miss τ hA hf (tensor_miss τ e hi hs h)

/-- Actual irreducible admissible complex representations. -/
abbrev Simple (G : Type a) [Group G] [TopologicalSpace G] :=
  IrreducibleAdmissibleRep.{0,a,u} (k := ℂ) (G := G)

def simpleClass (X : Simple.{a,u} H) : FiniteLengthGrothendieckGroup.{0,a,u} ℂ H :=
  ofRepresentation X.obj (hasFiniteLength_of_isIrreducible X.property.1)

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] [TotallyDisconnectedSpace K]

def pair (X : Simple.{a,u} H) (Y : Simple.{b,u} K) : Simple.{max a b,u} (H × K) := by
  have h := admissibleExternalTensor _ _ _ _ X.obj.representation Y.obj.representation
    X.property.2 Y.property.2
  exact ⟨externalObj (X.obj,Y.obj),h.2 X.property.1 Y.property.1,h.1⟩

include ha hi in
theorem project_pair (X : Simple.{a,u} H) (Y : Simple.{b,u} K) :
    project τ K (simpleClass (pair X Y)) =
      if Nonempty (τ.Equiv X.obj.representation) then simpleClass Y else 0 :=
  project_tensor τ (A := (pair X Y).obj) (B := Y.obj) (σ := X.obj.representation)
    (Representation.Equiv.refl _) ha hi (pair X Y).property.1 _ X.property.1 Y.property.1 _

include ha hi in
/-- Any finite expansion, with repetition allowed, can be evaluated by filtering its indices. -/
theorem project_sum {ι : Type*} (s : Finset ι) (X : ι → Simple.{a,u} H) (Y : ι → Simple.{b,u} K) :
    project τ K (∑ i ∈ s, simpleClass (pair (X i) (Y i))) =
      ∑ i ∈ s with Nonempty (τ.Equiv (X i).obj.representation), simpleClass (Y i) := by
  rw [map_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ => project_pair τ ha hi _ _

end Langlands.Endoscopy.ECR.OrdinarySelection
