import Langlands.Endoscopy.ECR.OrdinarySelection

/-! # Admissible expansions and ordinary multiplicities of a projection -/

noncomputable section
namespace Langlands.Endoscopy.ECR.OrdinarySelection
open SmoothRep SmoothRep.IrreducibleGrothendieckProof SmoothRep.FiniteLengthGrothendieckGroup
open OccurrenceTest VirtualRepresentation
open scoped Classical
universe a b u r w
variable {H : Type a} {K : Type b} [Group H] [Group K] [TopologicalSpace H] [TopologicalSpace K]
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ H R)
    {W : Type w} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ K W)

/-- The test giving composition length. -/
def total (K : Type b) [Group K] [TopologicalSpace K] : OccurrenceTest.{b,u} K where
  accepts _ := True
  invariant _ _ := trivial

/-- The indicator of a specified representation up to equivalence. -/
def specific : OccurrenceTest.{b,u} K where
  accepts B := Nonempty (π.Equiv B.representation)
  invariant e h := ⟨h.some.trans e⟩

theorem total_simple (Y : Simple.{b,u} K) : (total K).onK0 (simpleClass Y) = 1 := by
  rw [simpleClass, onK0_simple _ Y.property.1, ite_eq_left (show (total K).accepts Y.obj from trivial)]

theorem specific_simple (Y : Simple.{b,u} K) : (specific π).onK0 (simpleClass Y) =
    if Nonempty (π.Equiv Y.obj.representation) then 1 else 0 := by
  rw [simpleClass, onK0_simple _ Y.property.1]
  rfl

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]

/-- Actual admissible finite-length classes are sums of admissible simple classes. -/
theorem simpleExpansion {A : SmoothRep.{0,a,u} ℂ H} (h : A.IsAdmissible) (hf : A.HasFiniteLength) :
    ∃ n : ℕ, ∃ X : Fin n → Simple.{a,u} H, ofRepresentation A hf = ∑ i, simpleClass (X i) := by
  obtain ⟨n,s,hs⟩ := MultiplicityAdditivityProof.exists_series hf
  have hcof := Renard.CompactRepresentation.ProjectionDistribution.compactOpenCofinal (G := H)
  have hg (i : Fin n) : (gradedSmooth s i).IsAdmissible := by
    obtain ⟨a,ha⟩ := filtration_step_shortExact s i
    exact ((isAdmissible_iff_of_shortExact hcof a (s.gradedProjection i).hom ha.1 ha.2.1 ha.2.2
      (subrepresentation A (s.subrepresentation i.succ)).isSmooth).mp
      (TwistedExtension.sub_adm h (s.subrepresentation i.succ))).2
  refine ⟨n,fun i => ⟨gradedSmooth s i,hs i,hg i⟩,?_⟩
  rw [← realize_seriesClass s hs hf, seriesClass, map_sum]
  exact Finset.sum_congr rfl fun i _ => realizeIrreducibles_generator_irreducibleIsoClass
    (gradedSmooth s i) (hs i) (hasFiniteLength_of_isIrreducible (hs i))

variable [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] [TotallyDisconnectedSpace K]

theorem factor (A : Simple.{max a b,u} (H × K)) :
    ∃ (X : Simple.{a,u} H) (Y : Simple.{b,u} K), Nonempty (A.obj.representation.Equiv
      (pair X Y).obj.representation) := by
  obtain ⟨S,V,σ,ρ,hs,his,hv,hiv,e⟩ :=
    admissibleProductFactorization H K A.obj A.obj.representation A.property.2 A.property.1
  exact ⟨⟨SmoothRep.of σ hs.1,his,hs⟩,⟨SmoothRep.of ρ hv.1,hiv,hv⟩,e⟩

theorem pairExpansion {A : SmoothRep.{0,max a b,u} ℂ (H × K)} (h : A.IsAdmissible)
    (hf : A.HasFiniteLength) : ∃ n : ℕ, ∃ (X : Fin n → Simple.{a,u} H) (Y : Fin n → Simple.{b,u} K),
      ofRepresentation A hf = ∑ i, simpleClass (pair (X i) (Y i)) := by
  obtain ⟨n,F,hF⟩ := simpleExpansion h hf
  choose X Y e using fun i => factor (F i)
  refine ⟨n,X,Y,hF.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  exact ofRepresentation_eq_of_equiv _ _ (e i).some

variable (ha : IsAdmissible τ) (hi : τ.IsIrreducible) (hπ : π.IsIrreducible)

include ha hi hπ in
private theorem counts_pair (X : Simple.{a,u} H) (Y : Simple.{b,u} K) :
    let D := simpleClass (pair X Y)
    (outerType K τ).onK0 D = (total K).onK0 (project τ K D) ∧
    (middleType τ π).onK0 D = (specific π).onK0 (project τ K D) := by
  dsimp only
  have h := (pair X Y).property.1
  rw [project_pair τ ha hi, simpleClass, onK0_simple _ h, onK0_simple _ h]
  by_cases he : Nonempty (τ.Equiv X.obj.representation)
  ·
    have hm := tensor_hit τ (A := (pair X Y).obj) (B := Y.obj) (σ := X.obj.representation)
      (Representation.Equiv.refl _) ha hi he.some
    have ho := middle_implies_outer _ Y.property.1 hm
    have heq : (middleType τ π).accepts (pair X Y).obj ↔ Nonempty (π.Equiv Y.obj.representation) :=
      ⟨fun u => ⟨u.some.trans hm.some.symm⟩, fun u => ⟨u.some.trans hm.some⟩⟩
    rw [ite_eq_left he, ite_eq_left ho, total_simple, specific_simple, heq]
    exact ⟨rfl,rfl⟩
  ·
    have ho := tensor_miss τ (A := (pair X Y).obj) (B := Y.obj) (σ := X.obj.representation)
      (Representation.Equiv.refl _) hi X.property.1 he
    have hm : ¬ (middleType τ π).accepts (pair X Y).obj := fun u => ho (middle_implies_outer _ hπ u)
    rw [ite_eq_right he, ite_eq_right ho, ite_eq_right hm, map_zero, map_zero]
    exact ⟨rfl,rfl⟩

include ha hi hπ in
/-- The projection simultaneously records the outer count and the count refined by a middle type. -/
theorem counts {A : SmoothRep.{0,max a b,u} ℂ (H × K)} (h : A.IsAdmissible)
    (hf : A.HasFiniteLength) :
    let D := ofRepresentation A hf
    (outerType K τ).onK0 D = (total K).onK0 (project τ K D) ∧
    (middleType τ π).onK0 D = (specific π).onK0 (project τ K D) := by
  obtain ⟨n,X,Y,hXY⟩ := pairExpansion h hf
  dsimp only
  simp only [hXY, map_sum]
  have hp (i : Fin n) := counts_pair τ π ha hi hπ (X i) (Y i)
  exact ⟨Finset.sum_congr rfl fun i _ => (hp i).1,Finset.sum_congr rfl fun i _ => (hp i).2⟩

include ha hi in
/-- Computing the outer count alone does not require fixing a middle representation. -/
theorem outer_count {A : SmoothRep.{0,max a b,u} ℂ (H × K)} (h : A.IsAdmissible)
    (hf : A.HasFiniteLength) : (outerType K τ).onK0 (ofRepresentation A hf) =
      (total K).onK0 (project τ K (ofRepresentation A hf)) := by
  obtain ⟨n,X,Y,hXY⟩ := pairExpansion h hf
  simp only [hXY, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (counts_pair τ (Y i).obj.representation ha hi (Y i).property.1 (X i) (Y i)).1

end Langlands.Endoscopy.ECR.OrdinarySelection
