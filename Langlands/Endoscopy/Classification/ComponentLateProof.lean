import Langlands.Endoscopy.Classification.ComponentLate
import Langlands.Endoscopy.Classification.LateSpehProof
import Langlands.Endoscopy.Classification.LateStagesProof
import Langlands.Endoscopy.Classification.ResidualInductionProof
import Langlands.Endoscopy.Classification.TemperedFormsProof
import Langlands.Representation.Unitary.FiniteIndexOccurrence
import Langlands.Representation.Unitary.Twist

/-! # Late unitarity with the component criterion -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Index Langlands.Weil.Local

universe u v w i g r o a e j z b l h

/-- Sum the positive form of the character on the finite coset space and
pull it back by the matrix coefficient map. -/
theorem CharacterQuotient.unitary {G : Type g} [Group G] {U : Subgroup G} [U.FiniteIndex]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hc : CharacterQuotient U ρ) (hi : ρ.IsIrreducible) : IsUnitarizable ρ := by
  obtain ⟨χ, f, hχ, hf, he⟩ := hc
  let R := characterRepresentation χ
  let b : InvariantPositiveForm (Representation.trivial ℂ U ℂ) :=
    { toInnerProductCore := InnerProductSpace.toCore, invariant := fun _ _ _ => rfl }
  have hu : IsUnitarizable (R.coind U.subtype) :=
    ⟨finiteIndexCoinductionPositiveForm U (b.twist χ hχ)⟩
  let F : ρ.IntertwiningMap (R.coind U.subtype) :=
    { toLinearMap :=
        { toFun := fun v => ⟨fun g => f (ρ g v), fun t g => by
            change f (ρ (t.val * g) v) = _
            rw [map_mul, Module.End.mul_apply, he]
            rfl⟩
          map_add' := fun x y => Subtype.ext (funext fun g => by
            change f (ρ g (x + y)) = f (ρ g x) + f (ρ g y)
            rw [map_add, map_add])
          map_smul' := fun a v => Subtype.ext (funext fun g => by
            change f (ρ g (a • v)) = a • f (ρ g v)
            rw [map_smul, map_smul]) }
      isIntertwining' := fun g => LinearMap.ext fun v => Subtype.ext (funext fun k => by
        change f (ρ k (ρ g v)) = f (ρ (k * g) v)
        rw [map_mul, Module.End.mul_apply]) }
  apply hu.of_injective F
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun v hv => eq_zero_of_matrixCoefficient_vanishes ρ hi f hf ?_
  exact fun g => congrArg (fun z : Representation.coindV U.subtype R => z.val g) hv

namespace LocalSystem
variable {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) {C : Comparisons W} {G : Index (Quadratic W)}

theorem of_temperedTests (ψ : G.Param) (ht : L.TemperedTests G ψ) :
    (L.table G.extension).ComponentTemperedMembers (G.key ψ) ∧
      (L.table G.extension).UnitaryMembers (G.key ψ) := by
  let B := L.table G.extension
  let x := G.key ψ
  let H := B.group x
  by_cases ha : H.AbelianIndexTwo
  · have : H.identity.toSubgroup.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by rw [ha.1]; decide)
    have hu : B.UnitaryMembers x := fun k => (ht.1 ha k).unitary
      ((B.packet x).label k).val.exists_eq.choose_spec.1
    exact ⟨(B.componentTemperedMembers_iff_unitaryMembers x ha).mpr hu, hu⟩
  · have ht' := ht.2 ha
    exact ⟨fun k => (H.componentTempered_iff_modCenter ha _).mpr (ht' k),
      fun k => temperedForms.2 H _ (ht' k)⟩

theorem component_unitary_of_induction (below : (L.componentClaims C).Below G) (ψ : G.Param)
    (h : (L.table G.extension).PositiveInduction (L.ops G.extension).linear (G.key ψ)) :
    (L.table G.extension).UnitaryMembers (G.key ψ) := by
  have hsmall {K : Option (Quadratic W)} (y : Key K) (hy : y.G.Smaller G) :
      (L.table K).UnitaryMembers y := by
    obtain ⟨H,rfl,φ⟩ := y
    obtain ⟨-, -, -, -, -, -, -, -, -, hu, -⟩ := below H hy
    exact hu φ
  let B := L.table G.extension
  let T := (L.ops G.extension).linear
  obtain ⟨q, P, hn, hg, d, m, hm, -⟩ := h
  have hu : ∀ c, IsUnitarizable (q.ind T P c) :=
    T.inductionPreservesForms (G.key ψ) q.residual q.t q.gl P hn hg (hsmall q.residual q.smaller)
  intro k
  obtain ⟨n, rfl⟩ := m.surjective k
  rw [hm]
  let c := (B.packet q.residual).toSupport n.1
  exact (hu c).of_injective ((d.splitting c).inc n.2)
    (Function.LeftInverse.injective (g := (d.splitting c).proj n.2) ((d.splitting c).retract n.2))

theorem componentLateSteps_of_sources {p : ℕ} [Fact p.Prime] (C : Comparisons W) (N : ℕ)
    (s : L.ComponentLateSources.{u,v,w,i,g,r,o,a,e,j,z,b,l,h}
      (L.lateComparisons.{u,v,w,i,g,r,o,a,e,j,z,b} C) p N)
    (G : Index (Quadratic W)) (hG : G.degree = N) :
    L.ComponentLateSteps (L.lateComparisons.{u,v,w,i,g,r,o,a,e,j,z,b} C) G := by
  let D := L.lateComparisons.{u,v,w,i,g,r,o,a,e,j,z,b} C
  constructor
  · intro below allG
    exact L.lateInput_of_earlier (C := D) allG (s.earlier G hG below allG)
  intro below allG late ψ
  by_cases ht : G.Tempered ψ
  · exact (L.of_temperedTests ψ (s.tempered G hG below ψ ht)).2
  by_cases hd : (L.table G.extension).DistinctGood (G.key ψ)
  · have hpos := degree_pos_of_not_tempered ht
    obtain ⟨F,hF,he⟩ := late ψ ⟨hpos,ht,hd⟩
    exact F.unitary_members hpos he hF
  have smaller : (L.claims D).SmallerPackets G := by
    intro H hH
    obtain ⟨-, -, -, -, -, -, -, hh, -⟩ := below H hH
    exact hh
  obtain ⟨hr,F,hF⟩ := s.proper G hG below allG ψ ht hd
  have hn := normalizedInductionOfSmaller L D G smaller allG ψ ht hd hr
  exact L.component_unitary_of_induction below ψ
    ((lateSpeh (L.ops G.extension).linear F).2 (G.key ψ) hF hn)

end LocalSystem

theorem componentLate : ComponentLateStatement.{u,v,w,i,g,r,o,a,e,j,z,b,l,h} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ U _ V _ _ ρ hi hc
    exact hc.unitary hi
  · intro W _ _ L G ψ
    exact L.of_temperedTests ψ
  · intro p _ W _ _ L C N D s G hG
    exact L.componentLateSteps_of_sources C N s G hG
  intro p _ F W L C D A s
  have steps : ∀ G, L.ComponentLateSteps D G := fun G =>
    L.componentLateSteps_of_sources C _ (s _) G rfl
  refine ⟨steps, mixedPlane_not_tempered W, mixedPlane_not_coTempered W, ?_⟩
  intro below allG
  have hs := steps (oddSO 2)
  exact hs.2 below allG (hs.1 below allG) (mixedPlane W)

end Langlands.Endoscopy.Classification
