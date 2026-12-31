import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRefinedChamber

/-! # Whittaker positions in the complete real and complex linear galleries -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel Module

namespace SmoothModel.LinearDirections

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {n : ℕ} {S V : ParabolicPair R} (T : LinearDirections S n) {U : Subgroup G}
  {χ : U →* ℂˣ} {a : ℝˣ} {g : G}

/-- A simple step on another realization of the same chamber, with exactly the
same representative in the ambient group. -/
def RefinedStep (T : LinearDirections S n) (χ : U →* ℂˣ) (a : ℝˣ) (g : G) (i j : Fin n) : Prop :=
  ∃ (V : ParabolicPair R) (e : WeylLift S V) (w : WeylLift V V), e.rep = 1 ∧
    (∀ α : Dual ℝ S.splitPart, S.IsRoot α → (0 < α (e.split V.regularElement) ↔ 0 < α S.regularElement)) ∧
    w.rep = (T.lift (Equiv.swap i j)).rep ∧ RootPosition R χ a w g g

private theorem relabel (e : WeylLift S V) (he : e.rep = 1)
    (hp : ∀ α : Dual ℝ S.splitPart, S.IsRoot α → (0 < α (e.split V.regularElement) ↔ 0 < α S.regularElement))
    (p : Equiv.Perm (Fin n)) : ∃ b : WeylLift S V,
      b.rep = (T.lift p).rep ∧ b.positiveDirections = (T.lift p).positiveDirections := by
  let b := (T.lift p).inverseLift.ratio e
  refine ⟨b,?_,?_⟩
  · change e.rep * (T.lift p).rep⁻¹⁻¹ = _
    rw [he,inv_inv,one_mul]
  ext α
  by_cases hr : α ∈ S.rootDirections.roots
  · obtain ⟨β,hβ,rfl⟩ := hr
    rw [b.mem_positiveDirections hβ,(T.lift p).mem_positiveDirections hβ]
    exact hp _ ((T.lift p).inverseLift.isRoot_split hβ)
  · exact iff_of_false (fun h => hr (b.directions_chamber.subset h))
      (fun h => hr ((T.lift p).directions_chamber.subset h))

theorem positions_of_refined (h : GenericPosition S.oppositePair χ g)
    (pin : ∀ k l : Fin n, k.val + 1 = l.val → T.RefinedStep χ a g k l) :
    ChamberPositions S χ a (T.representatives g) where
  base := by
    rw [← T.at_one,T.representatives_apply,T.one,mul_one]
    exact h
  steps X Y α hb ha _ he := by
    obtain ⟨p,hp⟩ := T.exists_lift (chamber X)
    rw [hp] at ha he
    obtain ⟨k,l,hkl,hasc,hq⟩ := T.cross_eq hb ha ((labeling S).chamber _) he
    obtain ⟨V,e,w,he1,hs,hw,hr⟩ := pin k l hkl
    let q := Equiv.swap k l * p
    obtain ⟨b,hb',eb⟩ := T.relabel e he1 hs p
    obtain ⟨c,hc',ec⟩ := T.relabel e he1 hs q
    let r : CompactLabel S := ⟨V,b,by rw [hb']; exact T.compact p⟩
    let s : CompactLabel S := ⟨V,c,by rw [hc']; exact T.compact q⟩
    refine ⟨r,s,hp.trans eb.symm,hq.trans ec.symm,?_⟩
    have ratio_eq : b.ratio c = w := by
      apply eq_of_rep
      change c.rep * b.rep⁻¹ = w.rep
      rw [hb',hc',hw,T.ascent p k l hkl hasc,mul_inv_cancel_right]
    have long_eq (v : Equiv.Perm (Fin n)) (z : CompactLabel S) (hz : z.lift.rep = (T.lift v).rep)
        (ez : z.lift.positiveDirections = (T.lift v).positiveDirections) :
        longAt (T.representatives g) z = g := by
      have hz' : (labeling S).pos z = (labeling S).pos (T.label v) := ez
      rw [longAt,hz',hz,T.representatives_apply,mul_inv_cancel_right]
    rw [long_eq p r hb' eb,long_eq q s hc' ec]
    change RootPosition R χ a (b.ratio c) g g
    rwa [ratio_eq]

end SmoothModel.LinearDirections

namespace ClassicalForm
open LinearSL2 Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors

theorem glReal_positions (n : ℕ) (a : ℝˣ) :
    ChamberPositions (glRealComplete n).pair ((glRealComplete n).lowerCharacter (realScaledCharacter a)) a
      ((glRealDirections n).representatives 1) := by
  apply (glRealDirections n).positions_of_refined
  · exact (glRealComplete n).generic_lowerCharacter _ rfl (ArchimedeanGLFactor.mem_glLie _ rfl)
  intro i j hij
  have h : i ≠ j := by omega
  let P := glRealFlag (merge i j)
  let Q := innerFlag h P rfl rfl
  exact ⟨_,refineLift h P Q (glRealComplete n),(LinearSL2.reflection h P rfl Q).ambient,rfl,
    refineLift_positive h P Q (glRealComplete n) rfl hij,reflection_rep h P rfl Q hij,
    real_position h hij a P rfl rfl Q (glRealComplete n)⟩

theorem glComplex_positions (n : ℕ) (a : ℝˣ) :
    ChamberPositions (glComplexComplete n).pair
      ((glComplexComplete n).lowerCharacter (complexScaledCharacter (realToComplex a))) a
      ((glComplexDirections n).representatives 1) := by
  apply (glComplexDirections n).positions_of_refined
  · exact (glComplexComplete n).generic_lowerCharacter _ rfl (ArchimedeanGLFactor.mem_glLie _ rfl)
  intro i j hij
  have h : i ≠ j := by omega
  let P := glComplexFlag (merge i j)
  let Q := innerFlag h P rfl rfl
  exact ⟨_,refineLift h P Q (glComplexComplete n),(LinearSL2.reflection h P rfl Q).ambient,rfl,
    refineLift_positive h P Q (glComplexComplete n) rfl hij,reflection_rep h P rfl Q hij,
    complex_position h hij a P rfl rfl Q (glComplexComplete n)⟩

end ClassicalForm
end Langlands.Endoscopy.GenericIntertwining
