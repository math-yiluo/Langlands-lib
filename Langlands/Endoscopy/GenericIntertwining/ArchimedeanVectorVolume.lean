import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayVectors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactVolume

/-! # Split quotient measures from one or two exhibited basis vectors -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
  WeylLift WeylLift.CompactLabel Module
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R}

namespace RootBases

/-- Exhibit the real length or complex area on the specified subspace in one
chart of the two root groups whose Weyl element is compact. -/
def VectorVolume (B : RootBases S) (r : ℝ≥0) (V : Submodule ℝ 𝔸) (A D : Set G)
    (d : ℝ≥0) : WallSpectrum → Prop
  | ⟨[(_, .real _ c _ _)]⟩ =>
    ∃ ψ : SL2.G ℝ →* G, RootImages ψ A D ∧ ψ sl2Weyl ∈ R.maximalCompact ∧
      ∃ x : ℝ, ψ (sl2Upper x) ∈ B.rayBasisExp V ∧ (c : ℝ) * |x| = (d : ℝ) * r
  | ⟨[(_, .complex _ c _ _)]⟩ =>
    ∃ ψ : SL2.G ℂ →* G, RootImages ψ A D ∧ ψ sl2Weyl ∈ R.maximalCompact ∧
      ∃ x y : ℂ, ψ (sl2Upper x) ∈ B.rayBasisExp V ∧ ψ (sl2Upper y) ∈ B.rayBasisExp V ∧
        x ≠ y ∧ (c : ℝ) * 2 * OppositeImages.unsignedArea x y = (d : ℝ) * (r : ℝ) ^ 2
  | _ => False

namespace VectorVolume

variable {B : RootBases S} {r d c : ℝ≥0} {A D : Set G} {V : Submodule ℝ 𝔸}
  {hc : 0 < c} {m : ℕ+}

private theorem parameter {F : Type*} [RCLike F] {φ ψ : SL2.G F →* G}
    (p : OppositeImages ψ φ) {n : ℕ} {z : Fin n → F}
    (hz : B.rayBasisExp V = Set.range fun i => φ (sl2Upper (z i))) {x : F}
    (hx : ψ (sl2Upper x) ∈ B.rayBasisExp V) : ∃ i, z i = p.upper x := by
  rw [hz] at hx
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,p.injective (hi.trans (p.upper_eq x))⟩

theorem real_iff {a : ℝˣ} {X : RealBlocks} {φ : SL2.G ℝ →* G}
    (e : RootImages φ A D) (hw : φ sl2Weyl ∈ R.maximalCompact) {z : Fin 1 → ℝ}
    (hz : B.rayBasisExp V = Set.range fun i => φ (sl2Upper (z i))) :
    B.VectorVolume r V A D d ⟨[(m, .real a c hc X)]⟩ ↔ (c : ℝ) * |z 0| = (d : ℝ) * r := by
  have := R.t2Space
  constructor
  · rintro ⟨ψ,f,hk,x,hx,ht⟩
    obtain ⟨p⟩ := OppositeImages.of_ranges f.embedding e.embedding
      (f.upper.trans e.upper.symm) (f.lower.trans e.lower.symm).le
    obtain ⟨i,hi⟩ := parameter p hz hx
    rw [Subsingleton.elim i 0] at hi
    rw [hi, p.real_length R.isCompact_maximalCompact e.embedding hk hw, ht]
  · exact fun ht => ⟨φ,e,hw,z 0,hz.symm ▸ Set.mem_range_self (f := fun i => φ (sl2Upper (z i))) 0,ht⟩

private theorem ordered {z : Fin 2 → ℂ} {i j : Fin 2} (h : z i ≠ z j) :
    OppositeImages.unsignedArea (z 0) (z 1) = OppositeImages.unsignedArea (z i) (z j) := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · rfl
  · exact abs_sub_comm _ _
  · exact (h rfl).elim

theorem complex_iff {a : ℂˣ} {X : ComplexBlocks} {φ : SL2.G ℂ →* G}
    (e : RootImages φ A D) (hw : φ sl2Weyl ∈ R.maximalCompact) {z : Fin 2 → ℂ}
    (hinj : Function.Injective z)
    (hz : B.rayBasisExp V = Set.range fun i => φ (sl2Upper (z i))) :
    B.VectorVolume r V A D d ⟨[(m, .complex a c hc X)]⟩ ↔
      (c : ℝ) * 2 * OppositeImages.unsignedArea (z 0) (z 1) = (d : ℝ) * (r : ℝ) ^ 2 := by
  have := R.t2Space
  constructor
  · rintro ⟨ψ,f,hk,x,y,hx,hy,hne,ht⟩
    obtain ⟨p⟩ := OppositeImages.of_ranges f.embedding e.embedding
      (f.upper.trans e.upper.symm) (f.lower.trans e.lower.symm).le
    obtain ⟨i,hi⟩ := parameter p hz hx
    obtain ⟨j,hj⟩ := parameter p hz hy
    have hn : z i ≠ z j := by rw [hi, hj]; exact p.upper.injective.ne hne
    rw [ordered hn, hi, hj, p.complex_area R.isCompact_maximalCompact e.embedding hk hw, ht]
  · intro ht
    refine ⟨φ,e,hw,z 0,z 1,?_,?_,hinj.ne zero_ne_one,ht⟩
    · rw [hz]; exact ⟨0,rfl⟩
    · rw [hz]; exact ⟨1,rfl⟩

end VectorVolume
end RootBases

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

set_option maxHeartbeats 1500000 in
theorem SplitWall.vectorVolume_iff {w : WeylLift P T}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
    {a j : JacquetCell U} {η : Measure w.domain} {L : WallSpectrum} {H : P.splitPart} {q : ℝ≥0}
    (s : SplitWall R χ w σ ω a j η L H q) {B : RootBases S} {r d : ℝ≥0} (hr : r ≠ 0)
    (b : WeylLift S T) (hb : b.rep ∈ R.maximalCompact) (hk : w.rep ∈ R.maximalCompact)
    (hη : η = B.rootVolume r b w) :
    B.VectorVolume r (w.reverseSpace.map (R.ad b.rep⁻¹)) (b.targetUpper w) (b.targetLower w) d L ↔
      q = d := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  cases s with
  | @real P Q w σ ℓ ι _ _ p hw _ _ _ _ _ _ _ c hc _ _ cells η =>
    subst η
    rw [RootBases.VectorVolume.real_iff (p.targetChart_images b cells.minimal hw)
      (SplitRadical.targetChart_compact b hw hb hk)
      (p.rayBasisExp_eq B b cells.minimal hw (finrank_self ℝ)),
      ← NNReal.coe_inj, p.real_scale B b cells.minimal hw c hc hr, div_eq_iff hr']
  | @complex P Q w σ ℓ ι _ _ p hw _ _ _ _ _ _ _ c hc _ _ cells η =>
    subst η
    rw [RootBases.VectorVolume.complex_iff (p.targetChart_images b cells.minimal hw)
      (SplitRadical.targetChart_compact b hw hb hk)
      (p.basisParam_injective B b cells.minimal hw Complex.finrank_real_complex)
      (p.rayBasisExp_eq B b cells.minimal hw Complex.finrank_real_complex),
      ← NNReal.coe_inj, p.complex_scale B b cells.minimal hw c hc hr, div_eq_iff (pow_ne_zero 2 hr')]
    rfl

namespace RootSpectrum

variable {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r d : ℝ≥0}
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {cells : CompactLabel S → JacquetCell U}
  {ω : Dual ℂ σ.Space} {α : Dual ℝ S.splitPart}

theorem RealizedAt.vectorVolume_iff (s : D.RealizedAt q B r σ cells χ ω α) (hr : r ≠ 0) :
    B.VectorVolume r (S.raySpace (-α)) (S.rayExp (-α)) (S.rayExp α) d (D.blocks α) ↔ q α = d := by
  obtain ⟨l,n,ha,he,wall⟩ := s
  obtain ⟨hu,hl⟩ := l.lift.target_rays n.lift ha he
  rw [← l.lift.raySpace_cross_neg n.lift ha he, ← hu, ← hl]
  exact wall.vectorVolume_iff hr n.lift n.compact (ratio_compact l n) rfl

theorem SplitWalls.vectorVolume_iff (s : D.SplitWalls q B r σ cells χ ω) (hr : r ≠ 0)
    (ha : α ∈ S.rootDirections.roots) :
    B.VectorVolume r (S.raySpace (-α)) (S.rayExp (-α)) (S.rayExp α) d (D.blocks α) ↔ q α = d :=
  (s.exists_wall ha).vectorVolume_iff hr

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
