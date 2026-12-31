import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCenteredTwist

/-! # Spectral translation of centered complex adjoint factors -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive ClassicalTits ClassicalWeight LiftScalar ArchimedeanFactors
open Langlands.LocalFactor.Archimedean
open scoped _root_.Matrix Classical NNReal Pointwise

namespace ArchimedeanFactors

variable (s : ℂ) (d : ComplexCharacterData)

theorem normShift_inverse :
    (Langlands.Archimedean.ComplexBlock.twist s d).inverse = Langlands.Archimedean.ComplexBlock.twist (-s) d.inverse := by
  have h : ((Langlands.Archimedean.ComplexBlock.twist s d).inverse).exponent = (Langlands.Archimedean.ComplexBlock.twist (-s) d.inverse).exponent := by
    change -(d.exponent + s) = -d.exponent + -s
    abel
  have k : ((Langlands.Archimedean.ComplexBlock.twist s d).inverse).weight = (Langlands.Archimedean.ComplexBlock.twist (-s) d.inverse).weight := rfl
  have extData (x y : ComplexCharacterData) (he : x.exponent = y.exponent)
      (hw : x.weight = y.weight) : x = y := by
    have hc : x.character = y.character := by
      ext z
      rw [x.character_eq, y.character_eq, he, hw]
    cases x
    cases y
    congr
  exact extData _ _ h k

theorem normShift_denominator (z : ℂ) :
    (Langlands.Archimedean.ComplexBlock.twist s d).lFactor.denominator z = d.lFactor.denominator (z + s) := by
  change gammaComplex.denominator (z + ((d.exponent + s) + (d.weight.natAbs : ℂ) / 2)) =
    gammaComplex.denominator (z + s + (d.exponent + (d.weight.natAbs : ℂ) / 2))
  congr 1
  abel

variable (a : ℂˣ) (m : ℝ≥0) (hm : 0 < m)

theorem normShift_epsilon (z : ℂ) :
    (Langlands.Archimedean.ComplexBlock.twist s d).epsilon a m hm z = d.epsilon a m hm (z + s) := by
  apply Units.ext
  rw [ComplexCharacterData.coe_epsilon, ComplexCharacterData.coe_epsilon,
    (Langlands.Archimedean.ComplexBlock.twist s d).character_eq, d.character_eq]
  have ha := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.ne_zero)
  rw [show (Langlands.Archimedean.ComplexBlock.twist s d).weight = d.weight from rfl,
    show (Langlands.Archimedean.ComplexBlock.twist s d).exponent = d.exponent + s from rfl]
  simp only [mul_assoc, ← Complex.cpow_add _ _ ha]
  rw [show 2 * (d.exponent + s) + 2 * (z - 1) =
    2 * d.exponent + 2 * (z + s - 1) by ring]

namespace ComplexBlocks

variable {X Y : ComplexBlocks} {s : ℂ}
  (h : X.blocks.Perm (Y.blocks.map (Langlands.Archimedean.ComplexBlock.twist s)))

include h in
theorem dual_perm_shift : X.dual.blocks.Perm (Y.dual.blocks.map (Langlands.Archimedean.ComplexBlock.twist (-s))) := by
  simpa only [dual, List.map_map, Function.comp_def, normShift_inverse] using
    h.map ComplexCharacterData.inverse

include h in
theorem inverseArthur_shift (z : ℂ) :
    (X.grade a m hm).inverseArthur z = (Y.grade a m hm).inverseArthur (z + s) := by
  have hL (w : ℂ) : (complexLFactor X.blocks).denominator w =
      (complexLFactor Y.blocks).denominator (w + s) := by
    rw [complexLFactor_perm h, denominator_complexLFactor, denominator_complexLFactor]
    simp only [List.map_map, Function.comp_def, normShift_denominator]
  have he : complexEpsilon X.blocks a m hm z = complexEpsilon Y.blocks a m hm (z + s) := by
    rw [complexEpsilon_perm a m hm z h]
    simp only [complexEpsilon, List.map_map, Function.comp_def, normShift_epsilon]
  simp only [GradedFactor.inverseArthur, grade, factor, he, hL, add_assoc]

end ComplexBlocks

/-- Translation of the inverse Arthur factor of a wall block in both orientations. -/
structure WallBlock.Translates (b b₀ : WallBlock) (s : ℂ) : Prop where
  pos : ∀ z, b.grade.inverseArthur z = b₀.grade.inverseArthur (z + s)
  neg : ∀ z, b.dual.grade.inverseArthur z = b₀.dual.grade.inverseArthur (z + -s)

theorem WallBlock.Translates.complex {X Y : ComplexBlocks} {s : ℂ}
    (h : X.blocks.Perm (Y.blocks.map (Langlands.Archimedean.ComplexBlock.twist s))) :
    (WallBlock.complex a m hm X).Translates (.complex a m hm Y) s :=
  ⟨ComplexBlocks.inverseArthur_shift a m hm h,
    ComplexBlocks.inverseArthur_shift a m hm (ComplexBlocks.dual_perm_shift h)⟩

end ArchimedeanFactors

namespace ArchimedeanClassical

open SmoothModel SmoothModel.WeylLift RelativeGrading ComplexClassical ClassicalAdjoint

variable {n : ℕ}

section Products

variable {D : Path (Weight n)} {B B₀ : Weight n → WallBlock} {s₀ : Weight n →+ ℂ}
  (h : ∀ β ∈ D.P₁, (B β).Translates (B₀ β) (s₀ β)) (s : Weight n →+ ℂ)

include h in
theorem signedPinned_translate {β : Weight n} (hβ : β ∈ D.support) :
    signedPinned D B s β = signedPinned D B₀ (s + s₀) β := by
  by_cases hp : β ∈ D.P₁
  · simp only [signedPinned, ite_eq_left hp, AddMonoidHom.add_apply, (h β hp).pos]
  · have hn := Finset.mem_neg'.mp ((Finset.mem_union.mp hβ).resolve_left hp)
    simp only [signedPinned, ite_eq_right hp, AddMonoidHom.add_apply, (h (-β) hn).neg,
      map_neg, neg_neg]

include h in
theorem spectralProduct_translate (lam : Lattice n → ℂˣ) (I : Finset (Lattice n))
    {J : Finset (Weight n)} (hJ : J ⊆ D.support) :
    spectralProduct D lam B I J s = spectralProduct D lam B₀ I J (s + s₀) := by
  unfold spectralProduct
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun _ hβ => signedPinned_translate h s (hJ hβ))

end Products

namespace PinnedPath

variable {κ : Kind} {C C' C'' : Levi κ n} {p q : Signed n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) ℂ)]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) ℂ) G}
  {P Q U : ParabolicPair R} {E : Type*} [RCLike E] {F : Frame κ n E G}
  {a : WeylLift P Q} {b : WeylLift Q U} {w : WeylLift P U}
  (Z : PinnedPath C C' C'' p q F a b w)

theorem shift_add (e : ℝˣ) (μ ν : P.ComplexDual) :
    Z.shift e (μ + ν) = Z.shift e μ + Z.shift e ν := by
  ext β
  exact map_add ((Z.root.spans Z.shape).shiftMap e β) μ ν

variable (d : Fin n → ComplexCharacterData) (H : Paths C C' C'' p q) (ht : Twist.split.Fits C)
  (hu : IsUnitary (dataCharacter d)) (hu₀ : IsUnitary (dataCharacter (Z.centeredData d)))
  (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "W" => complexBlocks H.P Z.hL (le_of_eq H.weights.first) ht
  (torusAdjoint C (dataCharacter d)) (torusAdjoint_bounded C hu) u m hm
local notation "W₀" => complexBlocks H.P Z.hL (le_of_eq H.weights.first) ht
  (torusAdjoint C (dataCharacter (Z.centeredData d))) (torusAdjoint_bounded C hu₀) u m hm

theorem centered_translate {β : Weight n} (hβ : β ∈ H.P.P₁) :
    (W β).Translates (W₀ β) (Z.shift complexDegree (torusExponent P d) β) :=
  WallBlock.Translates.complex u m hm (Z.centered_blocks d H ht hu hu₀ hβ)

theorem centered_spectralProduct (I : Finset (Lattice n)) {J : Finset (Weight n)}
    (hJ : J ⊆ H.P.support) (ν : P.ComplexDual) :
    spectralProduct H.P (fun _ => 1) W I J (Z.shift complexDegree ν) =
      spectralProduct H.P (fun _ => 1) W₀ I J (Z.shift complexDegree (ν + torusExponent P d)) := by
  rw [Z.shift_add]
  exact spectralProduct_translate (fun _ hβ => Z.centered_translate d H ht hu hu₀ u m hm hβ)
    _ _ _ hJ

end PinnedPath
end ArchimedeanClassical
end Langlands.Endoscopy.GenericIntertwining
