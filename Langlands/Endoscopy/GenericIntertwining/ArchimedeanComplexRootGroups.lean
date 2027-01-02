import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAbsolutePlanes
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayCharts
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPhaseImages
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitRays

/-! # Complex root planes from positive matrix root groups -/
noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup
open ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar
open SmoothModel SmoothModel.Wall SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical Pointwise

universe v

variable {n : ℕ} {κ : Kind} {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) ℂ)]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) ℂ) G}
  {S : ParabolicPair R} {L : Levi κ n} {F : Frame κ n ℂ G}

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- The positive diagonal is read in the original matrix coordinates. -/
theorem SplitMatrices.torus_exp (m : SplitMatrices L S) {α : Lattice n} (ha : α ∈ L.splitCenter)
    (t : ℝ) : (R.toUnits (S.splitPartExp (t • m.eval α) : G)).val =
      torus κ ℂ α (splitScale ℂ t) := by
  rw [S.coe_splitPartExp, R.coe_toUnits_exp]
  change NormedSpace.exp (t • (m.eval α).val) = _
  rw [m.coe_eval ha, splitMatrix, ← Matrix.diagonal_smul, Matrix.exp_diagonal, torus]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, Complex.real_smul]
  change Complex.exp ((t : ℂ) * ((↑(exponent κ α i) : ℝ) : ℂ)) =
    (Real.exp t : ℂ) ^ exponent κ α i
  rw [Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul, Complex.ofReal_exp]

namespace RootModel

/-- The rank one parameters for the positive absolute coroots in the
original complex matrix realization. -/
def ComplexRootGroups (J : RootModel L S) : Prop :=
  ∀ α ∈ positive κ n, ∃ ι : SL2.G ℂ →ₜ* G,
    RootImages ι.toMonoidHom (S.rayExp (J.absoluteRay α)) (S.rayExp (-J.absoluteRay α)) ∧
    (∀ k : SL2.G ℂ, k.valᴴ * k.val = 1 → ι k ∈ R.maximalCompact) ∧
    ∀ z : ℂˣ, (R.toUnits (ι (sl2Diag z))).val = torus κ ℂ α z

variable {J : RootModel L S} (q : J.ComplexRootGroups) (hL : L.Standard)
  (h : L.splitCenter = ⊤) (hs : SplitShape L S) (hd : EvenEntries L R)

private theorem compact_weyl {ι : SL2.G ℂ →ₜ* G}
    (hk : ∀ k : SL2.G ℂ, k.valᴴ * k.val = 1 → ι k ∈ R.maximalCompact) :
    ι sl2Weyl ∈ R.maximalCompact := by
  apply hk
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Weyl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

omit [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) ℂ)] in
private theorem torus_neg (α : Lattice n) (z : ℂˣ) :
    torus κ ℂ α z⁻¹ = torus κ ℂ (-α) z := by
  have he (i : Coord κ n) : exponent κ (-α) i = -exponent κ α i := by
    unfold exponent
    split_ifs <;> simp
  unfold torus
  congr 1
  funext i
  rw [he, zpow_neg, Units.val_inv_eq_inv_val, inv_zpow]

include q hL in
theorem ComplexRootGroups.signed {α : Lattice n} (ha : α ∈ positive κ n ∪ -positive κ n) :
    ∃ ι : SL2.G ℂ →ₜ* G,
      RootImages ι.toMonoidHom (S.rayExp (J.absoluteRay α)) (S.rayExp (-J.absoluteRay α)) ∧
      (∀ k : SL2.G ℂ, k.valᴴ * k.val = 1 → ι k ∈ R.maximalCompact) ∧
      ∀ z : ℂˣ, (R.toUnits (ι (sl2Diag z))).val = torus κ ℂ α z := by
  rcases Finset.mem_union.mp ha with hp | hn
  · exact q α hp
  obtain ⟨β, hb, rfl⟩ := Finset.mem_neg.mp hn
  obtain ⟨ι, hm, hk, he⟩ := q β hb
  have hw := compact_weyl hk
  refine ⟨RayChart.conjugate (ι sl2Weyl) ι, ?_, fun k h₁ => ?_, fun z => ?_⟩
  · rw [J.absoluteRay_neg hL, neg_neg]
    exact hm.turn_images
  · exact R.maximalCompact.mul_mem (R.maximalCompact.mul_mem hw (hk k h₁))
      (R.maximalCompact.inv_mem hw)
  · change (R.toUnits (RootImages.turn ι.toMonoidHom (sl2Diag z))).val = _
    rw [RootImages.turn_diag]
    exact (he z⁻¹).trans (torus_neg β z)

include h in
private theorem diagonal {α : Lattice n} {ι : SL2.G ℂ →ₜ* G}
    (he : ∀ z : ℂˣ, (R.toUnits (ι (sl2Diag z))).val = torus κ ℂ α z) (t : ℝ) :
    ι (sl2Diag (splitScale ℂ t)) = S.splitPartExp (t • J.matrices.eval α) := by
  apply R.toUnits_injective
  apply Units.ext
  rw [he, J.matrices.torus_exp (α := α) (by rw [h]; trivial)]

include q hL h hs hd in
theorem ComplexRootGroups.charts : RootBases.ComplexRayCharts S := by
  intro δ hδ
  obtain ⟨α, ha, _, rfl⟩ := J.positive_direction hL hs hd hδ
  obtain ⟨ι, hm, hk, he⟩ := q α ha
  exact ⟨ι.toMonoidHom, J.matrices.eval α, hm, compact_weyl hk, diagonal (J := J) h he⟩

include q hL h hs hd in
theorem ComplexRootGroups.exists_planes (hf : ∀ g, F.read g = (R.toUnits g).val) :
    ∃ B : RootBases S, B.CartanPaired ∧ J.ComplexPlanes F B := by
  obtain ⟨B, hc, hb⟩ := (q.charts hL h hs hd).exists_bases
  refine ⟨B, hc, fun α ha => ?_⟩
  obtain ⟨ι, hm, hk, he⟩ := q.signed hL ha
  have hr : J.absoluteRay α ∈ S.rootDirections.roots := ⟨_, (J.absoluteRoot hL h ha).1, rfl⟩
  obtain ⟨h₁, h₂⟩ := hb.both hr hm (compact_weyl hk)
  exact ⟨ι, hk, diagonal (J := J) h he, h₁, h₂, fun z _ => (hf _).trans (he z)⟩

end RootModel
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
