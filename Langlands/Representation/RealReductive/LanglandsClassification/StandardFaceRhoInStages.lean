import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicCoinvariantsInStages
import Langlands.Representation.RealReductive.ParabolicNilradicalTrace

/-! # The half-sum of roots in standard position -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

/-- Inclusion of the minimal split algebra in the Levi algebra of a standard face. -/
def StandardFace.splitToLevi (hFace : P₀.StandardFace P) :
    P₀.splitPart →ₗ[ℝ] P.leviLieSubalgebra :=
  Submodule.inclusion fun H hH =>
    P.mem_leviLie.mpr ⟨P₀.splitPart_le hH, fun K hK =>
      P₀.commute H hH K (hFace.splitPart_le hK)⟩

/-- Split projection to the split algebra of the larger parabolic. -/
def StandardFace.splitProjection (hFace : P₀.StandardFace P) :
    P₀.splitPart →ₗ[ℝ] P.splitPart :=
  P.leviSplitProjection.comp hFace.splitToLevi

@[simp] theorem StandardFace.splitProjection_inclusion (hFace : P₀.StandardFace P)
    (H : P.splitPart) : hFace.splitProjection (hFace.inclusion H) = H := by
  apply Subtype.ext
  change P.splitProj (H : 𝔸) = H
  exact P.splitProj_of_mem H.prop

private theorem StandardFace.disjoint_nilradical_zeroLevi (hFace : P₀.StandardFace P)
    (hMin : P₀.IsMinimal) :
    Disjoint P.nilradical (P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le).nilradical := by
  let D := adOp (P.regular : 𝔸)
  let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
  apply ((Module.End.eigenspaces_iSupIndep D) 0).symm.mono
  · rw [P.nilradical_eq_positiveLieAdEigenspaces_of_openChamber
      (H := P.regularElement) (fun _ hα => hα.2)]
    exact iSup₂_le fun μ hμ => inf_le_right.trans
      (le_iSup₂ (f := fun t (_ : t ≠ 0) => D.eigenspace t) μ hμ.ne')
  · intro Z hZ
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    have hZlie : Z ∈ P.zeroLevi.lieAlgebra := by
      rw [L.nilradical_eq_lieAlgebra_inf_contractionSpace] at hZ
      exact hZ.1
    have hc := (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hZlie).1.2
    exact sub_eq_zero.mpr (hc P.regular P.regular_mem).eq.symm

private theorem adOp_preserves_nilradical (Q : ParabolicPair R) (X : Q.leviLieSubalgebra) :
    Set.MapsTo (adOp (X : 𝔸)) Q.nilradical Q.nilradical := by
  have hX := Q.mem_leviLie.mp X.prop
  have hZero : (X : 𝔸) ∈ Q.rootSpace 0 := by
    refine Q.mem_rootSpace.mpr ⟨hX.1, fun H => ?_⟩
    rw [LinearMap.zero_apply, zero_smul, sub_eq_zero]
    exact (hX.2 H H.prop).eq.symm
  intro Y hY
  apply Q.apply_mem_nilradical_of_rootSpace (adOp (X : 𝔸)) _ hY
  intro α hα Z hZ
  apply (le_iSup₂ (f := fun β (_ : β ∈ Q.positiveRoots) => Q.rootSpace β) α hα)
  simpa only [adOp_apply, zero_add] using Q.lie_mem_rootSpace hZero hZ

/-- The half-sum on the minimal split algebra splits into the contributions of
the larger parabolic and of the minimal parabolic in its zero Levi. -/
def StandardFace.RhoInStagesStatement (hFace : P₀.StandardFace P) : Prop :=
  ∀ (hMin : P₀.IsMinimal) (H : P₀.splitPart),
    let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
    P₀.rho H = P.rho (hFace.splitProjection H) +
      L.rho (P₀.zeroLeviSplitProjection P hMin hFace.splitPart_le H)

set_option maxHeartbeats 600000 in
theorem StandardFace.rhoInStages (hFace : P₀.StandardFace P) : hFace.RhoInStagesStatement := by
  intro hMin H L
  classical
  let T := P₀.zeroLeviSplitProjection P hMin hFace.splitPart_le H
  let D := adOp (H : 𝔸)
  let D' := adOp (T : 𝔸)
  have hP : Set.MapsTo D P.nilradical P.nilradical :=
    adOp_preserves_nilradical P (hFace.splitToLevi H)
  have hL' : Set.MapsTo D' L.nilradical L.nilradical :=
    adOp_preserves_nilradical L (L.splitLeviInclusion T)
  have hEq {Z : 𝔸} (hZ : Z ∈ L.nilradical) : D Z = D' Z := by
    have hZlie : Z ∈ P.zeroLevi.lieAlgebra := by
      rw [L.nilradical_eq_lieAlgebra_inf_contractionSpace] at hZ
      exact hZ.1
    have hc := (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hZlie).1.2
    have he := (hc _ (P.splitProj_mem H)).eq
    change (H : 𝔸) * Z - Z * H = ((H : 𝔸) - P.splitProj H) * Z - Z * (H - P.splitProj H)
    rw [sub_mul, mul_sub, he]
    abel
  have hL : Set.MapsTo D L.nilradical L.nilradical := fun Z hZ =>
    hEq hZ ▸ hL' hZ
  have hD₀ : Set.MapsTo D P₀.nilradical P₀.nilradical :=
    adOp_preserves_nilradical P₀ (P₀.splitLeviInclusion H)
  let N (b : Bool) : Submodule ℝ 𝔸 := bif b then P.nilradical else L.nilradical
  have hBool : true ≠ false := by decide
  have hIndep : iSupIndep N := by
    apply (iSupIndep_pair hBool (fun b => by cases b <;> simp)).mpr
    exact hFace.disjoint_nilradical_zeroLevi hMin
  have hPres (b : Bool) : Set.MapsTo D (N b) (N b) := by
    cases b
    · exact hL
    · exact hP
  have hSum : P₀.nilradical = ⨆ b ∈ (Finset.univ : Finset Bool), N b := by
    simp only [Finset.mem_univ, iSup_pos, iSup_bool_eq]
    exact (hFace.nilradical_sup_zeroLevi hMin).symm
  have hTrace := LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup Finset.univ
    (hIndep.comp Subtype.val_injective) hPres P₀.nilradical hSum hD₀
  have hDL : D.restrict hL = D'.restrict hL' :=
    LinearMap.ext fun Z => Subtype.ext (hEq Z.prop)
  have hTrace' : P₀.leviNilradicalTrace (P₀.splitLeviInclusion H) =
      P.leviNilradicalTrace (hFace.splitToLevi H) +
        L.leviNilradicalTrace (L.splitLeviInclusion T) := by
    change LinearMap.trace ℝ _ (D.restrict hD₀) =
      LinearMap.trace ℝ _ (D.restrict hP) + LinearMap.trace ℝ _ (D'.restrict hL')
    rw [hTrace, Fintype.univ_bool, Finset.sum_pair hBool]
    change LinearMap.trace ℝ _ (D.restrict hP) + LinearMap.trace ℝ _ (D.restrict hL) = _
    rw [hDL]
  rw [P₀.leviNilradicalTrace_eq, P.leviNilradicalTrace_eq, L.leviNilradicalTrace_eq] at hTrace'
  have hRetract (Q : ParabolicPair R) (A : Q.splitPart) :
      Q.leviSplitProjection (Q.splitLeviInclusion A) = A :=
    Subtype.ext (Q.splitProj_of_mem A.prop)
  have hRetractL : L.leviSplitProjection (L.splitLeviInclusion T) = T :=
    Subtype.ext (L.splitProj_of_mem T.prop)
  rw [hRetract P₀ H, hRetractL] at hTrace'
  change P₀.rho H = P.rho (P.leviSplitProjection (hFace.splitToLevi H)) + L.rho T
  linarith only [hTrace']

end Langlands.RealReductive.ParabolicPair
