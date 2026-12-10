import Langlands.Representation.RealReductive.LanglandsClassification.MinimalPositiveChamberConjugation
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

/-!
# Compact conjugation of parabolic pairs into a closed minimal chamber

Conjugating the split component and regular vector by a compact element
conjugates the parabolic subalgebra and its normalizer. A prescribed minimal
pair can be used to arrange the position of the conjugate regular vector.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open private adjoint_mem_pSpace from Langlands.Representation.RealReductive.PositiveCartanChamber
open private ambientAdjoint ad_mem_lie map_rootSpace from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

private theorem ad_dagger_fixed (k : R.maximalCompact) {X : 𝔸}
    (hX : X ∈ R.lieAlgebra) (hDagger : R.dagger X = X) :
    R.dagger (R.ad (k : G) X) = R.ad (k : G) X := by
  have hFixed : (⟨X, hX⟩ : R.lieAlgebra) ∈ R.pSpace := R.mem_pSpace.mpr hDagger
  have h := R.mem_pSpace.mp (adjoint_mem_pSpace R k hFixed)
  simpa only [R.coe_adjoint_apply, ← R.ad_apply] using h

private theorem ad_mul_eq_mul_iff (g : G) (X Y : 𝔸) :
    R.ad g X * R.ad g Y = R.ad g Y * R.ad g X ↔ X * Y = Y * X := by
  have h (U V : 𝔸) : R.ad g (U * V) = R.ad g U * R.ad g V := by
    simpa only [R.ad_apply, unitConjugation_apply] using unitConjugation_mul (R.toUnits g) U V
  rw [← h, ← h]
  exact (ambientAdjoint R g).injective.eq_iff

variable (P : ParabolicPair R)

/-- The conjugate split subspace and regular vector for an element of the maximal compact. -/
def compactConjugate (k : R.maximalCompact) : ParabolicPair R where
  splitPart := P.splitPart.map (R.ad (k : G))
  splitPart_le := by
    rintro _ ⟨X, hX, rfl⟩
    exact ad_mem_lie _ (P.splitPart_le hX)
  dagger_eq := by
    rintro _ ⟨X, hX, rfl⟩
    exact ad_dagger_fixed k (P.splitPart_le hX) (P.dagger_eq X hX)
  commute := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    exact (ad_mul_eq_mul_iff (k : G) X Y).mpr (P.commute X hX Y hY)
  mem_splitPart := by
    intro X hX hDagger hCentral
    let X₀ := R.ad (k : G)⁻¹ X
    have hImage : R.ad (k : G) X₀ = X := (ambientAdjoint R (k : G)).right_inv X
    have hX₀ : X₀ ∈ P.splitPart := by
      refine P.mem_splitPart X₀ (ad_mem_lie _ hX) (ad_dagger_fixed k⁻¹ hX hDagger) ?_
      intro Y hY hYComm
      apply (ad_mul_eq_mul_iff (k : G) X₀ Y).mp
      rw [hImage]
      apply hCentral (R.ad (k : G) Y) (ad_mem_lie _ hY)
      rintro _ ⟨H, hH, rfl⟩
      exact (ad_mul_eq_mul_iff (k : G) H Y).mpr (hYComm H hH)
    exact ⟨X₀, hX₀, hImage⟩
  regular := R.ad (k : G) P.regular
  regular_mem := Submodule.mem_map_of_mem P.regular_mem
  regular_spec := by
    rintro Y hY hReg _ ⟨H, hH, rfl⟩
    let Y₀ := R.ad (k : G)⁻¹ Y
    have hImage : R.ad (k : G) Y₀ = Y := (ambientAdjoint R (k : G)).right_inv Y
    have hReg₀ : P.regular * Y₀ = Y₀ * P.regular :=
      (ad_mul_eq_mul_iff (k : G) P.regular Y₀).mp (by rwa [hImage])
    have hComm := (ad_mul_eq_mul_iff (R := R) (k : G) H Y₀).mpr
      (P.regular_spec Y₀ (ad_mem_lie _ hY) hReg₀ H hH)
    simpa only [hImage] using hComm

private theorem parabolicSubalgebra_compactConjugate (k : R.maximalCompact) :
    (P.compactConjugate k).parabolicSubalgebra = P.parabolicSubalgebra.map (R.ad (k : G)) := by
  let Q := P.compactConjugate k
  let e := (P.conjugateSplitEquiv (P' := Q) (g := (k : G)) rfl).symm.dualMap
  have hRoot (α : Module.Dual ℝ P.splitPart) :
      (P.rootSpace α).map (R.ad (k : G)) = Q.rootSpace (e α) := map_rootSpace rfl α
  have hPos (α : Module.Dual ℝ P.splitPart) : e α ∈ Q.positiveRoots ↔ α ∈ P.positiveRoots := by
    have hEval : e α Q.regularElement = α P.regularElement := by
      have h := (P.conjugateSplitEquiv (P' := Q) (g := (k : G)) rfl).symm_apply_apply P.regularElement
      exact congrArg α h
    have hInj : Function.Injective (Submodule.map (R.ad (k : G))) :=
      Submodule.map_injective_of_injective (ambientAdjoint R (k : G)).injective
    have hBot : Q.rootSpace (e α) = ⊥ ↔ P.rootSpace α = ⊥ := by
      rw [← hRoot]
      simpa only [Submodule.map_bot] using hInj.eq_iff (a := P.rootSpace α) (b := ⊥)
    change (e α ≠ 0 ∧ Q.rootSpace (e α) ≠ ⊥) ∧ 0 < e α Q.regularElement ↔
      (α ≠ 0 ∧ P.rootSpace α ≠ ⊥) ∧ 0 < α P.regularElement
    simp only [hEval, not_congr hBot, e.map_ne_zero_iff]
  have hZero : (P.rootSpace 0).map (R.ad (k : G)) = Q.rootSpace 0 := by
    rw [hRoot, map_zero]
  have hNil : P.nilradical.map (R.ad (k : G)) = Q.nilradical := by
    rw [nilradical, Submodule.map_iSup]
    simp only [Submodule.map_iSup, hRoot]
    refine le_antisymm (iSup₂_le fun α hα => ?_) (iSup₂_le fun β hβ => ?_)
    · exact le_iSup₂ (f := fun β (_ : β ∈ Q.positiveRoots) => Q.rootSpace β) (e α) ((hPos α).mpr hα)
    · obtain ⟨α, rfl⟩ := e.surjective β
      exact le_iSup₂ (f := fun α (_ : α ∈ P.positiveRoots) => Q.rootSpace (e α)) α ((hPos α).mp hβ)
  change Q.parabolicSubalgebra = P.parabolicSubalgebra.map (R.ad (k : G))
  rw [parabolicSubalgebra, parabolicSubalgebra, Submodule.map_sup, hZero, hNil]

theorem parabolicSubgroup_compactConjugate (k : R.maximalCompact) :
    (P.compactConjugate k).parabolicSubgroup =
      P.parabolicSubgroup.map (MulAut.conj (k : G)).toMonoidHom := by
  ext y
  obtain ⟨g, rfl⟩ := (MulAut.conj (k : G)).surjective y
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, mem_parabolicSubgroup, mem_parabolicSubgroup,
    P.parabolicSubalgebra_compactConjugate, ← Submodule.map_comp]
  have hComp : (R.ad (MulAut.conj (k : G) g)).comp (R.ad (k : G)) =
      (R.ad (k : G)).comp (R.ad g) := by
    ext X
    simp only [LinearMap.comp_apply, ← R.ad_mul, MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]
  rw [hComp, Submodule.map_comp]
  exact (Submodule.map_injective_of_injective (ambientAdjoint R (k : G)).injective).eq_iff

end ParabolicPair

/-- The compact conjugate of a parabolic pair can be chosen with its split subspace in the
prescribed minimal split subspace and its regular vector in the closed positive chamber. -/
def ParabolicClosedChamberConjugationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P P₀ : ParabolicPair R), P₀.IsMinimal →
    ∃ k : R.maximalCompact,
      (P.compactConjugate k).splitPart ≤ P₀.splitPart ∧
      ∃ H : P₀.splitPart, (P.compactConjugate k).regular = (H : 𝔸) ∧
        ∀ α ∈ P₀.positiveRoots, 0 ≤ α H

theorem parabolicClosedChamberConjugation : ParabolicClosedChamberConjugationStatement R := by
  intro P P₀ hMinimal
  let X : R.lieAlgebra := ⟨P.regular, P.splitPart_le P.regular_mem⟩
  obtain ⟨k, H, hH, hSigns⟩ :=
    minimalPositiveChamberConjugation P₀ hMinimal X (P.dagger_eq P.regular P.regular_mem)
  let Q := P.compactConjugate k
  have hReg : Q.regular = (H : 𝔸) := hH
  refine ⟨k, ?_, H, hReg, hSigns⟩
  intro Y hY
  refine hMinimal Y (Q.splitPart_le hY) (Q.dagger_eq Y hY) (fun Z hZ => ?_)
  exact (Q.regular_spec Z (P₀.splitPart_le hZ)
    (hReg.symm ▸ P₀.commute H H.property Z hZ) Y hY).symm

end Langlands.RealReductive
