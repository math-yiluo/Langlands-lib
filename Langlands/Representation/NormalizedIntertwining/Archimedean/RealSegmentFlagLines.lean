import Langlands.Representation.NormalizedIntertwining.Archimedean.RealFlagCoefficient

/-! # Integral compact powers for the real segment flags -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.GroupScheme.GeneralLinear Langlands.Automorphic Langlands.Automorphic.ComplexPlaceParameter
open Langlands.LocalFactor.Archimedean VoganThetaParabolic
open private twice_discreteParameter_int from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealLatticeUpperSingleton
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {n : ℕ} (B : BlockShape n) (c : Fin B.length → ℂ) (z : Fin B.length → ℤ)
  (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ) (e : Fin n → ℤ)
local notation "E" => glRealPairedLieMatrix σ hσ

/-- The upper parabolic and the coefficient line, with both scalar actions specified. -/
def RealFlagLine : Prop :=
  ∃ (Q : VoganThetaParabolic (glReal n)) (D : ModuleRep.{0,0,0} Q.parabolicPair),
    (∀ X, X ∈ Q.lie ↔ (E X).BlockTriangular (OrderDual.toDual ∘ e)) ∧
    (∀ X : Q.lie, E (Q.levi.complexInclusion (Q.projection X)) = blockDiagonalPart ℂ e (E X.val)) ∧
    Nonempty (D.Space ≃ₗ[ℂ] ℂ) ∧
    (∀ k v, D.groupAction k v = realFlagDet B z σ hσ (Q.levi.compactInclusion k) • v) ∧
    (∀ X v, D.lieAction X v = realFlagTrace B c σ hσ X.val • v)

private theorem of_grades (w : Fin B.length → ℤ) (hw : Function.Injective w)
    (hrev : ∀ a, w a.rev = -w a) (hg : ∀ i, e i = w (blockIndex B i))
    (he : ∀ i, e (σ i) = -e i) (hz : ∀ a, c a.rev - z a.rev = c a - z a) :
    RealFlagLine B c z σ hσ e := by
  apply realFlagCoefficient_exists B c z σ hσ e he
  · intro i j h
    apply hw
    rwa [← hg,← hg]
  · intro i
    have h : blockIndex B (σ i) = (blockIndex B i).rev := hw (by rw [hrev,← hg,← hg,he])
    rw [h]
    exact hz _
end

variable {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (m : ℕ) (b b' : ℂ) (t u : ℝ) (T U : ℤ)
namespace PairTranslation
open private grade from Langlands.Representation.NormalizedIntertwining.Archimedean.RealPairSegmentTranslation
open private refinedPairedGrade_rev from Langlands.Representation.RealReductive.Vogan.BlockRealMergedDegree
variable (both : Bool)

/-- Put the full determinant differences on the two trailing blocks. -/
def powers (r s m : ℕ) (both : Bool) (T U : ℤ) : Fin 4 → ℤ :=
  ![0,0,U + 2 * (if both then (m : ℤ) else 0) - s,T + 2*m - r - 2*s]

theorem flagLine (ht : 2*t = T) (hu : 2*u = U) :
    RealFlagLine (shape hr hs) (diagonal r s both m b b' t u) (powers r s m both T U)
      Fin.revPerm Fin.rev_involutive (refinedPairedGrade r s) := by
  refine of_grades _ _ _ _ _ _ ![(2 : ℤ),1,-1,-2]
    (by change Function.Injective ![(2 : ℤ),1,-1,-2]; unfold Function.Injective; decide)
    (by change ∀ a : Fin 4, ![(2 : ℤ),1,-1,-2] a.rev = -![(2 : ℤ),1,-1,-2] a; decide) (grade hr hs)
    (refinedPairedGrade_rev r s) ?_
  have ht' : (T : ℂ) = 2 * (t : ℂ) := by exact_mod_cast ht.symm
  have hu' : (U : ℂ) = 2 * (u : ℂ) := by exact_mod_cast hu.symm
  change ∀ a : Fin 4, _
  intro a
  fin_cases a <;> cases both <;> norm_num [Fin.rev,diagonal,powers,ht',hu'] <;> ring
end PairTranslation

namespace MixedTranslation
open private grade from Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedSegmentTranslation

/-- The middle determinant power may be chosen independently. -/
def powers (r s m : ℕ) (T ε : ℤ) : Fin 3 → ℤ := ![0,ε,T + 2*m - r - s]

theorem flagLine (ε : ℤ) (ht : 2*t = T) :
    RealFlagLine (shape hr hs) (diagonal r s m b b' t) (powers r s m T ε)
      Fin.revPerm Fin.rev_involutive (mixedGrade r s) := by
  refine of_grades _ _ _ _ _ _ ![(1 : ℤ),0,-1]
    (by change Function.Injective ![(1 : ℤ),0,-1]; unfold Function.Injective; decide)
    (by change ∀ a : Fin 3, ![(1 : ℤ),0,-1] a.rev = -![(1 : ℤ),0,-1] a; decide) (grade hr hs)
    (reversed r s) ?_
  have ht' : (T : ℂ) = 2 * (t : ℂ) := by exact_mod_cast ht.symm
  change ∀ a : Fin 3, _
  intro a
  fin_cases a <;> norm_num [Fin.rev,diagonal,powers,ht'] <;> ring
end MixedTranslation

namespace SingleTranslation
open private grade from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentTranslation

/-- Complex diagonal before the single exterior correction. -/
def diagonal (r m : ℕ) (b : ℂ) (t : ℝ) : Fin 2 → ℂ := ![b-t-m+1/2,b+t+m-r+1/2]

def powers (r m : ℕ) (T : ℤ) : Fin 2 → ℤ := ![0,T + 2*m - r]

theorem flagLine (ht : 2*t = T) :
    RealFlagLine (shape hr) (diagonal r m b t) (powers r m T) (mergedComplexLeviPairing r)
      (mergedComplexLeviPairing_involutive r) (mergedComplexLeviGrade r) := by
  refine of_grades _ _ _ _ _ _ (fun a : Fin 2 => if a = 0 then 1 else -1)
    (by change Function.Injective (fun a : Fin 2 => if a = 0 then (1 : ℤ) else -1); unfold Function.Injective; decide)
    (by change ∀ a : Fin 2, (fun a : Fin 2 => if a = 0 then (1 : ℤ) else -1) a.rev = -(fun a : Fin 2 => if a = 0 then (1 : ℤ) else -1) a; decide)
    ?_ (mergedComplexLeviGrade_reversed r) ?_
  · intro i
    obtain ⟨⟨a,j⟩,rfl⟩ := (shape hr).indexEquiv.surjective i
    change mergedComplexLeviGrade r ((shape hr).index a j) =
      if blockIndex (shape hr) ((shape hr).index a j) = 0 then 1 else -1
    rw [blockIndex_index,grade hr]
  · have ht' : (T : ℂ) = 2 * (t : ℂ) := by exact_mod_cast ht.symm
    change ∀ a : Fin 2, _
    intro a
    fin_cases a <;> norm_num [Fin.rev,diagonal,powers,ht'] <;> ring
end SingleTranslation

/-- The three segment coefficients for genuine real discrete parameters. -/
def RealSegmentFlagLinesStatement : Prop :=
  ∀ {d d' : ℕ} (D : Block ℝ d) (D' : Block ℝ d'),
    IsDiscreteSeriesBlock realParameterSystem D t → IsDiscreteSeriesBlock realParameterSystem D' u →
    ∃ T U : ℤ, 2*t = T ∧ 2*u = U ∧
      RealFlagLine (SingleTranslation.shape hr) (SingleTranslation.diagonal r m b t)
        (SingleTranslation.powers r m T) (mergedComplexLeviPairing r)
        (mergedComplexLeviPairing_involutive r) (mergedComplexLeviGrade r) ∧
      (∀ ε, RealFlagLine (MixedTranslation.shape hr hs) (MixedTranslation.diagonal r s m b b' t)
        (MixedTranslation.powers r s m T ε) Fin.revPerm Fin.rev_involutive
        (MixedTranslation.mixedGrade r s)) ∧
      (∀ both, RealFlagLine (PairTranslation.shape hr hs) (PairTranslation.diagonal r s both m b b' t u)
        (PairTranslation.powers r s m both T U) Fin.revPerm Fin.rev_involutive (refinedPairedGrade r s))

theorem realSegmentFlagLines : RealSegmentFlagLinesStatement hr hs m b b' t u := by
  intro d d' D D' h h'
  obtain ⟨T,ht⟩ := twice_discreteParameter_int h
  obtain ⟨U,hu⟩ := twice_discreteParameter_int h'
  exact ⟨T,U,ht,hu,SingleTranslation.flagLine hr m b t T ht,
    fun ε => MixedTranslation.flagLine hr hs m b b' t T ε ht,
    fun both => PairTranslation.flagLine hr hs m b b' t u T U both ht hu⟩

#check RealSegmentFlagLinesStatement
end Langlands.NormalizedIntertwining.Archimedean
