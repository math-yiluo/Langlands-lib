import Langlands.Representation.RealReductive.ParabolicLeviRestrictionInduction
import Langlands.Representation.RealReductive.RealCartanInverseCayleySplit

/-! # The inner split line of an inverse Cayley transform -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}

local notation "D" => (h.toSubmodule ⊓ R.pSpace)
local notation "j" => R.lieAlgebra.toSubmodule.subtype

/-- The transformed split component lies in the original split component. -/
theorem splitPart_le_of_inverseCayley
    (P S : ParabolicPair R)
    (hS : S.splitPart = (D).map j)
    (hP : P.splitPart = (LinearMap.ker (R.cartanSplitRoot h α)).map ((j).comp (D).subtype)) :
    P.splitPart ≤ S.splitPart := by
  rw [hP, hS]
  rintro X ⟨Z, -, rfl⟩
  exact ⟨Z.1, Z.2, rfl⟩

namespace RealCartanRootTriple

variable (T : R.RealCartanRootTriple h α)

local notation "H" => ((T.coroot : R.lieAlgebra) : A)

/-- The coroot as a vector in the split component of the original parabolic. -/
def corootInSplitPart (S : ParabolicPair R) (hS : S.splitPart = (D).map j) : S.splitPart :=
  ⟨H, by
    rw [hS]
    exact ⟨T.coroot, ⟨T.coroot.property,
      R.mem_pSpace.mpr (congrArg Subtype.val T.daggerLie_coroot)⟩, rfl⟩⟩

private theorem traceForm_coroot_of_mem_inverseCayleySplit (P : ParabolicPair R)
    (hP : P.splitPart = (LinearMap.ker (R.cartanSplitRoot h α)).map ((j).comp (D).subtype))
    {X : A} (hX : X ∈ P.splitPart) : traceForm H X = 0 := by
  rw [hP] at hX
  obtain ⟨Z, hZ, rfl⟩ := hX
  let Z₀ : h := ⟨Z.1, Z.2.1⟩
  have hr : (α Z₀).re = 0 := hZ
  have hn := congrArg Subtype.val (T.negative_bracket Z₀)
  rw [hr, neg_zero, zero_smul] at hn
  change ((Z₀ : R.lieAlgebra) : A) * (R.daggerLie T.positive : A) -
    (R.daggerLie T.positive : A) * ((Z₀ : R.lieAlgebra) : A) = 0 at hn
  have hb := congrArg Subtype.val T.bracket
  change (T.positive : A) * (R.daggerLie T.positive : A) -
    (R.daggerLie T.positive : A) * (T.positive : A) = H at hb
  change traceForm H ((Z₀ : R.lieAlgebra) : A) = 0
  rw [← hb, traceForm_commutator_left, ← neg_sub, hn, neg_zero]
  simp [traceForm]

/-- Inside the transformed zero Levi, the original parabolic has split
component equal to the real coroot line. -/
theorem zeroLeviParabolic_splitPart_eq_corootSpan (hh : R.IsThetaStableCartan h)
    (P S : ParabolicPair R)
    (hS : S.splitPart = (D).map j)
    (hP : P.splitPart = (LinearMap.ker (R.cartanSplitRoot h α)).map ((j).comp (D).subtype))
    (hle : P.splitPart ≤ S.splitPart) :
    (P.zeroLeviParabolic S hle).splitPart = Submodule.span ℝ ({H} : Set A) := by
  have hp := P.splitProj_mem H
  have htrace := T.traceForm_coroot_of_mem_inverseCayleySplit P hP hp
  have hort := P.involutionTraceForm_sub_splitProj H hp
  rw [involutionTraceForm_comm, P.involutionTraceForm_of_split _ hp, traceForm_sub_left,
    htrace, zero_sub, mul_neg, neg_eq_zero,
    mul_eq_zero, or_iff_right two_ne_zero] at hort
  have hproj : P.splitProj H = 0 := ParabolicPair.eq_zero_of_involutionTraceForm_self R (by
    rw [P.involutionTraceForm_of_split _ hp, hort, mul_zero])
  have hline : Submodule.span ℝ ({H} : Set A) ≤ (P.zeroLeviParabolic S hle).splitPart :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨(T.corootInSplitPart S hS).2, hproj⟩
  have hdim := P.finrank_zeroLeviParabolic_splitPart S hle
  rw [hS, hP, Submodule.map_comp, Submodule.finrank_map_subtype_eq R.lieAlgebra.toSubmodule,
    Submodule.finrank_map_subtype_eq R.lieAlgebra.toSubmodule,
    ← T.inverseCayleyCartan_splitPart hh] at hdim
  have hone : Module.finrank ℝ (P.zeroLeviParabolic S hle).splitPart = 1 := by
    apply Nat.add_right_cancel (m := Module.finrank ℝ
      ↥((T.inverseCayleyCartan hh.1).toSubmodule ⊓ R.pSpace))
    exact hdim.trans ((T.finrank_inverseCayleyCartan_splitPart hh).symm.trans (Nat.add_comm _ _))
  have hne : H ≠ 0 := by
    intro hz
    have hc : T.coroot = 0 := Subtype.ext (Subtype.ext hz)
    simpa [hc] using T.coroot_value
  apply (Submodule.eq_of_le_of_finrank_le hline _).symm
  rw [hone, finrank_span_singleton hne]

/-- If the original induction exponent kills the coroot, its restriction to
the relative parabolic in the transformed zero Levi is zero. -/
theorem zeroLeviParabolicInnerParameter_eq_zero_of_coroot (hh : R.IsThetaStableCartan h)
    (P S : ParabolicPair R)
    (hS : S.splitPart = (D).map j)
    (hP : P.splitPart = (LinearMap.ker (R.cartanSplitRoot h α)).map ((j).comp (D).subtype))
    (hle : P.splitPart ≤ S.splitPart) (ν : S.ComplexDual)
    (hν : ν (T.corootInSplitPart S hS) = 0) :
    P.zeroLeviParabolicInnerParameter S hle ν = 0 := by
  apply LinearMap.ext
  intro X
  have hX : X.val ∈ Submodule.span ℝ ({H} : Set A) :=
    (T.zeroLeviParabolic_splitPart_eq_corootSpan hh P S hS hP hle).le X.property
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hX
  have hcx : (⟨X.1, X.2.1⟩ : S.splitPart) = c • T.corootInSplitPart S hS :=
    Subtype.ext hc.symm
  change ν ⟨X.1, X.2.1⟩ = 0
  rw [hcx, map_smul, hν, smul_zero]

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
