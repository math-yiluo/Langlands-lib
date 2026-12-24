import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInversionSum
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRatio
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! # Transporting bases of restricted root spaces to the inversion spaces -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Module

universe u v

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S T : ParabolicPair R}

/-- Choose real coordinates on the weight spaces of a fixed split component. -/
structure RootBases (S : ParabolicPair R) where
  basis : ∀ α : Dual ℝ S.splitPart, Basis (Fin (finrank ℝ (S.rootSpace α))) ℝ (S.rootSpace α)

namespace RootBases

instance : Nonempty (RootBases S) := ⟨⟨fun _ => Module.finBasis ℝ _⟩⟩

abbrev Index (S : ParabolicPair R) := Σ α : Dual ℝ S.splitPart, Fin (finrank ℝ (S.rootSpace α))

variable (B : RootBases S) (b : WeylLift S Q) (w : WeylLift P Q)

/-- All basis vectors in the fixed ambient algebra, including the zero weight. -/
def vector (i : Index S) : 𝔸 := B.basis i.1 i.2

theorem independent : LinearIndependent ℝ B.vector := by
  classical
  have hi := DFinsupp.linearIndependent_single (fun α => ⇑(B.basis α))
    (fun α => (B.basis α).linearIndependent)
  have hj := hi.map' _ (LinearMap.ker_eq_bot.mpr S.iSupIndep_rootSpace.dfinsupp_lsum_injective)
  simp only [Function.comp_def, DFinsupp.lsum_single, Submodule.subtype_apply] at hj
  exact hj

/-- Retain the transported vectors that lie in the specified inversion space. -/
abbrev Kept := {i : Index S // R.ad b.rep (B.vector i) ∈ w.reverseSpace}

def selected (i : B.Kept b w) : w.reverseSpace := ⟨_, i.property⟩

theorem independent_selected : LinearIndependent ℝ (B.selected b w) := by
  have hi : Function.Injective (R.ad b.rep) := by
    intro X Y he
    have := congrArg (R.ad b.rep⁻¹) he
    simpa only [← R.ad_mul, inv_mul_cancel, R.ad_one] using this
  apply LinearIndependent.of_comp w.reverseSpace.subtype
  exact (B.independent.map' _ (LinearMap.ker_eq_bot.mpr hi)).comp
    (fun i : B.Kept b w => i.val) Subtype.val_injective

theorem span_selected : Submodule.span ℝ (Set.range (B.selected b w)) = ⊤ := by
  let f (i : B.Kept b w) := R.ad b.rep (B.vector i.val)
  apply (Submodule.span_range_subtype_eq_top_iff w.reverseSpace (s := f) (fun i => i.property)).mpr
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact i.property
  rw [w.reverseSpace_eq_biSup]
  refine iSup₂_le fun β hβ X hX => ?_
  let α := b.split.symm.dualMap β
  have he : b.split.dualMap α = β := by
    ext Y
    change β (b.split.symm (b.split Y)) = _
    rw [LinearEquiv.symm_apply_apply]
  have hm : R.ad b.rep⁻¹ X ∈ S.rootSpace α := b.inverseLift.ad_rootSpace_le β hX
  let Y : S.rootSpace α := ⟨_,hm⟩
  let L := (R.ad b.rep).comp (S.rootSpace α).subtype
  have hL : L Y = X := by
    change R.ad b.rep (R.ad b.rep⁻¹ X) = X
    rw [← R.ad_mul, mul_inv_cancel, R.ad_one]
  rw [← hL, ← (B.basis α).sum_repr Y, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  have hj : R.ad b.rep (B.basis α j) ∈ Q.rootSpace (b.split.dualMap α) :=
    b.ad_rootSpace_le α (B.basis α j).property
  rw [he] at hj
  exact ⟨⟨⟨α,j⟩,w.rootSpace_le_reverse hβ hj⟩,rfl⟩

/-- A basis of the inversion space induced from the fixed weight spaces. -/
def inversionBasis : Basis (Fin (finrank ℝ w.reverseSpace)) ℝ w.reverseSpace :=
  let A := Basis.mk (B.independent_selected b w) (B.span_selected b w).ge
  A.reindex (A.indexEquiv (Module.finBasis ℝ _))

theorem mem_inversionBasis (X : w.reverseSpace) :
    X ∈ Set.range (B.inversionBasis b w) ↔ ∃ i, R.ad b.rep (B.vector i) = (X : 𝔸) := by
  simp only [inversionBasis, Basis.range_reindex, Basis.coe_mk]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val,rfl⟩
  · rintro ⟨i,hi⟩
    have hm : R.ad b.rep (B.vector i) ∈ w.reverseSpace := hi.symm ▸ X.property
    exact ⟨⟨i,hm⟩,Subtype.ext hi⟩

variable {b} {a : WeylLift S P} {c : WeylLift S T}
  (p : Product (a.ratio b) (b.ratio c) (a.ratio c))
  (h : (a.ratio b).NoCancellation (b.ratio c))

theorem inversionBasis_left (i : Fin (finrank ℝ (a.ratio b).reverseSpace)) :
    p.inversionSum h (B.inversionBasis b (a.ratio b) i, 0) ∈
      Set.range (B.inversionBasis c (a.ratio c)) := by
  obtain ⟨j,hj⟩ := (B.mem_inversionBasis b (a.ratio b) _).mp (Set.mem_range_self i)
  apply (B.mem_inversionBasis c (a.ratio c) _).mpr
  refine ⟨j, ?_⟩
  rw [p.coe_inversionSum, Submodule.coe_zero, add_zero, ← hj, ← R.ad_mul]
  change _ = R.ad (c.rep * b.rep⁻¹ * b.rep) _
  rw [inv_mul_cancel_right]

theorem inversionBasis_right (i : Fin (finrank ℝ (b.ratio c).reverseSpace)) :
    p.inversionSum h (0, B.inversionBasis c (b.ratio c) i) ∈
      Set.range (B.inversionBasis c (a.ratio c)) := by
  obtain ⟨j,hj⟩ := (B.mem_inversionBasis c (b.ratio c) _).mp (Set.mem_range_self i)
  apply (B.mem_inversionBasis c (a.ratio c) _).mpr
  refine ⟨j, ?_⟩
  rw [p.coe_inversionSum, Submodule.coe_zero, map_zero, zero_add, hj]

end RootBases
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
