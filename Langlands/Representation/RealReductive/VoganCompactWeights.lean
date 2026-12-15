import Langlands.Representation.RealReductive.VoganMaximalCompactTorus
import Mathlib.Algebra.Lie.LieTheorem

/-! # Highest weights of compact types for a transfer -/

noncomputable section
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Nilpotent subalgebras of the real compact algebra are abelian, by the
negative definite trace form. -/
theorem RealReductiveGroup.compact_nilpotent_abelian (R : RealReductiveGroup A G)
    (T : LieSubalgebra ℝ R.realKAlgebra) [LieRing.IsNilpotent T] : IsLieAbelian T := by
  let f := (((Algebra.lmul ℝ A).toLieHom.comp R.lieAlgebra.incl).comp R.realKAlgebra.incl).comp T.incl
  let : LieRingModule T A := LieRingModule.compLieHom A f
  let : LieModule ℝ T A := LieModule.compLieHom A f
  apply LieModule.isLieAbelian_of_ker_traceForm_eq_bot ℝ T A
  rw [eq_bot_iff]
  intro X hX
  rw [Submodule.mem_bot]
  have he : R.lieAlgebraTraceForm (X : R.realKAlgebra) (X : R.realKAlgebra) = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp hX) X
  apply Subtype.ext
  apply Subtype.ext
  by_contra hn
  have hp := R.lieAlgebraTraceForm_daggerLie_pos hn
  have hd : R.daggerLie (X : R.realKAlgebra) = -((X : R.realKAlgebra) : R.lieAlgebra) :=
    Subtype.ext (R.mem_realKAlgebra.mp (X : R.realKAlgebra).property)
  rw [hd,map_neg,he,neg_zero] at hp
  exact lt_irrefl _ hp

namespace VoganCompactType
variable (μ : VoganCompactType.{u,v,w} R) (C : LieSubalgebra ℂ R.kAlgebra)

/-- Joint eigenweights of the compact type under the indicated subalgebra. -/
def weightSupport : Set (Module.Dual ℂ C) :=
  {l | ∃ x : μ.module.Space, x ≠ 0 ∧ ∀ H : C, μ.module.lieAction H x = l H • x}

theorem finite_nonempty_weightSupport [LieRing.IsNilpotent C] :
    (μ.weightSupport C).Finite ∧ (μ.weightSupport C).Nonempty := by
  let := μ.finite
  let := μ.irreducible.1
  let d := μ.module.lieAction.comp C.incl
  let : LieRingModule C μ.module.Space := LieRingModule.compLieHom _ d
  let : LieModule ℂ C μ.module.Space := LieModule.compLieHom _ d
  constructor
  · let j : Module.Dual ℂ C → (C → ℂ) := fun l => l
    have hi : Function.Injective j := fun _ _ e => LinearMap.ext (congrFun e)
    refine Set.Finite.of_finite_image ?_ hi.injOn
    refine (LieModule.finite_genWeightSpace_ne_bot ℂ C μ.module.Space).subset ?_
    rintro _ ⟨l,⟨x,hx,he⟩,rfl⟩ hb
    have hm : x ∈ LieModule.weightSpace μ.module.Space (j l) :=
      (LieModule.mem_weightSpace _ _).mpr he
    have hz := LieModule.weightSpace_le_genWeightSpace (M := μ.module.Space) (j l) hm
    rw [hb] at hz
    exact hx hz
  · obtain ⟨l,hl⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable
      (k := ℂ) (L := C) (V := μ.module.Space)
    obtain ⟨⟨x,hx⟩,hn⟩ := exists_ne (0 : LieModule.weightSpace μ.module.Space l)
    exact ⟨l,x,fun h => hn (Subtype.ext h),(LieModule.mem_weightSpace _ _).mp hx⟩

theorem highestWeight_of_maximal (H₀ : C) (l : Module.Dual ℂ C)
    (hl : l ∈ μ.weightSupport C)
    (hmax : ∀ a ∈ μ.weightSupport C, (a H₀).re ≤ (l H₀).re) : μ.HasHighestWeight C H₀ l := by
  obtain ⟨x,hx,he⟩ := hl
  refine ⟨x,hx,he,fun α hα Y hY => ?_⟩
  by_contra hn
  have hm : l + α ∈ μ.weightSupport C := by
    refine ⟨_,hn,fun H => ?_⟩
    have hb : ⁅(H : R.kAlgebra),Y⁆ = α H • Y := hY H
    have hc := DFunLike.congr_fun (μ.module.lieAction.map_lie (H : R.kAlgebra) Y) x
    rw [hb,map_smul,LinearMap.smul_apply,Ring.lie_def,LinearMap.sub_apply,
      Module.End.mul_apply,Module.End.mul_apply,he,map_smul] at hc
    rw [LinearMap.add_apply,add_smul,add_comm]
    exact sub_eq_iff_eq_add.mp hc.symm
  have h := hmax _ hm
  rw [LinearMap.add_apply,Complex.add_re] at h
  linarith

theorem exists_highestWeight [LieRing.IsNilpotent C] (H₀ : C) :
    ∃ l, μ.HasHighestWeight C H₀ l := by
  obtain ⟨hf,hn⟩ := μ.finite_nonempty_weightSupport C
  obtain ⟨l,hl,hmax⟩ := Set.exists_max_image _ (fun a => (a H₀).re) hf hn
  exact ⟨l,μ.highestWeight_of_maximal C H₀ l hl hmax⟩

end VoganCompactType

namespace VoganCompactTransfer
variable {Q : VoganThetaParabolic R} {C : VoganCartan R} (D : VoganCompactTransfer Q C)

theorem leviCartan_abelian : IsLieAbelian D.leviCartan := by
  obtain ⟨T,ht,he⟩ := D.levi_isCartan
  let ha := Q.levi.group.compact_nilpotent_abelian T
  have h : Q.levi.group.compactComplexification T ha = D.leviCartan := by
    apply LieSubalgebra.toSubmodule_injective
    apply Submodule.map_injective_of_injective Q.levi.group.kAlgebra.toSubmodule.injective_subtype
    exact (Q.levi.group.compactComplexification_image T ha).symm.trans he
  rw [← h]
  exact Q.levi.group.compactComplexification_abelian T ha

theorem exists_leviHighestWeight (μ : VoganCompactType.{u,v,w} Q.levi.group) :
    ∃ l, μ.HasHighestWeight D.leviCartan (D.identify.symm D.regular) l := by
  let := D.leviCartan_abelian
  exact μ.exists_highestWeight _ _

theorem exists_ambientHighestWeight (τ : VoganCompactType.{u,v,w} R) :
    ∃ l, τ.HasHighestWeight D.ambientCartan D.regular l := by
  let := D.ambient_isCartan
  exact τ.exists_highestWeight _ _

end VoganCompactTransfer
end Langlands.RealReductive
