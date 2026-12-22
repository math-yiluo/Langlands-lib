import Langlands.Representation.RealReductive.CayleyVectorDescent

/-! # Isolating one coroot in a strongly orthogonal family -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {α β : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α)
set_option maxHeartbeats 2000000

open private re_root_coroot_eq_zero_of_lie_compactDirection_eq_zero from
  Langlands.Representation.RealReductive.RealCartanInverseCayleyTransport

/-- When a real triple is transported across a commuting inverse Cayley
transform, the negative coroot roots correspond bijectively. -/
theorem corootParitySign_transport (hh : R.IsThetaStableCartan h)
    (B : R.RealCartanRootTriple h β) (hBC : ⁅B.compactDirection,C.positive⁆ = 0) :
    (B.inverseCayleyTransportTriple hh.1 C hBC).corootParitySign = C.corootParitySign := by
  let D := B.inverseCayleyTransportTriple hh.1 C hBC
  have hZ : (β C.coroot).re = 0 := re_root_coroot_eq_zero_of_lie_compactDirection_eq_zero B C hBC
  let Z : rankOneRootKernel β := ⟨C.coroot,hZ⟩
  have he (γ : B.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ) :
      B.splitWallParameter hh γ C.coroot = γ D.coroot := B.splitWallParameter_tangent hh γ Z
  have hcard : D.negativeCorootRoots.ncard = C.negativeCorootRoots.ncard := by
    apply Set.BijOn.ncard_eq (f := B.splitWallParameter hh)
    refine ⟨fun γ hg => ⟨B.isCartanRoot_splitWallParameter hh hg.1,?_⟩,?_,?_⟩
    · rw [he]; exact hg.2
    · exact (show Function.LeftInverse (B.inverseCayleyForm hh.1) (B.splitWallParameter hh) from
        B.inverseCayleyForm_splitWallParameter hh).injective.injOn
    · intro γ hg
      refine ⟨_,⟨B.isRoot_inverseCayleyForm hh hg.1,?_⟩,B.splitWallParameter_inverseCayleyForm hh γ⟩
      rw [← he, B.splitWallParameter_inverseCayleyForm]
      exact hg.2
  unfold corootParitySign
  rw [hcard]

local notation "H" => ((C.coroot : R.lieAlgebra) : A)

/-- A rank-one chart isolating the given coroot. Its split generator and
both sign data agree with those of the original triple. Its attaching
Cartan contains the compact part of the original one. -/
def IsCorootChart {Q : ParabolicPair R} (D : Q.RankOneCayleyChart) : Prop :=
  Q.regular = H ∧ Q.splitPart = Submodule.span ℝ ({H} : Set A) ∧
    D.C.corootSign = C.corootSign ∧ D.C.corootParitySign = C.corootParitySign ∧
    ∀ X : h, (X : R.lieAlgebra) ∈ R.realKAlgebra → (X : R.lieAlgebra) ∈ D.h

private theorem exists_corootChart_one (hh : R.IsThetaStableCartan h)
    (hα : R.IsRealCartanRoot h α) (hd : Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace) = 1) :
    ∃ (Q : ParabolicPair R) (D : Q.RankOneCayleyChart), C.IsCorootChart D := by
  have ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1) := by
    apply (C.isThetaStableCartan_inverseCayleyCartan hh).isCompactCartan_iff_inf_pSpace_eq_bot.mpr
    apply Submodule.finrank_eq_zero.mp
    exact Nat.add_right_cancel ((C.finrank_inverseCayleyCartan_splitPart hh).trans hd)
  have hp : (C.coroot : R.lieAlgebra) ∈ R.pSpace :=
    R.mem_pSpace.mpr (congrArg Subtype.val C.daggerLie_coroot)
  have hreg (γ) (hγ : R.IsCartanRoot h γ) (hn : ¬ R.IsImaginaryCartanRoot h γ) :
      (γ C.coroot).re ≠ 0 := by
    intro hz
    apply hn
    refine ⟨hγ,fun Y => ?_⟩
    obtain ⟨X,Z,hX,hZ,rfl⟩ := exists_cartan_compact_add_split hh Y
    let r := (α Z).re / 2
    have he : Z = r • C.coroot := by
      apply sub_eq_zero.mp
      have hW := R.pSpace.sub_mem hZ (R.pSpace.smul_mem r hp)
      have hzero : (α (Z - r • C.coroot)).re = 0 := by
        rw [map_sub, map_smul, Complex.sub_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, C.coroot_value]
        dsimp [r]
        ring
      have hm : ((Z - r • C.coroot : h) : R.lieAlgebra) ∈ C.inverseCayleyCartan hh.1 :=
        (C.mem_inverseCayleyCartan hh.1 _).mpr ⟨_,hzero,0,by simp⟩
      exact Subtype.ext (Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint _ (ht.2 hm) hW)
    rw [map_add, Complex.add_re, cartanRoot_re_eq_zero_of_mem_realKAlgebra hh hγ X hX,
      he, map_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_im, hz]
    ring
  obtain ⟨Q,_,hq,hQ⟩ := exists_cuspidalParabolic_of_cartan_splitRegular hh hp hreg
  exact ⟨Q,⟨h,hh,α,hα,C,ht,hQ⟩,hq,C.splitPart_eq_corootSpan_of_compact hh ht Q hQ,
    rfl,rfl,fun X _ => X.property⟩

/-- Repeatedly transform away the other commuting triples. The chart also
contains their compact directions. -/
theorem exists_corootChart_of_commuting (n : ℕ) (hh : R.IsThetaStableCartan h)
    (hα : R.IsRealCartanRoot h α) (hd : Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace) = n + 1)
    (a : Fin n → h →ₗ[ℝ] ℂ) (B : ∀ i, R.RealCartanRootTriple h (a i))
    (ha : ∀ i, R.IsRealCartanRoot h (a i))
    (hb : ∀ ⦃i j⦄, i ≠ j → ⁅(B i).compactDirection, (B j).positive⁆ = 0)
    (hc : ∀ i, ⁅(B i).compactDirection, C.positive⁆ = 0) :
    ∃ (Q : ParabolicPair R) (D : Q.RankOneCayleyChart), C.IsCorootChart D ∧
      ∀ i, (B i).compactDirection ∈ D.h := by
  induction n generalizing h with
  | zero =>
    obtain ⟨Q,D,hD⟩ := C.exists_corootChart_one hh hα hd
    exact ⟨Q,D,hD,fun i => i.elim0⟩
  | succ n ih =>
    let s := (B 0).inverseCayleyCartan hh.1
    let f := (B 0).inverseCayleyKernelProjection hh.1
    let C' := (B 0).inverseCayleyTransportTriple hh.1 C (hc 0)
    let b (i : Fin n) := (a i.succ).comp f
    let T (i : Fin n) : R.RealCartanRootTriple s (b i) :=
      (B 0).inverseCayleyTransportTriple hh.1 (B i.succ) (hb (Fin.succ_ne_zero i).symm)
    have hs : R.IsThetaStableCartan s := (B 0).isThetaStableCartan_inverseCayleyCartan hh
    have hdim : Module.finrank ℝ ↥(s.toSubmodule ⊓ R.pSpace) = n + 1 :=
      Nat.add_right_cancel (((B 0).finrank_inverseCayleyCartan_splitPart hh).trans hd)
    have hα' := C'.isRealCartanRoot_of_im_eq_zero (fun X => hα.2 (f X))
    have hr (i : Fin n) := (T i).isRealCartanRoot_of_im_eq_zero (fun X => (ha i.succ).2 (f X))
    obtain ⟨Q,D,⟨hq,hQ,hsign,hpar,hk⟩,ht⟩ := ih C' hs hα' hdim b T hr
      (fun i j hij => hb (fun he => hij (Fin.succ_injective _ he))) (fun i => hc i.succ)
    refine ⟨Q,D,⟨hq,hQ,hsign,hpar.trans (C.corootParitySign_transport hh (B 0) (hc 0)),?_⟩,?_⟩
    · intro X hX
      have hm : (X : R.lieAlgebra) ∈ s := ((B 0).mem_inverseCayleyCartan hh.1 _).mpr
        ⟨X,cartanRoot_re_eq_zero_of_mem_realKAlgebra hh (ha 0).1 X hX,0,by simp⟩
      exact hk ⟨X,hm⟩ hX
    · refine Fin.cases ?_ (fun i => ht i)
      exact hk ((B 0).inverseCayleyNormal hh.1)
        (R.mem_realKAlgebra.mpr (congrArg Subtype.val (B 0).daggerLie_compactDirection))
