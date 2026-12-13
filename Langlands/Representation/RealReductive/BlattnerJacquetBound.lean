import Langlands.Representation.RealReductive.UnitaryCoinvariantBoundStatement
import Langlands.Representation.RealReductive.LanglandsClassification.PolynomialSplitCharacter
import Langlands.Representation.RealReductive.JacquetModuleLieStable
import Langlands.Representation.RealReductive.NilradicalQuotientAction
import Langlands.Representation.RealReductive.ParabolicRootTrace

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The nonnegative bound on the ordinary quotient extends to all transpose
weights on the Jacquet module, including on the chamber walls. -/
theorem jacquet_re_nonneg_of_coinvariant_bound [ConnectedSpace G]
    (hb : UnitaryCoinvariantBoundStatement.{u,v,w}) (X : GKModule.{u,v,w} R)
    (hi : X.IsIrreducible) (ha : X.IsAdmissible)
    (hu : R.harishChandraPair.IsUnitarizable X.compactAction X.lieAction)
    (P : ParabolicPair R) (hP : P.IsMinimal) (H : P.splitPart) (hH : H ∈ P.closedPositiveChamber)
    (g : Module.Dual ℂ X.Space) (hg : g ∈ X.jacquetModule P) (hne : g ≠ 0)
    (c : ℂ) (he : ∀ x : X.Space,
      g (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) =
        c * g x) : 0 ≤ c.re := by
  obtain ⟨k, hk⟩ := (mem_jacquetModule_iff P X g).mp hg
  clear hg
  induction k generalizing g c with
  | zero =>
    exact (hne (LinearMap.ext fun x => hk x (Submodule.mem_top))).elim
  | succ k ih =>
    by_contra hn
    apply hn
    apply hb 𝔸 G R X hi ha hu P hP H hH g hne _ c he
    apply nilradicalPower_le_ker_of_root X P g
    intro α hα Z hZ x
    let A : R.lieAlgebra := ⟨H, P.splitPart_le H.2⟩
    let L : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] A
    let B : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] Z
    let f := g.comp (X.lieAction B)
    by_cases hf : f = 0
    · exact LinearMap.congr_fun hf x
    have hbZ : ⁅A, Z⁆ = α H • Z := by
      apply Subtype.ext
      exact (P.mem_rootSpace_iff.mp hZ).2 H
    have hbr : ⁅L, B⁆ = (α H : ℂ) • B := by
      dsimp only [L, B]
      rw [LieAlgebra.ExtendScalars.bracket_tmul, hbZ, one_mul, TensorProduct.tmul_smul,
        Complex.coe_smul]
      rfl
    have hef (y : X.Space) : f (X.lieAction L y) = (c - (α H : ℂ)) * f y := by
      have hc : X.lieAction L (X.lieAction B y) - X.lieAction B (X.lieAction L y) =
          (α H : ℂ) • X.lieAction B y := by
        have e := congrArg (fun T : Module.End ℂ X.Space => T y) (X.lieAction.map_lie L B)
        rw [hbr, map_smul] at e
        exact e.symm
      dsimp only [f, LinearMap.comp_apply]
      have hd : X.lieAction B (X.lieAction L y) = X.lieAction L (X.lieAction B y) -
          (α H : ℂ) • X.lieAction B y := by rw [← hc]; abel
      rw [hd, map_sub, show g (X.lieAction L (X.lieAction B y)) = c * g (X.lieAction B y) from
        he _, map_smul, smul_eq_mul, sub_mul]
    have hk' : ∀ y ∈ X.nilradicalPower P k, f y = 0 := fun y hy =>
      hk _ (lieAction_mem_nilradicalPower_succ P X (Y := B) (P.one_tmul_mem_complexNilradical
        (P.rootSpace_le_nilradical hα hZ)) hy)
    have h := ih f hf _ hef hk'
    rw [Complex.sub_re, Complex.ofReal_re] at h
    exact (hn ((hH α hα).trans (sub_nonneg.mp h))).elim

end Langlands.RealReductive.GKModule
