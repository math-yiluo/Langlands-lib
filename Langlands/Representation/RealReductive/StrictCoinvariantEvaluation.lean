import Langlands.Algebra.HarishChandra.RootKernelEigenvector
import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationReductionProof
import Langlands.Representation.RealReductive.BlattnerModel
import Langlands.Representation.RealReductive.JacquetTranslationChamber
import Langlands.Representation.RealReductive.TranslationCoinvariantWeight

/-! # Evaluating strict coinvariant bounds in one split direction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra JacquetTranslation

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : RealReductiveGroup A G} (X : GKModule.{u,v,w} R)
    (P : ParabolicPair R) [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]

/-- The eigenspace for one split element on the dual of the ordinary quotient. -/
def splitDualEigenspace (a : P.splitPart) (c : ℂ) :
    Submodule ℂ (Module.Dual ℂ (X.Space ⧸ X.nilradicalPower P 1)) :=
  Module.End.eigenspace (X.nilradicalQuotientSplit P a).dualMap c

/-- Extend an eigenvalue of a single split operator on the dual of the ordinary
quotient to a simultaneous eigencharacter on that dual. -/
theorem exists_split_weight_of_evaluation (a : P.splitPart) (c : ℂ)
    (f : Module.Dual ℂ X.Space) (hf : f ≠ 0) (hk : X.nilradicalPower P 1 ≤ f.ker)
    (hc : ∀ x, f (X.lieAction (splitElement P a) x) = c * f x) :
    ∃ (g : Module.Dual ℂ X.Space) (η : P.splitPart →ₗ[ℝ] ℂ),
      g ≠ 0 ∧ X.nilradicalPower P 1 ≤ g.ker ∧ η a = c ∧
      ∀ H x, g (X.lieAction (splitElement P H) x) = η H * g x := by
  let N := X.nilradicalPower P 1
  let T (H : P.splitPart) : Module.End ℂ (Module.Dual ℂ (X.Space ⧸ N)) := (X.nilradicalQuotientSplit P H).dualMap
  let E := X.splitDualEigenspace P a c
  have hcomm (H K : P.splitPart) : Commute (T H) (T K) := by
    refine LinearMap.ext fun q => LinearMap.ext fun x => ?_
    exact congrArg q (DFunLike.congr_fun (X.commute_nilradicalQuotientSplit P K H).eq x)
  have hfE : N.liftQ f hk ∈ E := by
    apply Module.End.mem_eigenspace_iff.mpr
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    exact hc y
  have : Nontrivial E := by
    refine nontrivial_of_ne (⟨N.liftQ f hk, hfE⟩ : E) 0 (fun h => hf ?_)
    refine LinearMap.ext fun x => ?_
    exact LinearMap.congr_fun (congrArg Subtype.val h) (N.mkQ x)
  have hstable (H : P.splitPart) : Set.MapsTo (T H) E E := by
    intro q hq
    change q ∈ (T a).eigenspace c at hq
    change T H q ∈ (T a).eigenspace c
    rw [Module.End.mem_eigenspace_iff] at hq ⊢
    rw [← Module.End.mul_apply, (hcomm a H).eq, Module.End.mul_apply, hq, map_smul]
  let U (H : P.splitPart) : Module.End ℂ E := (T H).restrict (hstable H)
  have hu (H K : P.splitPart) : Commute (U H) (U K) :=
    LinearMap.ext fun q => Subtype.ext (DFunLike.congr_fun (hcomm H K).eq q.val)
  obtain ⟨q, hq, he⟩ := exists_common_eigenvector_of_finrank_eq _ E U hu rfl
  choose μ hμ using he
  have hμ' (H : P.splitPart) : T H q.val = μ H • q.val := congrArg Subtype.val (hμ H)
  have hne : q.val ≠ 0 := fun h => hq (Subtype.ext h)
  have hw (H : P.splitPart) (y) : q.val (X.nilradicalQuotientSplit P H y) = μ H * q.val y :=
    LinearMap.congr_fun (hμ' H) y
  let η : P.splitPart →ₗ[ℝ] ℂ :=
    { toFun := μ
      map_add' := by
        intro H K
        apply smul_left_injective ℂ hne
        refine LinearMap.ext fun y => ?_
        change μ (H + K) * q.val y = (μ H + μ K) * q.val y
        rw [← hw, nilradicalQuotientSplit_add, LinearMap.add_apply, map_add, hw, hw, add_mul]
      map_smul' := by
        intro r H
        apply smul_left_injective ℂ hne
        refine LinearMap.ext fun y => ?_
        change μ (r • H) * q.val y = (r • μ H) * q.val y
        rw [← hw, nilradicalQuotientSplit_smul, LinearMap.smul_apply, map_smul, hw,
          Complex.real_smul, smul_eq_mul, mul_assoc] }
  refine ⟨q.val.comp N.mkQ, η, ?_, ?_, ?_, fun H x => hw H (N.mkQ x)⟩
  · intro h
    apply hne
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    exact LinearMap.congr_fun h x
  · intro x hx
    change q.val (N.mkQ x) = 0
    have hz : N.mkQ x = 0 := LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
    rw [hz, map_zero]
  · exact smul_left_injective ℂ hne ((hμ' a).symm.trans
      (Module.End.mem_eigenspace_iff.mp q.property))

/-- Test the strict bound on a Cartan weight from any Borel containing the
complex nilradical and with Cartan containing the tested direction. -/
theorem HasStrictCoinvariants.lt_re_of_coinvariantWeight (hs : X.HasStrictCoinvariants)
    (hP : P.IsMinimal) {H : LieSubalgebra ℂ R.complexLieAlgebra} {Y : H}
    (hn : P.complexNilradical.toSubmodule ≤ positiveRootSubmodule H Y)
    (a : P.splitPart) (ha : a ∈ P.closedPositiveChamber) (ha0 : a ≠ 0)
    (D : H) (hD : (D : R.complexLieAlgebra) = splitElement P a)
    {ξ : H →ₗ[ℂ] ℂ} {q : Module.Dual ℂ X.Space} (hq : IsCoinvariantWeight X.lieAction Y ξ q) :
    P.rho a < (ξ D).re := by
  have hk : X.nilradicalPower P 1 ≤ q.ker := by
    rw [nilradicalPower_succ]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, v, _, rfl⟩
    exact hq.pos x (hn hx) v
  obtain ⟨g, η, hg, hgk, hη, hw⟩ := X.exists_split_weight_of_evaluation P a (ξ D) q hq.ne hk
    (by rw [← hD]; exact hq.cartan D)
  rw [← hη]
  exact hs P hP g hg hgk η hw a ha ha0

end Langlands.RealReductive.GKModule
