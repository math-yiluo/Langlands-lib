import Langlands.Representation.RealReductive.JacquetWeightInclusion
import Langlands.Representation.RealReductive.MirrorTensorWeight
import Langlands.Representation.RealReductive.CompactCartanMultiplicityOneNoetherian
import Langlands.Representation.RealReductive.HarishChandraTranslationNoetherian
import Langlands.Representation.RealReductive.OsborneFiniteGenerationProof

/-! # Jacquet translation for aligned Cartan parameters -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra Langlands.Archimedean
open scoped TensorProduct

universe u v w s

private theorem generalized_of_inclusion {L V W : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (D : L →ₗ⁅ℂ⁆ Module.End ℂ W) (j : V →ₗ[ℂ] W)
    (hj : ∀ x v, j (d x v) = D x (j v)) (hinj : Function.Injective j)
    (ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) → ℂ) (v : V)
    (hv : j v ∈ generalizedEigenspace D ψ) : v ∈ generalizedEigenspace d ψ := by
  rw [mem_generalizedEigenspace] at hv ⊢
  intro z
  obtain ⟨n, hn⟩ := hv z
  let T := lift ℂ d z.val - ψ z • 1
  let S := lift ℂ D z.val - ψ z • 1
  have he (m : ℕ) : j ((T ^ m) v) = (S ^ m) (j v) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ' S, Module.End.mul_apply, Module.End.mul_apply]
      simp only [T, S, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_sub, map_smul, lift_apply_map_of_intertwines d D j hj] at ih ⊢
      rw [ih]
  exact ⟨n, hinj ((he n).trans (hn.trans (map_zero j).symm))⟩

namespace GKModule

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

local notation "L" => R.complexLieAlgebra
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)

/-- Translation with both parameters expressed on the Cartan adapted to `P`.
The uniqueness hypothesis identifies the finite weight in the target block. -/
theorem exists_jacquetWeight_aligned (hI : R.IsInnerType)
    (P : ParabolicPair R) (hP : P.IsMinimal)
    (X : GKModule.{u,v,w} R) (hadm : X.IsAdmissible) (hfg : X.IsFinitelyGenerated)
    (F : GKModule.{u,v,s} R) [FiniteDimensional ℂ F.Space]
    {H : LieSubalgebra ℂ L} (hC : IsSplitCartan H) (B : WeightBasis H)
    {A Y : H} (hA : IsRealRegular H A) (hY : IsRealRegular H Y)
    (hn : P.complexNilradical.toSubmodule ≤ positiveRootSubmodule H A)
    (a : H) (ha : ∀ y ∈ P.complexNilradical, ⁅(a : L), y⁆ ∈ P.complexNilradical)
    (Λ μ : H →ₗ[ℂ] ℂ) (hΛ : ∀ i : ReflectionRoot H, (i.root Y).re < 0 → 0 ≤ (Λ i.coroot).re)
    (hscalar : ∀ (c : Z) (v : X.Space), lift ℂ X.lieAction c.val v =
      highestWeightParameterCharacter hC Λ c • v)
    (q : Module.Dual ℂ X.Space) (hne : q ≠ 0)
    (hp : ∀ x ∈ positiveRootSubmodule H A, ∀ v, q (X.lieAction x v) = 0)
    (hc : ∀ h : H, ∀ v, q (X.lieAction h v) = (Λ + B.rho A) h * q v)
    {I : Type*} [Fintype I] (b : Module.Basis I ℂ F.Space) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), F.lieAction h (b i) = η i h • b i)
    (hμ : ∃ i, η i = μ ∧ ∀ j, (μ Y).re ≤ (η j Y).re)
    (hu : ∀ i, highestWeightParameterCharacter hC (Λ + η i) =
      highestWeightParameterCharacter hC (Λ + μ) → η i = μ) :
    let M := X.translation F (highestWeightParameterCharacter hC (Λ + μ)) hI
    ∃ l ∈ M.jacquetModule P, l ≠ 0 ∧ ∀ y, l (M.lieAction a y) = (Λ + B.rho A + μ) a * l y := by
  let ψ := highestWeightParameterCharacter hC (Λ + μ)
  let M := X.translation F ψ hI
  let U := X.tensor F
  let S := generalizedEigenspace (tensorLieAction X.lieAction F.lieAction) ψ
  have hadmU : U.IsAdmissible := isAdmissibleGKModule_tensor hadm F.compatible.2.1
  have hfin : ∀ v, IsEnvelopingCenterFinite R U.lieAction v :=
    isEnvelopingCenterFinite_of_admissible R U.compatible hadmU
      (fun k z hz => innerTypeEnvelopingCenter 𝔸 G R hI (k : G) z hz)
  have hs : ∀ x, ∀ y ∈ S, tensorLieAction X.lieAction F.lieAction x y ∈ S :=
    fun x y hy => (M.lieAction x ⟨y, hy⟩).property
  obtain ⟨l, y, hy, hly⟩ := MirrorTensor.exists_block_slice b η hb hC hA hY B X.lieAction Λ μ
    hΛ hscalar hμ q hne hp hc hfin hs
  let m : M.Space := ⟨y, hy⟩
  let N := M.stableSpan {m}
  let W := M.ofStable N
  let j : W.Space →ₗ[ℂ] X.Space ⊗[ℂ] F.Space := S.subtype.comp N.val.subtype
  have hj : ∀ x w, j (W.lieAction x w) = tensorLieAction X.lieAction F.lieAction x (j w) :=
    fun _ _ => rfl
  have hψ : ∀ w, w ∈ generalizedEigenspace W.lieAction ψ := fun w =>
    generalized_of_inclusion _ _ j hj (Subtype.val_injective.comp Subtype.val_injective)
      ψ w w.val.property
  have hm : m ∈ N.val := M.subset_stableSpan {m} (Set.mem_singleton m)
  obtain ⟨i, g, hi, hg, hgpos, hgcart⟩ := MirrorTensor.exists_weight b η hb hC hA B
    X.lieAction W.lieAction ψ hψ Λ q hp hc j hj ⟨l, ⟨m, hm⟩, hly⟩
  rw [hu i hi] at hgcart
  have hgJ : g ∈ W.jacquetModule P := by
    refine (mem_jacquetModule_iff P W g).mpr ⟨1, ?_⟩
    suffices W.nilradicalPower P 1 ≤ g.ker from fun x hx => this hx
    rw [nilradicalPower_succ]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, v, _, rfl⟩
    exact hgpos x (hn hx) v
  have hadmM : M.IsAdmissible := isAdmissibleGKModule_generalizedEigenspace R ψ hI U.compatible hadmU
  have hnM := isNilradicalFinitelyGenerated hI P hP M hadmM (X.isFinitelyGenerated_translation F ψ hI hfg)
  exact exists_jacquetWeight_of_inclusion P (W := W) hnM N.val.subtype
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ Subtype.val_injective a ha _ g hgJ hg (hgcart a)

end GKModule

end Langlands.RealReductive
