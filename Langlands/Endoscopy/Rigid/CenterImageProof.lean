import Langlands.Endoscopy.Rigid.RefinedCenterStatement
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof

/-! # Restriction of characters from the refined dual centre -/

namespace Langlands.Endoscopy.Rigid

open GroupScheme.AlgebraicFundamentalGroup

universe u

/-- The map from `π₁(G)` to `π₁(Ḡ)/I π₁(G)` kills the augmentation submodule of `π₁(G)`. -/
theorem augmentationRed_le_ker_toYbarPlusRed {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] {X : ReductiveObject F} (hX : X.IsValid K) :
    augmentationRed hX ≤ LinearMap.ker (toYbarPlusRed hX) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨σ, m, rfl⟩
  change toYbarPlusRed hX (fundamentalGroupGalois F X.G K hX.reductive σ m - m) = 0
  rw [toYbarPlusRed, LinearMap.comp_apply, map_sub,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span ⟨σ, m, ?_⟩
  exact congrArg (· - fundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar X.q m)
    ((algebraicFundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar
      (chosenChoice F X.G hX.reductive) (chosenChoice F X.Gbar hX.reductive_bar) X.q).2.2.1 σ m)

/-- Restriction gives a Galois-fixed character and preserves the identity component. -/
theorem centerImageStatement : CenterImageStatement.{u} := by
  intro F K _ _ _ _ X hX s
  have hker := augmentationRed_le_ker_toYbarPlusRed hX
  have hfixed : IsGaloisFixedCenter (centerImage s) := by
    intro σ m
    have hdiff : fundamentalGroupGalois F X.G K hX.reductive σ m - m ∈ augmentationRed hX :=
      Submodule.subset_span ⟨σ, m, rfl⟩
    have heq := LinearMap.mem_ker.mp (hker hdiff)
    rw [map_sub, sub_eq_zero] at heq
    exact congrArg (fun y => s (Multiplicative.ofAdd y)) heq
  refine ⟨hfixed, fun hs => ⟨hfixed, ?_⟩⟩
  rintro m ⟨n, hn, hm⟩
  apply hs (toYbarPlusRed hX m)
  refine (Submodule.mem_torsion_iff _).mpr ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
  change n • toYbarPlusRed hX m = 0
  rw [← map_smul]
  exact LinearMap.mem_ker.mp (hker hm)

end Langlands.Endoscopy.Rigid
