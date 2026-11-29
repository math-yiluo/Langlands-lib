import Langlands.Covering.KazhdanPatterson.Pullback
import Langlands.GroupTheory.ExtensionPushout
import Langlands.KTheory.ArchimedeanHilbertSymbol
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.IsLocalHomeomorph

/-! # The complex Kazhdan–Patterson cover is split -/

namespace Langlands.KazhdanPatterson

open KTheory (complexHilbertSymbol)
open GroupExtensionPushout (Section)
open NormalizedTwoCocycle.Extension (inl projection homeomorphProd)
open Set Topology

attribute [local instance] trivialCoefficientAction

/-- The split complex cover with the group of roots of unity as its coefficients. -/
abbrev ComplexCover (r n : ℕ) := rootsOfUnity n ℂ × GeneralLinear r ℂ

variable {r : ℕ} (n : ℕ) [NeZero n]
  {W : Type*} [Group W] {q : W →* Matrix.SpecialLinearGroup (Fin (r + 1)) ℂ}
  (s : Section q) (c : ℤ)

/-- The determinant-twisted cocycle obtained with the trivial complex Hilbert symbol. -/
noncomputable def complexKPCocycle : CentralTwoCocycle (GeneralLinear r ℂ) (rootsOfUnity n ℂ) :=
  kpPullbackCocycle (s.cocycle 1 (by intro x k; simp)) (complexHilbertSymbol n) c

@[simp]
theorem complexKPCocycle_apply (g h : GeneralLinear r ℂ) : complexKPCocycle n s c (g, h) = 1 := by
  change 1 * complexHilbertSymbol n (GeneralLinear.determinant g) (GeneralLinear.determinant h) ^ (c + 1) = 1
  simp

theorem complexKPCocycle_isTopologicalGroup :
    IsTopologicalGroup (complexKPCocycle n s c).Extension := by
  let : ContinuousSMul (GeneralLinear r ℂ) (rootsOfUnity n ℂ) := ⟨continuous_snd⟩
  apply NormalizedTwoCocycle.Extension.topologicalGroup
  have h : (complexKPCocycle n s c : GeneralLinear r ℂ × GeneralLinear r ℂ → rootsOfUnity n ℂ) =
      fun _ => 1 := funext fun p => complexKPCocycle_apply n s c p.1 p.2
  rw [h]
  exact continuous_const

/-- The ordinary product isomorphism of the complex cover, with its product topology. -/
noncomputable def complexCoverEquiv : (complexKPCocycle n s c).Extension ≃ₜ* ComplexCover r n where
  toEquiv := (homeomorphProd (complexKPCocycle n s c)).toEquiv
  map_mul' x y := by
    apply Prod.ext
    · change x.left * y.left * complexKPCocycle n s c (x.right, y.right) = x.left * y.left
      rw [complexKPCocycle_apply, mul_one]
    · rfl
  continuous_toFun := (homeomorphProd (complexKPCocycle n s c)).continuous
  continuous_invFun := (homeomorphProd (complexKPCocycle n s c)).symm.continuous

@[simp]
theorem complexCoverEquiv_inl (a : rootsOfUnity n ℂ) :
    complexCoverEquiv n s c (inl (complexKPCocycle n s c) a) = (a, 1) := rfl

@[simp]
theorem complexCoverEquiv_snd (x : (complexKPCocycle n s c).Extension) :
    (complexCoverEquiv n s c x).2 = projection (complexKPCocycle n s c) x := rfl

theorem complexCoverProjection_isLocalHomeomorph (r : ℕ) :
    IsLocalHomeomorph (Prod.snd : ComplexCover r n → GeneralLinear r ℂ) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x => ?_
  let V := (Prod.fst : ComplexCover r n → rootsOfUnity n ℂ) ⁻¹' {x.1}
  have hV : IsOpen V := (isOpen_discrete _).preimage continuous_fst
  refine ⟨V, hV.mem_nhds rfl, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · exact continuous_snd.comp continuous_subtype_val
  · intro a b hab
    apply Subtype.ext
    exact Prod.ext (a.property.trans b.property.symm) hab
  · exact isOpenMap_snd.comp hV.isOpenEmbedding_subtypeVal.isOpenMap

theorem complexKPProjection_isLocalHomeomorph :
    IsLocalHomeomorph (projection (complexKPCocycle n s c)) :=
  (complexCoverProjection_isLocalHomeomorph n r).comp (complexCoverEquiv n s c).toHomeomorph.isLocalHomeomorph

theorem complexCover_locallyCompactSpace (r : ℕ) : LocallyCompactSpace (ComplexCover r n) := by
  have : LocallyCompactSpace (Matrix (Fin r) (Fin r) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin r → Fin r → ℂ))
  infer_instance

end Langlands.KazhdanPatterson
