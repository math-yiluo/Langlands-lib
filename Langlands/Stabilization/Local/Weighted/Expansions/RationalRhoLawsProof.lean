import Langlands.Stabilization.Local.Weighted.Expansions.RationalRhoLaws
import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpaceLawsProof
import Langlands.Stabilization.Local.Weighted.Expansions.RhoLawsProof

/-! # Evaluation, projection and rank zero for the rational orbital coefficients

Proof of `RationalRhoLawsStatement` for the coefficients `rationalRhoJ` in common
numerator coordinates: their values on the orbital basis and against tests, with the
rank sign of Mœglin–Waldspurger, vol. 1, II.3.2(3), p. 281; the comparison for a subset
of the numerator roots and a larger restriction image, which models II.3.3(i), p. 283,
and the vanishing in II.3.4, Remarque (3), p. 285; and the rank zero normalization
II.3.2(6), p. 282, as restated for II.3.4 on p. 284. -/

open Classical Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w z s w'

variable {I : Type} {S S' : Finset (I → ℤ)} {n : ℕ} {J : Submodule ℤ (I → ℤ)}

/-- A lattice class of `n` independent roots of `S'` is a class for every larger root set. -/
lemma classes_mono (hs : S' ⊆ S) (n : ℕ) : classes S' n ⊆ classes S n := by
  intro K hK
  obtain ⟨m, ⟨hm, hi⟩, he⟩ := mem_classes.mp hK
  exact mem_classes.mpr ⟨m, ⟨fun i => hs (hm i), hi⟩, he⟩

/-- The rational logarithmic space of a class grows with the root set. -/
lemma rationalU_mono (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Fintype I] (N : ℕ) (hs : S' ⊆ S)
    (n : ℕ) (J : Submodule ℤ (I → ℤ)) : rationalU F N S' n J ≤ rationalU F N S n J := by
  apply Submodule.span_mono
  rintro g ⟨m, ⟨hm, hi⟩, he, hg⟩
  exact ⟨m, ⟨fun i => hs (hm i), hi⟩, he, hg⟩

/-- The bases of the class `J` in `S'` are the bases of `J` in `S` contained in `S'`. -/
private lemma filter_bases (hs : S' ⊆ S) :
    (basesIn S n J).filter (· ⊆ S') = basesIn S' n J := by
  ext D
  rw [Finset.mem_filter, mem_basesIn, mem_basesIn, mem_rootBases, mem_rootBases]
  constructor
  · rintro ⟨⟨⟨m, ⟨_, hi⟩, he⟩, hl⟩, hd⟩
    refine ⟨⟨m, ⟨fun i => hd ?_, hi⟩, he⟩, hl⟩
    exact show m i ∈ (D : Set (I → ℤ)) from he ▸ Set.mem_range_self i
  · rintro ⟨⟨m, ⟨hm, hi⟩, he⟩, hl⟩
    refine ⟨⟨⟨m, ⟨fun i => hs (hm i), hi⟩, he⟩, hl⟩, fun β hβ => ?_⟩
    obtain ⟨i, rfl⟩ := he.symm ▸ (show β ∈ (D : Set (I → ℤ)) from hβ)
    exact hm i

/-- Values of the rational coefficients on the basis and against tests, with and
without the rank sign. -/
theorem rationalRhoEvaluation : RationalRhoEvaluationStatement.{u,v,w,z,s} := by
  intro A L T _ _ r ι B F _ _ _ _ _ I _ N hN S n J b
  obtain ⟨_, _, h⟩ := rationalSpaceLaws F I N hN
  let hb := fun i => ((h S n J).2.1 (b i)).1
  refine ⟨hb, fun i => ?_⟩
  have he : rationalRhoJ F N L r B S n J b hb (B i) =
      (⟨_, hb i⟩ : rationalU F N S n J) ⊗ₜ[ℂ] (orbitalAnn L r).mkQ (B i) := by
    rw [rationalRhoJ, Module.Basis.constr_basis]
  refine ⟨he,fun f => ⟨?_,?_⟩⟩
  · rw [he]
    rfl
  · rw [LinearMap.smul_apply, he]
    unfold orbitalAnn
    rw [map_smul, LinearMap.smul_apply, map_smul]
    exact smul_comm ((-1 : ℂ)^n) ((B i).val (r f)) (germ F I (rationalClassSum F N S n J (b i)))

/-- Restriction to a subset of the roots: monotonicity of classes and spaces, equality
for the roots of the lattice, vanishing for an absent class, and projection. -/
theorem rationalRhoClassProjection : RationalRhoClassProjectionStatement.{u,v,w,z,s,w'} := by
  intro A L T _ _ r T' _ _ r' hr ι B F _ _ _ _ _ I _ N hN S S' hs n J b b' hbb hb hb'
  obtain ⟨_, _, h⟩ := rationalSpaceLaws F I N hN
  have he (i) : rationalClassSum F N S' n J (b' i) = rationalClassSum F N S n J (b i) := by
    rw [rationalClassSum, ← filter_bases hs, Finset.sum_filter, rationalClassSum]
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [hbb i D hD]
    split <;> simp
  refine ⟨classes_mono hs n, ?_, ?_, rationalU_mono F N hs n J, orbitalAnn_le L hr, ?_⟩
  · rintro rfl
    exact (h S n J).2.2.2.1 J (le_refl _)
  · intro hn
    have hnil : basesIn S' n J = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun hD => hn (nonempty_basesIn.mpr hD))
    apply B.ext
    intro i
    have hz : (⟨_, hb i⟩ : rationalU F N S n J) = 0 := by
      apply Subtype.ext
      change germ F I (rationalClassSum F N S n J (b i)) = 0
      rw [← he i, rationalClassSum, hnil, Finset.sum_empty, map_zero]
    rw [rationalRhoJ, Module.Basis.constr_basis, hz, TensorProduct.zero_tmul, LinearMap.zero_apply]
  · intro π
    apply B.ext
    intro i
    rw [LinearMap.comp_apply, rationalRhoJ, Module.Basis.constr_basis,
      rationalRhoJ, Module.Basis.constr_basis]
    dsimp only [π]
    rw [TensorProduct.map_tmul]
    refine congrArg (fun u : rationalU F N S n J => u ⊗ₜ[ℂ] (orbitalAnn L r).mkQ (B i)) ?_
    exact Subtype.ext (congrArg (germ F I) (he i))

/-- In rank zero with identity restriction the coefficient is `γ ↦ 1 ⊗ γ̄`. -/
theorem rationalRhoEmpty : RationalRhoEmptyStatement.{u,v,z,s} := by
  intro A L ι B F _ _ _ _ _ I _ N hN S b hb0 hb r
  obtain ⟨_, _, h⟩ := rationalSpaceLaws F I N hN
  have hu : 1 ∈ rationalU F N S 0 ⊥ := by
    rw [(h S 0 ⊥).2.2.2.2.1]
    exact Submodule.subset_span rfl
  refine ⟨eq_bot_iff.mpr ?_, hu, ?_⟩
  · intro δ hδ
    change (orbitalTest L r).flip δ = 0 at hδ
    change δ = 0
    exact Subtype.ext (LinearMap.ext fun f => DFunLike.congr_fun hδ f)
  let d := (TensorProduct.mk ℂ (rationalU F N S 0 ⊥) _ ⟨1,hu⟩) ∘ₗ (orbitalAnn L r).mkQ
  suffices h : rationalRhoJ F N L r B S 0 ⊥ b hb = d from fun γ => DFunLike.congr_fun h γ
  apply B.ext
  intro i
  rw [rationalRhoJ, Module.Basis.constr_basis]
  refine congrArg (fun u : rationalU F N S 0 ⊥ => u ⊗ₜ[ℂ] (orbitalAnn L r).mkQ (B i)) ?_
  apply Subtype.ext
  change germ F I (rationalClassSum F N S 0 ⊥ (b i)) = 1
  have he : rationalClassSum F N S 0 ⊥ (b i) = 1 := by
    rw [rationalClassSum, basesIn_zero S, Finset.sum_singleton, hb0]
    ext t
    simp
  rw [he]
  rfl

/-- The evaluation, projection and rank zero laws of the rational orbital coefficients. -/
theorem rationalRhoLaws : RationalRhoLawsStatement.{u,v,w,z,s,w'} :=
  ⟨rationalRhoEvaluation, rationalRhoClassProjection, rationalRhoEmpty⟩

end Langlands.Stabilization.Local.Weighted.Expansions
