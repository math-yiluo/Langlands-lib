import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryRays
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLinearVolume

/-! # Length and area of signed bases on a single matrix entry -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair

open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup SelfDualBlocks
  Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis RootFourier
  SmoothModel Module LinearSL2 MatrixFrame Langlands.LocalFactor Langlands.LocalFactor.Archimedean
  ArchimedeanFactors
open scoped NNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {n : ℕ} {K : Type} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R completeLabel) (hu : R.toUnits = MonoidHom.id _)
  (hd : R.dagger = AlgebraInvolution.ofStar)
  (T : LinearDirections P.pair n) (hT : ∀ i j, T.ray i j = P.entryRay i j)
  {i j : Fin n}

include hu hd in
theorem entry_weyl_compact (h : i ≠ j) : (embed (K := K) h).toMonoidHom sl2Weyl ∈ R.maximalCompact := by
  rw [R.mem_maximalCompact_iff_dagger_mul_self,hu,hd]
  apply embed_unitary h
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [sl2Weyl,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]

/-- Signed field coordinates parametrizing the entire exponential basis on an entry ray. -/
def IsSignedEntryBasis (B : EntryFrame P.pair (read 1)) (h : i ≠ j) {m : ℕ} (z : Fin m → K) : Prop :=
    Function.Injective z ∧ (∀ k, z k ≠ 0) ∧
      SignedEntries (fun b : Bool => if b then RCLike.imLm else RCLike.reLm) z ∧
      B.bases.rayBasisExp (P.pair.raySpace (P.entryRay i j)) =
        Set.range fun k => embed h (sl2Upper (z k))

include hu hd hT in
/-- Read all the exponential basis vectors on the ray in the field coordinate. -/
theorem entry_basis (B : EntryFrame P.pair (read 1)) (h : i ≠ j) {m : ℕ} (hm : finrank ℝ K = m) :
    ∃ z : Fin m → K, P.IsSignedEntryBasis B h z := by
  let β := P.entryWeight i j
  have hf := (P.entryEquiv hu hd T hT h).finrank_eq.trans hm
  rw [P.entry_raySpace hu hd T hT h] at hf
  let e := finCongr hf.symm
  let l : Fin m → RootBases.Index P.pair := fun k => ⟨β,e k⟩
  have hl : Function.Injective l := fun _ _ eq => e.injective (Sigma.mk.inj_iff.mp eq).2.eq
  let X := B.bases.vector ∘ l
  let z : Fin m → K := fun k => X k i j
  have hx (k) : X k ∈ P.pair.raySpace (P.entryRay i j) := by
    rw [P.entry_raySpace hu hd T hT h]
    exact (B.bases.basis β (e k)).property
  have hz (k) : X k = Matrix.single i j (z k) := (P.mem_entry_raySpace hu hd T hT h _).mp (hx k)
  have hexp (k) (Y : R.lieAlgebra) (he : Y.val = X k) : R.exp Y = embed h (sl2Upper (z k)) := by
    apply Units.ext
    have ht := R.coe_toUnits_exp Y
    rw [hu,MonoidHom.id_apply,he,hz,exp_single h] at ht
    exact ht.trans (embed_upper h _).symm
  refine ⟨z,?_,?_,?_,?_⟩
  · intro a b hab
    apply hl
    apply B.bases.independent.injective
    change X a = X b
    rw [hz,hz,hab]
  · intro k he
    apply B.bases.independent.ne_zero (l k)
    change X k = 0
    rw [hz,he,Matrix.single_zero]
  · apply (B.signed.comp hl).of_abs
    intro b
    refine ⟨(i,j,b),fun k => ?_⟩
    rw [read_eq]
    cases b <;> simp [z,X]
  · ext g
    constructor
    · rintro ⟨Y,⟨⟨α,t⟩,he⟩,hy,rfl⟩
      have ha : α = β := by
        by_contra hn
        rw [P.entry_raySpace hu hd T hT h,← he] at hy
        exact B.bases.independent.ne_zero ⟨α,t⟩ (Submodule.disjoint_def.mp
          (P.pair.iSupIndep_rootSpace.pairwiseDisjoint hn) _ (B.bases.basis α t).property hy)
      subst α
      obtain ⟨k,rfl⟩ := e.surjective t
      exact ⟨k,(hexp k Y he.symm).symm⟩
    · rintro ⟨k,rfl⟩
      let Y : R.lieAlgebra := ⟨X k,ArchimedeanGLFactor.mem_glLie R hu _⟩
      exact ⟨Y,⟨l k,rfl⟩,hx k,hexp k Y rfl⟩

private theorem area {z : Fin 2 → ℂ} (hn : ∀ k, z k ≠ 0)
    (hs : SignedEntries (fun b : Bool => if b then RCLike.imLm else RCLike.reLm) z) :
    OppositeImages.unsignedArea (z 0) (z 1) = 1 := by
  have r (k) (hk : (z k).re ≠ 0) : |(z k).re| = 1 ∧ ∀ l, (z l).re ≠ 0 → l = k := hs false k hk
  have t (k) (hk : (z k).im ≠ 0) : |(z k).im| = 1 ∧ ∀ l, (z l).im ≠ 0 → l = k := hs true k hk
  have ne (k) : (z k).re ≠ 0 ∨ (z k).im ≠ 0 := by
    by_contra! h
    exact hn k (Complex.ext h.1 h.2)
  unfold OppositeImages.unsignedArea
  rcases ne 0 with h|h
  · have he : (z 1).re = 0 := by by_contra ha; exact one_ne_zero ((r _ h).2 _ ha)
    have hf := (ne 1).resolve_left (not_not.mpr he)
    rw [he,zero_mul,sub_zero,abs_mul,(r _ h).1,(t _ hf).1,mul_one]
  · have he : (z 1).im = 0 := by by_contra ha; exact one_ne_zero ((t _ h).2 _ ha)
    have hf := (ne 1).resolve_right (not_not.mpr he)
    rw [he,mul_zero,zero_sub,abs_neg,abs_mul,(r _ hf).1,(t _ h).1,mul_one]

variable {r d c : ℝ≥0} {hc : 0 < c} {m : ℕ+}

/-- The signed real entry has length one in the two-coordinate homomorphism. -/
theorem real_entry_volume {a : ℝˣ} {X : RealBlocks}
    (B : EntryFrame (glRealComplete n).pair (read 1)) (h : i ≠ j) :
    let P := glRealComplete n
    let α := P.entryRay i j
    B.bases.VectorVolume r (P.pair.raySpace (-α)) (P.pair.rayExp (-α)) (P.pair.rayExp α) d
      ⟨[(m,.real a c hc X)]⟩ ↔ c = d * r := by
  let P := glRealComplete n
  let T := glRealDirections n
  obtain ⟨z,_,hn,hs,hz⟩ := P.entry_basis rfl rfl T (fun _ _ => rfl) B h.symm (finrank_self ℝ)
  have he := P.entry_images rfl rfl T (fun _ _ => rfl) h.symm
  rw [P.entryRay_swap i j,neg_neg] at he
  rw [P.entryRay_swap i j] at hz
  have hk := entry_weyl_compact (K := ℝ) (R := glReal n) rfl rfl h.symm
  have hl : |z 0| = 1 := (hs false 0 (hn 0)).1
  dsimp only
  rw [RootBases.VectorVolume.real_iff he hk hz,hl,mul_one]
  norm_cast

/-- The signed complex entry has area one and the trace measure contributes two. -/
theorem complex_entry_volume {a : ℂˣ} {X : ComplexBlocks}
    (B : EntryFrame (glComplexComplete n).pair (read 1)) (h : i ≠ j) :
    let P := glComplexComplete n
    let α := P.entryRay i j
    B.bases.VectorVolume r (P.pair.raySpace (-α)) (P.pair.rayExp (-α)) (P.pair.rayExp α) d
      ⟨[(m,.complex a c hc X)]⟩ ↔ c * 2 = d * r ^ 2 := by
  let P := glComplexComplete n
  let T := glComplexDirections n
  obtain ⟨z,hi,hn,hs,hz⟩ := P.entry_basis rfl rfl T (fun _ _ => rfl) B h.symm Complex.finrank_real_complex
  have he := P.entry_images rfl rfl T (fun _ _ => rfl) h.symm
  rw [P.entryRay_swap i j,neg_neg] at he
  rw [P.entryRay_swap i j] at hz
  have hk := entry_weyl_compact (K := ℂ) (R := glComplex n) rfl rfl h.symm
  dsimp only
  rw [RootBases.VectorVolume.complex_iff he hk hi hz,area hn hs,mul_one]
  norm_cast

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair
