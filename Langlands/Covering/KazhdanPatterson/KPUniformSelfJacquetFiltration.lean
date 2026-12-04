import Langlands.Covering.KazhdanPatterson.KPUniformWeylCosets
import Langlands.Covering.KazhdanPatterson.CoverCuspidalInputStatements
import Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics
import Langlands.Representation.Filtration.ZeroFactorDeletionProof

/-! # The uniform self-Jacquet filtration indexed by block permutations -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- In the root-subset presentation, the canonical lift of a block permutation
normalizes the uniform covered Levi. -/
theorem kpUniformPermutationLift_normalizes_standard (e : Equiv.Perm (Fin m)) (x : σ.Extension) :
    x ∈ kpStandardLevi σ I ↔
      (kpUniformPermutationLift hd σ e)⁻¹ * x * kpUniformPermutationLift hd σ e ∈
        kpStandardLevi σ I := by
  rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]
  exact kpUniformPermutationLift_normalizes hd σ e x

set_option maxHeartbeats 1500000 in
/-- The self-Jacquet module of a cuspidal induction from the uniform covered Levi
has a filtration with one conjugate for each ordering of the blocks. -/
theorem kpUniformSelfJacquetFullFiltration
    (hgeo : KPLeviCuspidalGeometricLemmaStatement.{u})
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let hI : I ⊆ Finset.univ := Finset.subset_univ _
    let V := (kpLeviJacquet σ D hn hI).obj ((kpLeviInduction σ D hn hI).obj A)
    ∃ (l : ℕ) (s : ObjectRepFiltration V.obj l) (ρ : Fin l ≃ Equiv.Perm (Fin m)),
      ∀ j, Nonempty (s.smoothGradedObject j ≅
        (conjugationFunctor (kpUniformPermutationLift hd σ (ρ j))
          (kpUniformPermutationLift_normalizes_standard hd σ (ρ j))).obj A) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let hI : I ⊆ Finset.univ := Finset.subset_univ _
  let V := (kpLeviJacquet σ D hn hI).obj ((kpLeviInduction σ D hn hI).obj A)
  obtain ⟨l, s, full, g, hfull, hproper, hinj, hsurj⟩ :=
    hgeo F (m * d) n σ D hn I I Finset.univ hI hI A hA
  have hzero (i : Fin l) (hi : i ∉ full) : Subsingleton (s.gradedRepresentation i) := by
    rcases hproper i hi with h | ⟨J, hJ, hcard, _⟩
    · exact h
    · exact ((Finset.card_lt_card hJ).ne hcard).elim
  let w := kpUniformPermutationLift hd σ
  have hw (e : Equiv.Perm (Fin m)) : w e ∈ kpStandardLevi σ Finset.univ := by
    rw [kpStandardLevi_univ]
    exact Subgroup.mem_top _
  have hwW (e : Equiv.Perm (Fin m)) : KPWeylAssociate σ I I (w e) :=
    ⟨(B).blockPermutation e, projection_kpUniformPermutationLift hd σ e⟩
  have hclass (e : Equiv.Perm (Fin m)) :
      ∃ j : {i : Fin l // i ∈ full}, (g j.val)⁻¹ * w e ∈ kpStandardLevi σ I := by
    obtain ⟨j, hj, hj'⟩ := hsurj (w e) (hw e) (hwW e)
      (kpUniformPermutationLift_normalizes_standard hd σ e)
    exact ⟨⟨j, hj⟩, hj'⟩
  let point (e : Equiv.Perm (Fin m)) := (hclass e).choose
  have hpoint (e : Equiv.Perm (Fin m)) :
      (g (point e).val)⁻¹ * w e ∈ kpStandardLevi σ I := (hclass e).choose_spec
  have hpoint_bij : Function.Bijective point := by
    constructor
    · intro e f hef
      have h := (kpStandardLevi σ I).mul_mem ((kpStandardLevi σ I).inv_mem (hpoint e))
        (hpoint f)
      rw [← hef] at h
      have heq : ((g (point e).val)⁻¹ * w e)⁻¹ * ((g (point e).val)⁻¹ * w f) =
          (w e)⁻¹ * w f := by group
      rw [heq, kpStandardLevi, kpRootShape_leviRootSubsetEquiv] at h
      exact (kpUniformPermutationLift_inv_mul_mem_iff hd σ e f).mp h
    · rintro ⟨j, hj⟩
      obtain ⟨_, hg, hgj, _⟩ := hfull j hj
      obtain ⟨e, he⟩ := exists_kpUniformPermutationLift_inv_mul_mem hd σ (g j) hg hgj
      refine ⟨e, Subtype.ext (hinj _ (point e).property j hj ?_)⟩
      have h := (kpStandardLevi σ I).mul_mem (hpoint e) ((kpStandardLevi σ I).inv_mem he)
      have heq : ((g (point e).val)⁻¹ * w e) * ((g j)⁻¹ * w e)⁻¹ =
          (g (point e).val)⁻¹ * g j := by group
      rwa [heq] at h
  let p := Equiv.ofBijective point hpoint_bij
  obtain ⟨k, a, t, ht⟩ := ObjectRepFiltration.zeroFactorDeletionTheorem
    ℂ (kpStandardLevi σ I) V.obj l s (fun j => j ∈ full) hzero
  let ρ := a.trans p.symm
  refine ⟨k, t, ρ, fun i => ?_⟩
  obtain ⟨_, _, hgi, ⟨ψ⟩⟩ := hfull (a i).val (a i).property
  have hp : point (ρ i) = a i := p.apply_symm_apply (a i)
  have hh := hpoint (ρ i)
  rw [hp] at hh
  have hInv : (w (ρ i))⁻¹ * g (a i).val ∈ kpStandardLevi σ I := by
    simpa only [mul_inv_rev, inv_inv] using (kpStandardLevi σ I).inv_mem hh
  obtain ⟨φ⟩ := ht i
  let eφ : t.smoothGradedObject i ≅ s.smoothGradedObject (a i).val :=
    SmoothRep.mkIso (show (t.smoothGradedObject i).representation.Equiv
      (s.smoothGradedObject (a i).val).representation from φ)
  exact ⟨eφ ≪≫ ψ ≪≫
    conjugationFunctorObjIsoOfInvMulMem (kpUniformPermutationLift_normalizes_standard hd σ (ρ i))
      hgi hInv A⟩

end Langlands.KazhdanPatterson
