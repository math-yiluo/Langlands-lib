import Langlands.Endoscopy.Generic.TensorGerm
import Langlands.Endoscopy.Generic.ExternalTraceProof
import Langlands.Endoscopy.Tempered.GermDilationProof
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPi

/-! # Tensor expansion in a pair of local charts -/

noncomputable section
open scoped Topology Classical
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory

universe g h i j v w o p k l

private theorem localTensors {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] {G : Type g} {H : Type h} [TopologicalSpace G] [TopologicalSpace H]
    [T2Space G] [T2Space H] (e : OpenPartialHomeomorph Y G) (e' : OpenPartialHomeomorph Z H)
    {V : Set Y} {W : Set Z} (φ : SchwartzBruhat (Y × Z)) (b : SchwartzBruhat (G × H))
    (h : Function.support φ ⊆ V ×ˢ W) (hc : InChart (e.prod e') φ b) :
    ∃ (n : ℕ) (f : Fin n → SchwartzBruhat Y) (g : Fin n → SchwartzBruhat Z)
      (u : Fin n → SchwartzBruhat G) (v : Fin n → SchwartzBruhat H),
      (∀ i, Function.support (f i) ⊆ V ∧ InChart e (f i) (u i)) ∧
      (∀ i, Function.support (g i) ⊆ W ∧ InChart e' (g i) (v i)) ∧
      φ = ∑ i, SchwartzBruhat.tensor (f i) (g i) ∧
      ∀ y : G × H, b y = ∑ i, u i y.1 * v i y.2 := by
  let U := Prod.fst '' Function.support φ
  let T := Prod.snd '' Function.support φ
  have hk := Hecke.TestFunction.isCompact_support φ
  have ho := φ.continuous.isOpen_support
  have hU : IsClopen U := ⟨(hk.image continuous_fst).isClosed, isOpenMap_fst _ ho⟩
  have hT : IsClopen T := ⟨(hk.image continuous_snd).isClosed, isOpenMap_snd _ ho⟩
  obtain ⟨n, f₀, g₀, h₀⟩ := SchwartzBruhat.exists_tensor_expansion φ
  let f := fun i => SchwartzBruhat.cutoff hU (f₀ i)
  let g := fun i => SchwartzBruhat.cutoff hT (g₀ i)
  have hf (i) : Function.support (f i) ⊆ V ∩ e.source := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := SchwartzBruhat.mem_of_cutoff_ne_zero hU (f₀ i) hx
    exact ⟨(h hp).1, (hc.1 hp).1⟩
  have hg (i) : Function.support (g i) ⊆ W ∩ e'.source := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := SchwartzBruhat.mem_of_cutoff_ne_zero hT (g₀ i) hx
    exact ⟨(h hp).2, (hc.1 hp).2⟩
  choose u hu using fun i => GermDilation.transport e (f i) ((hf i).trans Set.inter_subset_right)
  choose v hv using fun i => GermDilation.transport e' (g i) ((hg i).trans Set.inter_subset_right)
  have eq (x : Y) (y : Z) : φ (x, y) = ∑ i, f i x * g i y := by
    by_cases hx : x ∈ U
    · by_cases hy : y ∈ T
      · simpa only [f, g, SchwartzBruhat.cutoff_apply, Set.indicator_of_mem hx,
          Set.indicator_of_mem hy] using h₀ x y
      · have : φ (x, y) = 0 := not_ne_iff.mp fun hn => hy ⟨(x,y), hn, rfl⟩
        simp [g, SchwartzBruhat.cutoff_apply, hy, this]
    · have : φ (x, y) = 0 := not_ne_iff.mp fun hn => hx ⟨(x,y), hn, rfl⟩
      simp [f, SchwartzBruhat.cutoff_apply, hx, this]
  refine ⟨n, f, g, u, v, fun i => ⟨(hf i).trans Set.inter_subset_left, hu i⟩,
    fun i => ⟨(hg i).trans Set.inter_subset_left, hv i⟩, ?_, ?_⟩
  · ext ⟨x,y⟩
    simp only [Submodule.coe_sum, Finset.sum_apply]
    exact eq x y
  · rintro ⟨x,y⟩
    by_cases ht : (x,y) ∈ (e.prod e').target
    · obtain ⟨a, ha, rfl⟩ := e.surjOn ht.1
      obtain ⟨d, hd, rfl⟩ := e'.surjOn ht.2
      refine (hc.2.2 (a,d) ⟨ha,hd⟩).trans ((eq a d).trans ?_)
      exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·)
        ((hu i).2.2 a ha).symm ((hv i).2.2 d hd).symm
    · have hb : b (x,y) = 0 := not_ne_iff.mp fun hn => ht (hc.2.1 hn)
      rw [hb]
      symm
      apply Finset.sum_eq_zero
      intro i _
      exact not_ne_iff.mp fun hn => ht ⟨(hu i).2.1 (left_ne_zero_of_mul hn),
        (hv i).2.1 (right_ne_zero_of_mul hn)⟩

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {Y Z : Type} [AddCommGroup Y] [Module F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [T2Space Y]
    [AddCommGroup Z] [Module F Z]
    [TopologicalSpace Z] [IsModuleTopology F Z] [T2Space Z]

private theorem homogeneousTensor (D : Distribution Y) (E : Distribution Z) (m n : ℕ)
    (hD : SquareHomogeneous F D m) (hE : SquareHomogeneous F E n) :
    SquareHomogeneous F (Distribution.tensor D E) (m+n) := by
  intro t φ
  obtain ⟨N, a, b, rfl⟩ := Distribution.TensorProductProof.exists_eq_sum_tensor φ
  rw [map_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : scalarDilation (t ^ 2) (SchwartzBruhat.tensor (a i) (b i)) =
      SchwartzBruhat.tensor (scalarDilation (t ^ 2) (a i)) (scalarDilation (t ^ 2) (b i)) := rfl
  rw [h, Distribution.tensor_apply_tensor, Distribution.tensor_apply_tensor, hD, hE, pow_add]
  ring

end

section
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
    {I : Type i} {J : Type j} {O : Type o} {P : Type p} [Fintype O] [Fintype P]

private def germSum (D : CharacterGerm.{i,0,o,k} I Y O) (a : I) : Distribution Y :=
  (∑ r, D.coeff a r • D.regular r) + ∑ b, D.lowerCoeff a b • D.lower b

omit [T2Space Y] in
private theorem germSum_apply (D : CharacterGerm.{i,0,o,k} I Y O) (a : I)
    (φ : SchwartzBruhat Y) :
    germSum D a φ = (∑ r, D.coeff a r * D.regular r φ) +
      ∑ b, D.lowerCoeff a b * D.lower b φ := by
  simp only [germSum, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

private theorem germSum_tensor (D : CharacterGerm.{i,0,o,k} I Y O)
    (E : CharacterGerm.{j,0,p,l} J Z P) (a : I) (b : J)
    (φ : SchwartzBruhat Y) (ξ : SchwartzBruhat Z) :
    germSum (tensorGermData D E) (a,b) (SchwartzBruhat.tensor φ ξ) =
      germSum D a φ * germSum E b ξ := by
  simp only [germSum_apply, tensorGermData, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Distribution.tensor_apply_tensor, add_mul, mul_add]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, mul_mul_mul_comm]
  ring

end

set_option maxHeartbeats 600000 in
/-- The product formula for local character germs, with the actual product Fourier transform. -/
theorem tensorGerm : TensorGermStatement.{g,h,i,j,v,w,o,p,k,l} := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ _ μ _ H _ _ _ _ _ _ _ _ _ ν _
    I J π σ adm irr O P _ _ A B
  let := t2Space_of_finiteDimensional F A.Y
  let := t2Space_of_finiteDimensional F B.Y
  let := secondCountableTopology_of_finiteDimensional F A.Y
  let := secondCountableTopology_of_finiteDimensional F B.Y
  let := IsModuleTopology.isTopologicalAddGroup F A.Y
  let := IsModuleTopology.isTopologicalAddGroup F B.Y
  let := locallyCompactSpace_of_finiteDimensional F A.Y
  let := locallyCompactSpace_of_finiteDimensional F B.Y
  let β := prodBilinForm A.β B.β
  have hs : β.IsSymm :=
    ⟨fun x y => by simp only [β, prodBilinForm_apply, A.symm.eq x.1 y.1, B.symm.eq x.2 y.2]⟩
  have hn : β.Nondegenerate := by
    refine ⟨fun x hx => Prod.ext (A.nondeg.1 x.1 fun c => ?_) (B.nondeg.1 x.2 fun c => ?_),
      fun y hy => Prod.ext (A.nondeg.2 y.1 fun c => ?_) (B.nondeg.2 y.2 fun c => ?_)⟩
    · simpa [β, prodBilinForm_apply] using hx (c, 0)
    · simpa [β, prodBilinForm_apply] using hx (0, c)
    · simpa [β, prodBilinForm_apply] using hy (c, 0)
    · simpa [β, prodBilinForm_apply] using hy (0, c)
  let d : AdditiveHaarMeasure (A.Y × B.Y) :=
    ⟨A.dY.measure.prod B.dY.measure, inferInstance, inferInstance⟩
  refine ⟨hs, hn, d, rfl, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩
    obtain ⟨V, hV, ha⟩ := A.germ a
    obtain ⟨W, hW, hb⟩ := B.germ b
    refine ⟨V ×ˢ W, prod_mem_nhds hV hW, ?_⟩
    intro φ y hφ hy
    obtain ⟨N, f, g, u, v, hf, hg, eq, ey⟩ := localTensors A.e B.e φ y hφ hy
    refine (externalTrace μ ν y u v ey (π.rep a) (σ.rep b) (π.adm a) (σ.adm b) (adm a b)).trans ?_
    rw [← germSum_apply, eq, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hT : pairingFourierSB ψ hs hn d (SchwartzBruhat.tensor (f i) (g i)) =
        SchwartzBruhat.tensor (pairingFourierSB ψ A.symm A.nondeg A.dY (f i))
          (pairingFourierSB ψ B.symm B.nondeg B.dY (g i)) := by
      ext x
      exact bicharacterFourier_prodBilinForm ψ A.β B.β A.dY.measure B.dY.measure (f i) (g i) x
    rw [hT, germSum_tensor, germSum_apply, germSum_apply,
      ha (f i) (u i) (hf i).1 (hf i).2, hb (g i) (v i) (hg i).1 (hg i).2]
  · intro a
    exact homogeneousTensor _ _ _ _ (A.reg a.1) (B.reg a.2)
  · rintro (b | b | b)
    · exact homogeneousTensor _ _ _ _ (A.lower b.1) (B.reg b.2)
    · exact homogeneousTensor _ _ _ _ (A.reg b.1) (B.lower b.2)
    · exact homogeneousTensor _ _ _ _ (A.lower b.1) (B.lower b.2)

end Langlands.Endoscopy.Generic
