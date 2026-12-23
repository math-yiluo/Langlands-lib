import Langlands.Endoscopy.Weighted.LeviBlock
import Langlands.Endoscopy.Weighted.CentralizerWeight

/-! # The weight and mass at the base Levi of a measured block -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MeasureTheory GMFamily Classical

universe u v w x y
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonempty collection projects to a single point with volume one in
the zero space. -/
theorem projectedWeight_bot {I : Type*} [Finite I] [Nonempty I] (Y : I → E) :
    projectedWeight ⊥ Y = 1 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let V := (⊥ : Submodule ℝ E)
  let b := stdOrthonormalBasis ℝ V
  have hb : parallelepiped b = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    exact (mem_parallelepiped_iff _ _).mpr ⟨0, ⟨le_rfl, zero_le_one⟩, Subsingleton.elim _ _⟩
  have hv := b.volume_parallelepiped
  rw [hb] at hv
  have hh : convexHull ℝ (Set.range fun i => V.orthogonalProjectionOnto (Y i)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => subset_convexHull ℝ _ ?_
    exact ⟨Classical.arbitrary I, Subsingleton.elim _ _⟩
  change (volume (convexHull ℝ (Set.range fun i => V.orthogonalProjectionOnto (Y i)))).toReal = 1
  rw [hh, hv, ENNReal.toReal_one]

/-- At a chamber of the base Levi there is no relative volume factor. -/
theorem leviFaceWeight_self {R Q : Finset E} {a : Submodule ℝ E} (hr : IsRootSet R)
    (hq : Q ∈ faces R a) (Y : Finset E → a) : leviFaceWeight R a a Y Q = 1 := by
  obtain ⟨p, hp, rfl⟩ := mem_faces_iff.mp hq
  obtain ⟨S, hs, hps⟩ := exists_parabolic_posSet_subset hr hp
  have : Nonempty {S : parabolics R a // posSet R p ⊆ S.val} := ⟨⟨⟨S, hs⟩, hps⟩⟩
  unfold leviFaceWeight
  rw [Submodule.inf_orthogonal_eq_bot, projectedWeight_bot]

namespace HeightBlock
variable {a : Submodule ℝ E} (B : HeightBlock.{u,v,w} a)

/-- Sum of the class integrals of the density alone. -/
def mass : ℂ := ∑ c, ∫ t, B.f c t ∂B.ν c

omit [FiniteDimensional ℝ E] in
theorem mass_product (C : HeightBlock.{u,x,y} a) (hb : ∀ c, SFinite (B.ν c))
    (hc : ∀ c, SFinite (C.ν c)) : (B.product C).mass = B.mass * C.mass := by
  change (∑ c : B.C × C.C, ∫ t, B.f c.1 t.1 * C.f c.2 t.2 ∂(B.ν c.1).prod (C.ν c.2)) = _
  rw [Fintype.sum_prod_type, mass, mass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := hb i
  have := hc j
  exact integral_prod_mul (B.f i) (C.f j)

/-- A support criterion for a nonzero unweighted sum. -/
def PositiveMassSupport : Prop :=
  (∀ c, ∀ᵐ t ∂B.ν c, 0 ≤ (B.f c t).re) ∧
  ∃ c, 0 < B.ν c (Function.support fun t => (B.f c t).re)

omit [FiniteDimensional ℝ E] in
theorem mass_re_pos (hi : ∀ c, Integrable (B.f c) (B.ν c)) (hp : B.PositiveMassSupport) :
    0 < B.mass.re := by
  change 0 < Complex.reCLM (∑ c, ∫ t, B.f c t ∂B.ν c)
  rw [map_sum]
  refine Finset.sum_pos' (fun c _ => ?_) ?_
  · rw [← Complex.reCLM.integral_comp_comm (hi c)]
    exact integral_nonneg_of_ae (hp.1 c)
  · obtain ⟨c, hc⟩ := hp.2
    refine ⟨c, Finset.mem_univ _, ?_⟩
    rw [← Complex.reCLM.integral_comp_comm (hi c)]
    exact (integral_pos_iff_support_of_nonneg_ae (hp.1 c) (hi c).re).mpr hc

end HeightBlock

namespace LeviBlock
variable {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {D : LeviSpaces ι E} {T : LeviRootRow D ⊤} (B : LeviBlock.{u,v,w} T)

theorem value_bot : B.value ⊥ = B.block.mass := by
  obtain ⟨Q, hQ, he⟩ := exists_face T ⊥
  rw [← B.descends ⊥ le_top Q hQ he]
  simp only [HeightBlock.faceValue, HeightBlock.faceTerm, leviFaceWeight_self T.root hQ,
    Complex.ofReal_one, one_mul, HeightBlock.mass]

theorem integrable_density (c : B.block.C) : Integrable (B.block.f c) (B.block.ν c) := by
  obtain ⟨Q, hQ, he⟩ := exists_face T ⊥
  have hi := B.admissible.integrable Q hQ c
  have hf : B.block.faceTerm T.R (D.flat ⊥) Q c = B.block.f c := by
    funext t
    simp only [HeightBlock.faceTerm, leviFaceWeight_self T.root hQ, Complex.ofReal_one, one_mul]
  rwa [he, hf] at hi

theorem value_bot_ne_zero (hp : B.block.PositiveMassSupport) : B.value ⊥ ≠ 0 := by
  rw [B.value_bot]
  intro h
  have hn := B.block.mass_re_pos B.integrable_density hp
  rw [h, Complex.zero_re] at hn
  exact lt_irrefl _ hn

theorem product_bot (C : LeviBlock.{u,x,y} T) (ht : HasRows T) :
    (B.product C ht).value ⊥ = B.value ⊥ * C.value ⊥ := by
  rw [value_bot, B.value_bot, C.value_bot]
  exact B.block.mass_product C.block B.admissible.sfinite C.admissible.sfinite

end LeviBlock
end Langlands.Endoscopy.Weighted
