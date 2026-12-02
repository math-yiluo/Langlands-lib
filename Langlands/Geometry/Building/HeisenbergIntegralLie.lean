import Langlands.Geometry.Building.MultipliableRootAdaptedChart
import Langlands.GroupScheme.Rational.RingEquivBaseChange
import Langlands.GroupScheme.IntegralModel.GenericCoordinateDenominator

/-! # Lie lattices of integral root groups in Heisenberg coordinates -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building.ParahoricBuildingData (transposeUnit transposeUnit_val
  matrixVec_transpose)

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G U U₂ : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom U.X.hom]
    {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    {C : DoubleRootCommutatorPairing i a hj hj₂} {N : HeisenbergNormalForm C} {d m : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤))}
    {e₂ : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤))}
    (he : IsNaturalVectorCoordinates e) (he₂ : IsNaturalVectorCoordinates e₂)
    (hb : IsBilinearVectorPairing e e₂ N.cocycle)

variable {R : Type u} [CommRing R] [IsDomain R] [Algebra R k] [IsFractionRing R k]
    (M : IntegralModel R k U)

/-- The integral points of a model are stable under the unit action of weights one and two
in the vector and central coordinates of the Heisenberg chart. -/
def HasIntegralUnitScalings : Prop :=
  ∀ c : Rˣ, ∀ g ∈ M.integralPoints, ∃ g' ∈ M.integralPoints,
    ratVec he he₂ hb g' = algebraMap R k (c : R) • ratVec he he₂ hb g ∧
    ratCenter he he₂ hb g' = algebraMap R k (c : R) ^ 2 • ratCenter he he₂ hb g

omit [IsDomain R] [IsFractionRing R k] in
private theorem self_integrality (z : k) :
    algebraMap k k z ∈ Set.range (algebraMap R k) ↔ z ∈ Set.range (algebraMap R k) := by simp

omit [IsAffineHom U.X.hom] in
private theorem extend_self_surjective : Function.Surjective (rationalExtend k k U) :=
  (rationalExtend_bijective_of_bijective k k U (by simpa using Function.bijective_id)).2

variable [IsDiscreteValuationRing R] [Infinite (IsLocalRing.ResidueField R)]

omit [IsAffineHom U.X.hom] in
private theorem exists_vectorMatrix
    (hscale : ∀ c : Rˣ, ∀ g ∈ (M.baseChange R k).integralPoints,
      ∃ g' ∈ (M.baseChange R k).integralPoints,
        chartVec he he₂ hb g' = algebraMap R k (c : R) • chartVec he he₂ hb g)
    (hspan : ∀ x : Fin d → k, ∃ c : kˣ, ∃ g ∈ (M.baseChange R k).integralPoints,
      chartVec he he₂ hb g = (c : k) • x) :
    ∃ B : (Matrix (Fin d) (Fin d) k)ˣ, ∀ x : Fin d → k,
      (∃ g ∈ (M.baseChange R k).integralPoints, chartVec he he₂ hb g = x) ↔
        ∃ c : Fin d → R, x = (B : Matrix (Fin d) (Fin d) k) *ᵥ (algebraMap R k ∘ c) := by
  classical
  let Q := M.baseChange R k
  let V : Submodule R (Fin d → k) :=
    { carrier := {x | ∃ g ∈ Q.integralPoints, chartVec he he₂ hb g = x}
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
        exact ⟨g * g', Q.integralPoints.mul_mem hg hg', chartVec_mul he he₂ hb k g g'⟩
      zero_mem' := ⟨1, Q.integralPoints.one_mem, chartVec_one he he₂ hb k⟩
      smul_mem' := by
        rintro c _ ⟨g, hg, rfl⟩
        obtain ⟨u, w, hu⟩ := VectorBilinearCoordinate.exists_units_add c
        obtain ⟨g₁, hg₁, h₁⟩ := hscale u g hg
        obtain ⟨g₂, hg₂, h₂⟩ := hscale w g hg
        refine ⟨g₁ * g₂, Q.integralPoints.mul_mem hg₁ hg₂, ?_⟩
        rw [chartVec_mul, h₁, h₂, ← add_smul, ← map_add, ← hu, algebraMap_smul] }
  have : IsAffineHom (baseChanged k k U).X.hom := Q.generic_isAffineHom
  have : IsAffine (baseChanged k k U).X.left :=
    isAffine_of_isAffineHom (baseChanged k k U).X.hom
  have hbound : ∀ l : Fin d, ∃ b : R, b ≠ 0 ∧ ∀ g ∈ Q.integralPoints,
      algebraMap R k b * chartVec he he₂ hb g l ∈ Set.range (algebraMap R k) := by
    intro l
    obtain ⟨f, hf⟩ := exists_chartVec_eq_evaluation he he₂ hb k l
    obtain ⟨b, hb0, hB⟩ := Q.exists_mul_evaluation_mem_range f
    exact ⟨b, hb0, fun g hg => by rw [hf g]; exact hB g hg⟩
  choose b hb0 hb' using hbound
  let v : Fin d → Fin d → k := fun l => (algebraMap R k (b l))⁻¹ • Pi.single l 1
  have hfg : V.FG := by
    apply Submodule.FG.of_le (Submodule.fg_span (Set.finite_range v))
    rintro _ ⟨g, hg, rfl⟩
    choose c hc using fun l => hb' l g hg
    rw [← Finset.univ_sum_single (chartVec he he₂ hb g)]
    refine Submodule.sum_mem _ fun l _ => ?_
    have hbne : algebraMap R k (b l) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R k)).mpr (hb0 l)
    have heq : Pi.single l (chartVec he he₂ hb g l) = c l • v l := by
      rw [← algebraMap_smul k (c l) (v l)]
      funext i'
      by_cases h : i' = l
      · subst i'
        simp only [v, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_one]
        rw [hc, mul_comm (algebraMap R k (b l)), mul_assoc, mul_inv_cancel₀ hbne, mul_one]
      · simp [v, Pi.single_eq_of_ne h]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hfull : Submodule.span k (V : Set (Fin d → k)) = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨c, g, hg, heq⟩ := hspan x
    have hx : chartVec he he₂ hb g ∈ Submodule.span k (V : Set (Fin d → k)) :=
      Submodule.subset_span ⟨g, hg, rfl⟩
    rw [← inv_smul_smul₀ (Units.ne_zero c) x, ← heq]
    exact Submodule.smul_mem _ _ hx
  have : Submodule.IsLattice k V := ⟨hfg, hfull⟩
  exact IntegralModel.exists_matrix_of_isLattice V

include he he₂ hb in
/-- Under stability by unit scalings and spanning by vector coordinates, the Lie lattice of
a smooth model has the corresponding product of vector and central coordinate lattices.
The central lattice is specified by the integral points with zero vector coordinate. -/
theorem mem_lieLattice_iff_exists_point_coordinates
    (hext : IntegralModel.HasSmoothHomExtension (R := R) (L := k)) (hM : M.IsSmooth)
    (hscale : HasIntegralUnitScalings he he₂ hb M)
    (hspan : ∀ x : Fin d → k, ∃ c : kˣ, ∃ g ∈ M.integralPoints,
      ratVec he he₂ hb g = (c : k) • x)
    (BW : (Matrix (Fin m) (Fin m) k)ˣ)
    (hW : ∀ g : rationalPoints U, ratVec he he₂ hb g = 0 →
      (g ∈ M.integralPoints ↔ ∃ b : Fin m → R, ratCenter he he₂ hb g =
        (BW : Matrix (Fin m) (Fin m) k) *ᵥ (algebraMap R k ∘ b)))
    (X : GenericLie R U) :
    X ∈ M.lieLattice ↔ (∃ g ∈ M.integralPoints, ratVec he he₂ hb g = lieVec he he₂ hb X) ∧
      ∃ w ∈ M.integralPoints,
        ratVec he he₂ hb w = 0 ∧ ratCenter he he₂ hb w = lieCenter he he₂ hb X := by
  have hpts : ∀ g : rationalPoints U,
      rationalExtend k k U g ∈ (M.baseChange R k).integralPoints ↔ g ∈ M.integralPoints :=
    M.mem_integralPoints_rationalExtend_iff R k self_integrality
  have hzv : ∀ g : rationalPoints U,
      chartVec he he₂ hb (rationalExtend k k U g) = ratVec he he₂ hb g :=
    fun g => by rw [chartVec_rationalExtend]; rfl
  have hzc : ∀ g : rationalPoints U,
      chartCenter he he₂ hb (rationalExtend k k U g) = ratCenter he he₂ hb g :=
    fun g => by rw [chartCenter_rationalExtend]; rfl
  have hscale' : ∀ c : Rˣ, ∀ g ∈ (M.baseChange R k).integralPoints,
      ∃ g' ∈ (M.baseChange R k).integralPoints,
        chartVec he he₂ hb g' = algebraMap R k (c : R) • chartVec he he₂ hb g ∧
        chartCenter he he₂ hb g' = algebraMap R k (c : R) ^ 2 • chartCenter he he₂ hb g := by
    intro c g hg
    obtain ⟨g₀, rfl⟩ := extend_self_surjective g
    obtain ⟨g₁, hg₁, hv, hc⟩ := hscale c g₀ ((hpts g₀).mp hg)
    exact ⟨rationalExtend k k U g₁, (hpts g₁).mpr hg₁,
      by simpa only [hzv] using hv, by simpa only [hzc] using hc⟩
  have hspan' : ∀ x : Fin d → k, ∃ c : kˣ, ∃ g ∈ (M.baseChange R k).integralPoints,
      chartVec he he₂ hb g = (c : k) • x := by
    intro x
    obtain ⟨c, g, hg, hv⟩ := hspan x
    exact ⟨c, rationalExtend k k U g, (hpts g).mpr hg, (hzv g).trans hv⟩
  obtain ⟨BV, hBV⟩ := exists_vectorMatrix he he₂ hb M (fun c g hg => by
    obtain ⟨g', hg', hv, _⟩ := hscale' c g hg
    exact ⟨g', hg', hv⟩) hspan'
  obtain ⟨D, hD⟩ := exists_adaptedChart_of_subgroup he he₂ hb (M.baseChange R k).integralPoints
    (transposeUnit BV) (transposeUnit BW)
    (fun g hg => by
      simpa only [transposeUnit_val, matrixVec_transpose, Function.comp_def] using
        (hBV _).mp ⟨g, hg, rfl⟩)
    (fun b => by
      simpa only [transposeUnit_val, matrixVec_transpose, Function.comp_def] using
        (hBV _).mpr ⟨b, rfl⟩)
    (fun g hg => by
      obtain ⟨g₀, rfl⟩ := extend_self_surjective g
      rw [hzv] at hg
      simpa only [hpts, hzc, transposeUnit_val, matrixVec_transpose, Function.comp_def] using hW g₀ hg)
    hscale' VectorBilinearCoordinate.exists_units_add VectorBilinearCoordinate.exists_unit_isUnit_one_sub
  let vcoord (x : Fin d → R) : Fin d → k := VectorBilinearCoordinate.matrixVec
    (fun i j => (D.BV : Matrix (Fin d) (Fin d) k) i j) (fun l => algebraMap R k (x l))
  let wcoord (y : Fin m → R) : Fin m → k := VectorBilinearCoordinate.matrixVec
    (fun i j => (D.BW : Matrix (Fin m) (Fin m) k) i j) (fun l => algebraMap R k (y l))
  have hLie := mem_lieLattice_iff_lieVec he he₂ hb R k self_integrality hext M hM D hD X
  rw [hLie]
  change (∃ (x : Fin d → R) (y : Fin m → R), lieVec he he₂ hb X = vcoord x ∧
      lieCenter he he₂ hb X = wcoord y) ↔ _
  have hv : ∀ x : Fin d → k,
      (∃ g ∈ M.integralPoints, ratVec he he₂ hb g = x) ↔ ∃ c : Fin d → R, x = vcoord c := by
    intro x
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨c, _, hc, _⟩ :=
        (mem_integralPoints_iff_ratVec he he₂ hb R k self_integrality M D hD g).mp hg
      exact ⟨c, hc⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨g, hg, hgc⟩ := exists_ratVec_ratCenter he he₂ hb (vcoord c)
        (wcoord 0 + VectorBilinearCoordinate.quad D.q (fun i => algebraMap R k (c i)))
      exact ⟨g, (mem_integralPoints_iff_ratVec he he₂ hb R k self_integrality M D hD g).mpr
        ⟨c, 0, hg, hgc⟩, hg⟩
  rw [hv]
  constructor
  · rintro ⟨x, y, hx, hy⟩
    obtain ⟨w, hwv, hwc⟩ := exists_ratVec_ratCenter he he₂ hb 0 (lieCenter he he₂ hb X)
    exact ⟨⟨x, hx⟩, w, (mem_integralPoints_iff_ratCenter_of_ratVec_eq_zero he he₂ hb R k
      self_integrality M D hD w hwv).mpr ⟨y, hwc.trans hy⟩, hwv, hwc⟩
  · rintro ⟨⟨x, hx⟩, w, hw, hwv, hwc⟩
    obtain ⟨y, hy⟩ := (mem_integralPoints_iff_ratCenter_of_ratVec_eq_zero he he₂ hb R k
      self_integrality M D hD w hwv).mp hw
    exact ⟨x, y, hx, hwc.symm.trans hy⟩

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm
