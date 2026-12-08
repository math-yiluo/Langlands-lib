import Langlands.Algebra.ReductiveCartanAdjoint
import Langlands.Geometry.Manifold.AdjointOneParameterExponential
import Langlands.Representation.Archimedean.HarishChandraRegularSet

/-! # A neighborhood of elements with split abelian adjoint fixed space -/

noncomputable section

open Filter Function Langlands.Algebra Langlands.Geometry.Manifold Set
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "D(" g ")" => conjugationDifference I g

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- The fixed space of the adjoint action is abelian and complements the
range of the infinitesimal orbit map. -/
def HasSplitAbelianAdjointFixedSpace (g : G) : Prop :=
  IsCompl (LinearMap.range (D(g))) (LinearMap.ker (D(g))) ∧
    ∀ x y : 𝔤, D(g) x = 0 → D(g) y = 0 → ⁅x, y⁆ = 0

variable [I.Boundaryless] [T2Space G]

/-- The Lie algebra element with split abelian adjoint kernel yields an
element of the group with the same property for the adjoint fixed space. -/
theorem exists_hasSplitAbelianAdjointFixedSpace (hG : IsHarishChandraClass (G := G) I) :
    ∃ g : G, HasSplitAbelianAdjointFixedSpace I g := by
  have : LieAlgebra.HasCentralRadical ℝ 𝔤 := ⟨hG.1⟩
  obtain ⟨X, hX, hXa⟩ := exists_hasSplitAbelianAdjointKernel (k := ℝ) (L := 𝔤)
  let A := continuousLieAdjoint (G := G) I X
  have hA : (A : Module.End ℝ E) = LieAlgebra.ad ℝ 𝔤 X :=
    LinearMap.ext fun y ↦ continuousLieAdjoint_apply I X y
  let R := LinearMap.range (A : Module.End ℝ E)
  let K := LinearMap.ker (A : Module.End ℝ E)
  have hcomp : IsCompl R K := by
    change IsCompl (LinearMap.range (A : Module.End ℝ E)) (LinearMap.ker (A : Module.End ℝ E))
    rw [hA]
    exact hX
  have hAR : Injective (A.comp R.subtypeL) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro r hr
    apply Subtype.ext
    have h : (r : E) ∈ (⊥ : Submodule ℝ E) := hcomp.disjoint.le_bot ⟨r.property, hr⟩
    simpa using h
  let M (t : ℝ) := NormedSpace.exp (t • A)
  let B (t : ℝ) := M t - 1
  have hD : HasDerivAt M A 0 := by simpa [M] using hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • B t) (𝓝[≠] 0) (𝓝 A) := by
    simpa [B, M] using hD.tendsto_slope_zero
  have hlim' : Tendsto (fun t : ℝ ↦ (t⁻¹ • B t).comp R.subtypeL) (𝓝[≠] 0)
      (𝓝 (A.comp R.subtypeL)) :=
    ((ContinuousLinearMap.compL ℝ R E E).flip R.subtypeL).continuous.continuousAt.tendsto.comp hlim
  have ht : ∀ᶠ t : ℝ in 𝓝[≠] 0, Injective ((t⁻¹ • B t).comp R.subtypeL) :=
    hlim'.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hAR)
  obtain ⟨t, ht⟩ := ht.exists
  let g := (boundarylessOneParameterSubgroup X (Multiplicative.ofAdd t))⁻¹
  have hB : D(g) = (B t : Module.End ℝ E) := by
    rw [conjugationDifference]
    rw [show g⁻¹ = boundarylessOneParameterSubgroup X (Multiplicative.ofAdd t) by simp [g]]
    exact congrArg (fun L : E →L[ℝ] E ↦ (L : Module.End ℝ E) - (LinearMap.id : Module.End ℝ E))
      (groupTangentConjugation_boundarylessOneParameterSubgroup I X t)
  have hfix (y : E) (hy : y ∈ K) : B t y = 0 := by
    have hXY : ⁅X, (show 𝔤 from y)⁆ = 0 := by
      change (LieAlgebra.ad ℝ 𝔤 X) y = 0
      rw [← hA]
      exact hy
    have h := groupTangentConjugation_boundarylessOneParameterSubgroup_apply_eq_self I X y t hXY
    change (groupTangentConjugation I (boundarylessOneParameterSubgroup X (Multiplicative.ofAdd t))
      : E →L[ℝ] E) y = y at h
    rw [groupTangentConjugation_boundarylessOneParameterSubgroup I X t] at h
    exact sub_eq_zero.mpr h
  have hdecomp (x : E) : ∃ u ∈ R, ∃ v ∈ K, u + v = x := by
    have h : x ∈ R ⊔ K := by rw [hcomp.sup_eq_top]; exact Submodule.mem_top
    exact Submodule.mem_sup.mp h
  have hker : LinearMap.ker (B t : Module.End ℝ E) = K := by
    ext y
    refine ⟨fun hy ↦ ?_, hfix y⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := hdecomp y
    have hzero : (B t) u = 0 := by
      change (B t) (u + v) = 0 at hy
      simpa only [map_add, hfix v hv, add_zero] using hy
    have hEq : (⟨u, hu⟩ : R) = 0 :=
      ht (by change t⁻¹ • B t u = t⁻¹ • B t 0; rw [hzero, map_zero])
    simpa only [show u = 0 from congrArg Subtype.val hEq, zero_add] using hv
  have hcomm : Commute A (B t) := ((Commute.refl A).smul_right t).exp_right.sub_right (Commute.one_right A)
  have hrange : LinearMap.range (B t : Module.End ℝ E) ≤ R := by
    rintro z ⟨y, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := hdecomp y
    obtain ⟨w, rfl⟩ := hu
    refine ⟨B t w, ?_⟩
    change A (B t w) = B t (A w + v)
    rw [map_add, hfix v hv, add_zero]
    exact congrArg (fun M : E →L[ℝ] E ↦ M w) hcomm.eq
  refine ⟨g, ?_, ?_⟩
  · rw [hB]
    exact (Submodule.isCompl_iff_disjoint _ _ (LinearMap.finrank_range_add_finrank_ker
      (B t : Module.End ℝ E)).ge).mpr
      (Disjoint.mono_left hrange (by rw [hker]; exact hcomp.disjoint))
  · intro y z hy hz
    rw [hB] at hy hz
    have hK {x : E} (hx : (B t : Module.End ℝ E) x = 0) : LieAlgebra.ad ℝ 𝔤 X x = 0 := by
      rw [← hA]
      change x ∈ K
      rw [← hker]
      exact hx
    exact hXa y z (hK hy) (hK hz)

section Endomorphism

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (A : Module.End k V)

private theorem mem_maxGenEigenspace_zero_iff (v : V) :
    v ∈ A.maxGenEigenspace 0 ↔ ∃ n : ℕ, (A ^ n) v = 0 := by
  simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]

private theorem ker_le_maxGenEigenspace_zero :
    LinearMap.ker A ≤ A.maxGenEigenspace 0 := by
  intro v hv
  exact (mem_maxGenEigenspace_zero_iff A v).mpr ⟨1, by simpa using hv⟩

theorem maxGenEigenspace_zero_eq_ker_of_isCompl_range_ker
    (h : IsCompl (LinearMap.range A) (LinearMap.ker A)) :
    A.maxGenEigenspace 0 = LinearMap.ker A := by
  apply le_antisymm _ (ker_le_maxGenEigenspace_zero A)
  intro x hx
  obtain ⟨n, hn⟩ := (mem_maxGenEigenspace_zero_iff A x).mp hx
  have hpow (m : ℕ) (v : V) (hv : (A ^ m) v = 0) : A v = 0 := by
    induction m generalizing v with
    | zero =>
      have hv₀ : v = 0 := by simpa using hv
      rw [hv₀, map_zero]
    | succ m ih =>
      have h' : (A ^ m) (A v) = 0 := by simpa only [pow_succ, Module.End.mul_apply] using hv
      have h'' : A v ∈ (⊥ : Submodule k V) := h.disjoint.le_bot ⟨⟨v, rfl⟩, ih _ h'⟩
      simpa using h''
  exact hpow n x hn

theorem isCompl_range_ker_of_maxGenEigenspace_zero_eq_ker [FiniteDimensional k V]
    (h : A.maxGenEigenspace 0 = LinearMap.ker A) :
    IsCompl (LinearMap.range A) (LinearMap.ker A) := by
  apply (Submodule.isCompl_iff_disjoint _ _ (LinearMap.finrank_range_add_finrank_ker A).ge).mpr
  rw [disjoint_iff_inf_le]
  rintro _ ⟨⟨v, rfl⟩, hv⟩
  have hv₀ : A (A v) = 0 := hv
  have hv' : v ∈ A.maxGenEigenspace 0 := (mem_maxGenEigenspace_zero_iff A v).mpr
    ⟨2, by simpa only [pow_two, Module.End.mul_apply] using hv₀⟩
  rw [h] at hv'
  simpa only [Submodule.mem_bot] using (show A v = 0 from hv')

end Endomorphism

omit [LieGroup I ∞ G] [I.Boundaryless] [T2Space G] in
theorem finrank_maxGenEigenspace_conjugationDifference_zero (g : G) :
    Module.finrank ℝ (Module.End.maxGenEigenspace (D(g)) 0) =
      adjointGeneralizedFixedDimension I g⁻¹ := by
  rw [LinearMap.finrank_maxGenEigenspace_zero_eq, adjointGeneralizedFixedDimension_eq_natTrailingDegree,
    shiftedAdjointCharpoly, conjugationDifference]
  rfl

/-- In a neighborhood of a split abelian adjoint fixed space the
infinitesimal orbit map continues to split, and the generalized fixed
dimension of the inverse adjoint is constant. -/
theorem eventually_hasSplitAbelianAdjointFixedSpace_and_finrank_eq {g : G}
    (hg : HasSplitAbelianAdjointFixedSpace I g) :
    ∀ᶠ h in 𝓝 g, HasSplitAbelianAdjointFixedSpace I h ∧
      adjointGeneralizedFixedDimension I h⁻¹ = adjointGeneralizedFixedDimension I g⁻¹ := by
  let R := LinearMap.range (D(g))
  let K := LinearMap.ker (D(g))
  let n := adjointGeneralizedFixedDimension I g⁻¹
  have hKdim : Module.finrank ℝ K = n := by
    change Module.finrank ℝ (LinearMap.ker (D(g))) = adjointGeneralizedFixedDimension I g⁻¹
    rw [← finrank_maxGenEigenspace_conjugationDifference_zero I g,
      maxGenEigenspace_zero_eq_ker_of_isCompl_range_ker _ hg.1]
  have hcoeff : (shiftedAdjointCharpoly I g⁻¹).coeff n ≠ 0 := by
    rw [show n = (shiftedAdjointCharpoly I g⁻¹).natTrailingDegree from
      adjointGeneralizedFixedDimension_eq_natTrailingDegree I g⁻¹]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (LinearMap.charpoly_monic _).ne_zero
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hc : Continuous (fun h : G ↦ (shiftedAdjointCharpoly I h⁻¹).coeff n) :=
    (continuous_shiftedAdjointCharpoly_coeff I n).comp continuous_inv
  obtain ⟨Φ, hΦ0, hΦ⟩ := isLocalDiffeomorphAt_boundarylessConjugationSlice I g hg.1
  let e := Φ.toOpenPartialHomeomorph
  have he0 : e (0 : R × K) = g := (hΦ hΦ0).symm.trans (boundarylessConjugationSlice_zero I g)
  have hge : g ∈ e.target := by simpa only [he0] using e.map_source hΦ0
  filter_upwards [e.open_target.mem_nhds hge, hc.continuousAt.eventually_ne hcoeff] with h hh hcoeff'
  let z := e.symm h
  have hz : z ∈ e.source := e.map_target hh
  let a := subspaceParameterProduct I (G := G) R z.1
  let b := subspaceParameterProduct I (G := G) K z.2
  have hform : h = a * (g * b) * a⁻¹ :=
    (e.right_inv hh).symm.trans (hΦ hz).symm
  let L : E ≃ₗ[ℝ] E := (groupTangentConjugationLieEquiv I a).toLinearEquiv
  let P := K.map L.toLinearMap
  have hP (q : E) (hq : q ∈ K) : D(h) (L q) = 0 := by
    have hgq : groupTangentConjugation I g⁻¹ q = q := sub_eq_zero.mp hq
    have hbq := groupTangentConjugation_subspaceParameterProduct_apply_eq_self I K
      (fun x y ↦ hg.2 (show 𝔤 from (x : E)) (show 𝔤 from (y : E)) x.property y.property) z.2 ⟨q, hq⟩
    have hbi : groupTangentConjugation I b⁻¹ q = q := by
      have h' := groupTangentConjugation_inv_apply I b q
      rwa [hbq] at h'
    have hmul : h⁻¹ * a = a * (b⁻¹ * g⁻¹) := by rw [hform]; group
    change (groupTangentConjugation I h⁻¹) ((groupTangentConjugation I a) q) -
      (groupTangentConjugation I a) q = 0
    apply sub_eq_zero.mpr
    calc
      (groupTangentConjugation I h⁻¹) ((groupTangentConjugation I a) q) =
          groupTangentConjugation I (h⁻¹ * a) q := by rw [groupTangentConjugation_mul]; rfl
      _ = groupTangentConjugation I a q := by
        rw [hmul, groupTangentConjugation_mul, groupTangentConjugation_mul]
        change (groupTangentConjugation I a) ((groupTangentConjugation I b⁻¹)
          ((groupTangentConjugation I g⁻¹) q)) = _
        rw [hgq, hbi]
  have hPk : P ≤ LinearMap.ker (D(h)) := by rintro _ ⟨q, hq, rfl⟩; exact hP q hq
  have hgen : Module.finrank ℝ (Module.End.maxGenEigenspace (D(h)) 0) ≤ n := by
    rw [finrank_maxGenEigenspace_conjugationDifference_zero,
      adjointGeneralizedFixedDimension_eq_natTrailingDegree]
    exact Polynomial.natTrailingDegree_le_of_ne_zero hcoeff'
  have hPd : Module.finrank ℝ P = n := (LinearEquiv.finrank_map_eq _ _).trans hKdim
  have hPgen : P = Module.End.maxGenEigenspace (D(h)) 0 :=
    Submodule.eq_of_le_of_finrank_le (hPk.trans (ker_le_maxGenEigenspace_zero _))
      (by rw [hPd]; exact hgen)
  have heq : Module.End.maxGenEigenspace (D(h)) 0 = LinearMap.ker (D(h)) :=
    le_antisymm (hPgen ▸ hPk) (ker_le_maxGenEigenspace_zero _)
  have hsplit := isCompl_range_ker_of_maxGenEigenspace_zero_eq_ker _ heq
  refine ⟨⟨hsplit, ?_⟩, ?_⟩
  · intro x y hx hy
    have hx' : x ∈ P := by rw [hPgen, heq]; exact hx
    have hy' : y ∈ P := by rw [hPgen, heq]; exact hy
    obtain ⟨u, hu, rfl⟩ := hx'
    obtain ⟨v, hv, rfl⟩ := hy'
    change ⁅groupTangentConjugationLieEquiv I a u, groupTangentConjugationLieEquiv I a v⁆ = 0
    rw [← LieEquiv.map_lie, hg.2 u v hu hv, map_zero]
  · rw [← finrank_maxGenEigenspace_conjugationDifference_zero I h, ← hPgen]
    exact hPd

end Langlands.Archimedean
