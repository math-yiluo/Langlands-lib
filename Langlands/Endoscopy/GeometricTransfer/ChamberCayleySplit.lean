import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyExpansion
import Langlands.Representation.RealReductive.CayleySplitRoot
import Langlands.Representation.RealReductive.CartanCoverExponential

/-! # Adjoining the split root to a transformed sector -/

noncomputable section
open Set Filter Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer

namespace Walls
attribute [local instance] finite
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {v e : U} {W : Walls U} {p : U →L[ℝ] ℝ}

private theorem separate (hv : v ∈ W.regular) (hp : p v = 0) (he : p e = 1)
    (j : W.I) (a b : ℝ) (h : a • p + b • W.form j = 0) : a = 0 ∧ b = 0 := by
  have h1 := DFunLike.congr_fun h v
  change a * p v + b * W.form j v = 0 at h1
  rw [hp, mul_zero, zero_add] at h1
  have hb := (mul_eq_zero.mp h1).resolve_right (hv j)
  have h2 := DFunLike.congr_fun h e
  change a * p e + b * W.form j e = 0 at h2
  rw [he, mul_one, hb, zero_mul, add_zero] at h2
  exact ⟨h2, hb⟩

/-- Adjoin a wall through a regular direction, normalized on a transverse vector. -/
def adjoin (hv : v ∈ W.regular) (hp : p v = 0) (he : p e = 1) : Walls U where
  I := Option W.I
  form := fun j => j.elim p W.form
  ne j := by
    cases j with
    | none =>
      change p ≠ 0
      intro h
      rw [h] at he
      exact zero_ne_one he
    | some j => exact W.ne j
  independent i j hij a b h := by
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact separate hv hp he j a b h
    | some i =>
      cases j with
      | none => exact (separate hv hp he i b a ((add_comm _ _).trans h)).symm
      | some j => exact W.independent i j (fun h => hij (congrArg some h)) a b h

/-- An incident sector above the old sector on the positive side. -/
theorem exists_side (hv : v ∈ W.regular) (hp : p v = 0) (he : p e = 1) :
    ∃ (W' : Walls U) (i : W'.I) (c : Set W'.I),
      v ∈ W'.simple ∧ W'.form i = p ∧ v ∈ closure (W'.sector c) ∧ i ∈ c ∧
      W'.sector c ⊆ W.sector (W.sign v) := by
  let V := adjoin hv hp he
  let c : Set (Option W.I) := {j | j.elim True (fun i => i ∈ W.sign v)}
  have hs : v ∈ V.simple := by
    refine ⟨fun h => h none hp, ?_⟩
    change ∀ i j : Option W.I, i ≠ j → V.form i v ≠ 0 ∨ V.form j v ≠ 0
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact .inr (hv j)
    · exact .inl (hv i)
    · exact .inl (hv i)
  have hinc {z : U} (hz : z ∈ W.sector (W.sign v)) (h : 0 < p z) : z ∈ V.sector c := by
    constructor
    · change ∀ i : Option W.I, V.form i z ≠ 0
      rintro (_ | i)
      · exact h.ne'
      · exact hz.1 i
    · apply Set.ext
      change ∀ i : Option W.I, i ∈ V.sign z ↔ i ∈ c
      rintro (_ | i)
      · exact iff_of_true h trivial
      · change i ∈ W.sign z ↔ i ∈ W.sign v
        rw [hz.2]
  refine ⟨V, none, c, hs, rfl, ?_, trivial, ?_⟩
  · have ht : Tendsto (fun r : ℝ => v + r • e) (𝓝[>] 0) (𝓝 v) := by
      have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := v)).add (h.smul (tendsto_const_nhds (x := e)))
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [ht.eventually ((W.isOpen_regular.eventually_mem hv).and (W.sign_constant hv)),
      self_mem_nhdsWithin] with t h ht0
    apply hinc h
    rw [map_add, map_smul, hp, he, smul_eq_mul, mul_one, zero_add]
    exact ht0
  · intro z hz
    refine ⟨fun j => hz.1 (some j), Set.ext fun j => ?_⟩
    exact Set.ext_iff.mp hz.2 (some j)

end Walls

namespace Cayley.Wall
open ArchOrbital.Chamber Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w p q
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  {B : EllipticFamily charts}
  {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} {P' : Finset (H' →ₗ[ℝ] ℂ)} (L : Wall R H H' P P')

set_option maxHeartbeats 300000

/-- The real root in the transformed Cartan vanishes on the projection
and evaluates to one on the chosen split vector. -/
theorem exists_splitForm : ∃ p : R.cartanZeroLieAlgebra H' →L[ℝ] ℝ,
    (∀ X, p (L.project X) = 0) ∧ p L.split = 1 := by
  obtain ⟨t, ht⟩ := L.simple.exists
  have hmem : (L.z t).val.1.val ∈ R.cartanSubgroup H := by
    rw [ht.2.2.1]
    exact (L.s t).val.1.property
  obtain ⟨_, β, _, _, hβ⟩ := exists_cayley_split_root L.cartan L.cartan' L.normal L.plane
    L.bracket L.kernel (L.z t).val.1 hmem
  refine ⟨Complex.reCLM.comp (rootCLM β), ?_, ?_⟩
  · intro X
    let Z := R.cartanZeroToCartan H X - (L.α (R.cartanZeroToCartan H X)).im • R.cartanZeroToCartan H L.T
    have hz : L.α Z = 0 := root_sub_im_smul_eq_zero L.imaginary.1 L.normal _
    have hc : (R.cartanZeroToCartan H' (L.project X) : R.lieAlgebra) = (Z : R.lieAlgebra) + (0 : ℝ) • L.V := by
      rw [zero_smul, add_zero]
      apply Subtype.ext
      change R.cartanInclusion H' (R.cartanZeroToCartan H' (L.project X)) = R.cartanInclusion H Z
      unfold Z
      rw [cartanInclusion_cartanZeroToCartan, map_sub, map_smul,
        cartanInclusion_cartanZeroToCartan, cartanInclusion_cartanZeroToCartan, L.formula]
    exact congrArg Complex.re (hβ _ _ hz 0 hc)
  · have hc : (R.cartanZeroToCartan H' L.split : R.lieAlgebra) = ((0 : H) : R.lieAlgebra) + (1 : ℝ) • L.V := by
      simp only [one_smul, ZeroMemClass.coe_zero, zero_add]
      apply Subtype.ext
      change R.cartanInclusion H' (R.cartanZeroToCartan H' L.split) = (L.V : 𝔸)
      rw [cartanInclusion_cartanZeroToCartan, L.vector]
    exact congrArg Complex.re (hβ _ _ (map_zero _) 1 hc)

/-- A chart formula on a transformed sector containing the projected
direction restricts to the split side without changing the chart. -/
theorem exists_branch {X : R.cartanZeroLieAlgebra H} {y : R.rhoCover H' P'}
    {φ : A.Q → R.zeroGroup → ℂ} {W : Walls (R.cartanZeroLieAlgebra H')}
    (hv : L.project X ∈ W.regular) {d : D} (hd : B.Outside d)
    (N : R.cartanZeroLieAlgebra H' →ₗ[ℝ] (charts d).E)
    (h : ∀ x, ∃ b, SectorValue L.connected L.cartan' L.pos' y L.ν' (φ x) LinearMap.id W
      (W.sign (L.project X)) b ((charts d).extend x ∘ N)) :
    ∃ J : L.Branch B (L.project X), ∀ x, ∃ b, J.Reads y (φ x) x b := by
  obtain ⟨p, hp, he⟩ := L.exists_splitForm
  obtain ⟨V, i, c, hs, hi, hc, hic, hsub⟩ := Walls.exists_side hv (hp X) he
  have ht : V.form i (L.project X) = 0 := by rw [hi, hp]
  have hpos : 0 < V.form i L.split := by rw [hi, he]; exact zero_lt_one
  refine ⟨⟨d, hd, N, V, i, c, hs, ht, hc, hic, hpos⟩, fun x => ?_⟩
  obtain ⟨b, hb⟩ := h x
  refine ⟨b, ?_⟩
  filter_upwards [hb] with z hz
  exact fun hr hz' => hz hr (hsub hz')

end Cayley.Wall
end Langlands.Endoscopy.GeometricTransfer
