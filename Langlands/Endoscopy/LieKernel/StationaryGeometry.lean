import Langlands.Endoscopy.LieKernel.StationaryAlgebra
import Langlands.Endoscopy.LieKernel.OrbitalConvergence
import Langlands.Endoscopy.Weighted.CommutingLattice
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof

/-! # Separation from the rational critical points on a regular orbit -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.StationaryAlgebra

open Filter _root_.Topology MulAction

section Shell

variable {F V : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]
  [AddCommGroup V] [Module F V] [TopologicalSpace V] [ContinuousSMul F V]
  [LocallyCompactSpace V]

/-- A compact subset of the punctured space meeting every line through `(1,w)`. -/
theorem compact_shell : ∃ K : Set (F × V), IsCompact K ∧ 0 ∉ K ∧
    ∀ w : V, ∃ a : F, a ≠ 0 ∧ (a, a • w) ∈ K := by
  classical
  obtain ⟨b, hb, hb'⟩ := NormedField.exists_norm_lt_one F
  have hb0 := norm_pos_iff.mp hb
  obtain ⟨L, hL, h0, hsub⟩ := exists_compact_subset
    (isOpen_ne_fun (continuous_fst : Continuous (Prod.fst : F × V → F)) (continuous_const (y := 1)))
    (x := 0) zero_ne_one
  let K := L ∩ (fun v : F × V => b⁻¹ • v) ⁻¹' (interior L)ᶜ
  have hbc : Continuous (fun v : F × V => b⁻¹ • v) :=
    continuous_id.const_smul b⁻¹
  refine ⟨K, hL.inter_right (isOpen_interior.isClosed_compl.preimage hbc), ?_, ?_⟩
  · exact fun h => h.2 (by change b⁻¹ • (0 : F × V) ∈ interior L; rwa [smul_zero])
  intro w
  let p : F × V := (1, w)
  have ht : Tendsto (fun n : ℕ => b ^ n • p) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hb').zero_smul_const p
  have he : ∃ n : ℕ, b ^ n • p ∈ L :=
    (ht.eventually (mem_interior_iff_mem_nhds.mp h0)).exists
  have hk : b ^ Nat.find he • p ∈ K := by
    refine ⟨Nat.find_spec he, ?_⟩
    change b⁻¹ • b ^ Nat.find he • p ∉ interior L
    have hn := Nat.find_spec he
    cases h : Nat.find he with
    | zero =>
      rw [h, pow_zero, one_smul] at hn
      exact False.elim (hsub hn rfl)
    | succ n =>
      rw [pow_succ', mul_smul, inv_smul_smul₀ hb0]
      exact fun hmem => Nat.find_min he (by rw [h]; exact Nat.lt_succ_self _) (interior_subset hmem)
  refine ⟨b ^ Nat.find he, pow_ne_zero _ hb0, ?_⟩
  simpa only [p, Prod.smul_mk, smul_eq_mul, mul_one] using hk

omit [LocallyCompactSpace F] [LocallyCompactSpace V] in
/-- The closed condition imposed by a closed set on the affine chart `a ≠ 0`. -/
private theorem closed_chart {D : Set V} (hD : IsClosed D) :
    IsClosed {p : F × V | p.1 ≠ 0 → p.1⁻¹ • p.2 ∈ D} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  change ¬(p.1 ≠ 0 → p.1⁻¹ • p.2 ∈ D) at hp
  push Not at hp
  have ht : ContinuousAt (fun q : F × V => q.1⁻¹ • q.2) p :=
    (continuousAt_fst.inv₀ hp.1).smul continuousAt_snd
  filter_upwards [continuousAt_fst.eventually_ne hp.1,
    ht.eventually (hD.isOpen_compl.mem_nhds hp.2)] with q hq hnot
  exact fun h => hnot (h hq)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- If an invariant separates zero from nonzero vectors in the kernel of `A`,
its level conditions control all limiting directions at infinity in `D`. -/
private theorem uniform_separation (D : Set V) (hD : IsClosed D)
    (A : V →ₗ[F] V) (hA : Continuous A) (hreg : ∀ v ∈ D, A v ≠ 0)
    (x : V) (f : V → Y) (hf : Continuous f)
    (hconst : ∀ w ∈ D, ∀ a : F, f (a • w) = f (a • x))
    (hker : ∀ v, f v = f 0 → A v = 0 → v = 0)
    (α : AbsoluteValue F ℝ) (hα : Continuous α) (N : V → ℝ) (hN : Continuous N)
    (hpos : ∀ v, 0 ≤ N v) (hzero : ∀ v, N v = 0 → v = 0)
    (hsmul : ∀ (a : F) v, N (a • v) = α a * N v) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ D, c * N w < N (A w) ^ 2 := by
  obtain ⟨K, hK, hK0, hscale⟩ := compact_shell (F := F) (V := V)
  let C := (K ∩ {p : F × V | p.1 ≠ 0 → p.1⁻¹ • p.2 ∈ D}) ∩
    {p | f p.2 = f (p.1 • x)}
  have hC : IsCompact C := (hK.inter_right (closed_chart hD)).inter_right
    (isClosed_eq (hf.comp continuous_snd) (hf.comp (continuous_fst.smul continuous_const)))
  have hnon : ∀ p ∈ C, A p.2 ≠ 0 := by
    rintro ⟨a,v⟩ ⟨⟨hk, hd⟩, he⟩ hv
    change A v = 0 at hv
    change f v = f (a • x) at he
    by_cases ha : a = 0
    · rw [ha, zero_smul] at he
      rw [ha, hker v he hv] at hk
      exact hK0 hk
    · exact hreg _ (hd ha) (by rw [map_smul, hv, smul_zero])
  let d := fun p : F × V => α p.1 * N p.2 + 1
  have hd : Continuous d := ((hα.comp continuous_fst).mul (hN.comp continuous_snd)).add
    continuous_const
  have hdpos (p) : 0 < d p := add_pos_of_nonneg_of_pos
    (mul_nonneg (α.nonneg p.1) (hpos p.2)) one_pos
  have hratio : Continuous (fun p : F × V => N (A p.2) ^ 2 / d p) :=
    ((hN.comp (hA.comp continuous_snd)).pow 2).div hd fun p => (hdpos p).ne'
  obtain ⟨c, hc, hc'⟩ := hC.exists_forall_le' hratio.continuousOn (a := 0) (by
    intro p hp
    exact div_pos (sq_pos_of_ne_zero fun h => hnon p hp (hzero _ h)) (hdpos p))
  refine ⟨c, hc, fun w hw => ?_⟩
  obtain ⟨a, ha, hk⟩ := hscale w
  have hm : (a, a • w) ∈ C :=
    ⟨⟨hk, fun _ => by simpa only [inv_smul_smul₀ ha] using hw⟩, hconst w hw a⟩
  have hle := (le_div_iff₀ (hdpos _)).mp (hc' _ hm)
  change c * (α a * N (a • w) + 1) ≤ N (A (a • w)) ^ 2 at hle
  rw [map_smul, hsmul, hsmul] at hle
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (α a))
  linear_combination hle + hc

end Shell

/-- Small translates of a subset of a closed orbit contain a relatively open
neighbourhood of that subset, by the open mapping theorem for transitive actions. -/
private theorem closed_away {Γ V : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [SigmaCompactSpace Γ] [TopologicalSpace V] [T2Space V]
    [LocallyCompactSpace V] [MulAction Γ V] [ContinuousSMul Γ V]
    (x : V) (hc : IsClosed (orbit Γ x)) (S : Set V) (U : Set Γ) (hU : U ∈ 𝓝 1) :
    ∃ D : Set V, IsClosed D ∧ D ⊆ orbit Γ x ∧ (∀ v ∈ D, v ∉ S) ∧
      ∀ v ∈ orbit Γ x, v ∉ D → ∃ k ∈ U, ∃ z ∈ S, z ∈ orbit Γ x ∧ k • z = v := by
  have := hc.locallyCompactSpace
  let : ContinuousSMul Γ (orbit Γ x) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let W := {v : orbit Γ x | ∃ z : orbit Γ x, z.val ∈ S ∧
    v ∈ (fun k : Γ => k • z) '' interior U}
  have hW : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro v ⟨z, hz, hv⟩
    exact mem_of_superset ((isOpenMap_smul_of_sigmaCompact z _ isOpen_interior).mem_nhds hv)
      (fun w hw => ⟨z, hz, hw⟩)
  refine ⟨Subtype.val '' Wᶜ, hc.isClosedEmbedding_subtypeVal.isClosedMap _ hW.isClosed_compl,
    ?_, ?_, ?_⟩
  · rintro _ ⟨v, _, rfl⟩
    exact v.property
  · rintro _ ⟨v, hv, rfl⟩ hs
    exact hv ⟨v, hs, 1, mem_interior_iff_mem_nhds.mpr hU, one_smul Γ v⟩
  · intro v hv hn
    have hvW : (⟨v,hv⟩ : orbit Γ x) ∈ W := by
      by_contra h
      exact hn ⟨⟨v,hv⟩, h, rfl⟩
    obtain ⟨z, hz, k, hk, he⟩ := hvW
    exact ⟨k, interior_subset hk, z.val, hz, z.property, congrArg Subtype.val he⟩

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Outside prescribed small translates of the rational intersection, the square of the
size of the bracket with `y` is bounded below by a positive multiple of the size
of the orbit point. The size function only needs continuity, positivity and homogeneity. -/
theorem separation (hG : IsConnectedReductive G) {x y : Space G} (hx : Regular G x)
    (hy : Regular G y) (N : Space G → ℝ) (hcont : Continuous N) (hpos : ∀ v, 0 ≤ N v)
    (hzero : ∀ v, N v = 0 → v = 0)
    (hsmul : ∀ (a : F) v, N (a • v) = LocalField.residueNormalizedAbsoluteValue F a * N v)
    (U : Set (rationalPoints G)) (hU : U ∈ 𝓝 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : rationalPoints G, N ⁅y, g • x⁆ ^ 2 ≤ c * N (g • x) →
      ∃ k ∈ U, ∃ z ∈ Cartan G y, (∃ d : rationalPoints G, d • x = z) ∧ k • z = g • x := by
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  obtain ⟨D, hD, hsub, havoid, hnear⟩ := closed_away x (isClosed_orbit_of_regular hG hx)
    (Cartan G y : Set (Space G)) U hU
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let A := LieAlgebra.ad F (Space G) y
  obtain ⟨n, σ, hi⟩ := Lie.exists_injective_kernelDifferential (G := G)
  have hconst : ∀ w ∈ D, ∀ a : F, tangentCoefficients σ (a • w) = tangentCoefficients σ (a • x) := by
    intro w hw a
    obtain ⟨g, rfl⟩ := hsub hw
    have he : g • (a • x) = a • g • x := (conjugation G g).map_smul a x
    rw [← he, tangentCoefficients_smul]
  have hker : ∀ v, tangentCoefficients σ v = tangentCoefficients σ 0 → A v = 0 → v = 0 := by
    intro v hv ha
    have ht : CommutingPerturbation.ToralCentralizer G y.toMul := hy.2
    exact CommutingPerturbation.commuting_zero (AlgebraicClosure F) (Lie.finiteCoordinates G) σ hi
      (CommutingPerturbation.ToralCentralizer.baseChange (AlgebraicClosure F) ht) rfl
      (Polynomial.ext (congrFun hv)) ha
  obtain ⟨c, hc, hcD⟩ := uniform_separation D hD A (IsModuleTopology.continuous_of_linearMap A)
    (fun v hv h => havoid v hv (LinearMap.mem_ker.mpr h)) x (tangentCoefficients σ)
    (continuous_tangentCoefficients σ) hconst hker (LocalField.residueNormalizedAbsoluteValue F)
    (Plancherel.continuous_residueNormalizedAbsoluteValue F) N hcont hpos hzero hsmul
  refine ⟨c, hc, fun g hg => hnear _ ⟨g, rfl⟩ fun hv => ?_⟩
  exact (hcD _ hv).not_ge hg

end Langlands.Endoscopy.LieKernel.StationaryAlgebra
