import Langlands.Endoscopy.LieTrace.AdjointSliceProof
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual

/-! # Openness of the adjoint map on transverse linear slices -/

noncomputable section
namespace Langlands.Stabilization.Local.WeightedPadic.AdjointDescent
open Filter Set Function _root_.Topology
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Endoscopy Endoscopy.Weighted
open Endoscopy.Weighted.RationalLie Langlands.AlgebraicGeometry.PointTopology Endoscopy.LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie
  Endoscopy.LieKernel.Instances Matrix

section
variable {F : Type} [NontriviallyNormedField F]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MulAction H Y]

/-- A version of the transverse derivative argument allowing the conjugating
point to be constrained to any prescribed neighborhood of the identity. -/
private theorem near [CompleteSpace F] [FiniteDimensional F Y]
    {z : Y} {d : Y →L[F] Y} {e : Y → H} (he : ContinuousAt e 0) (h0 : e 0 = 1)
    (hd : HasStrictFDerivAt (fun p : Y × Y => (e p.2)⁻¹ • p.1)
      (ContinuousLinearMap.fst F Y Y + d ∘L ContinuousLinearMap.snd F Y Y) (z, 0))
    (W : Submodule F Y) (hz : z ∈ W) (hc : d.toLinearMap.range ⊔ W = ⊤)
    (U : Set Y) (hU : U ∈ 𝓝 z) (V : Set H) (hV : V ∈ 𝓝 1) :
    ∀ᶠ y in 𝓝 z, ∃ g ∈ V, ∃ w ∈ W, w ∈ U ∧ g • w = y := by
  have := FiniteDimensional.complete F Y
  have := FiniteDimensional.complete F W
  let A := W.subtypeL.prodMap (ContinuousLinearMap.id F Y)
  let j := fun p : W × Y => (z + (p.1 : Y), p.2)
  have hj : HasStrictFDerivAt j A (0, 0) := by
    have h := A.hasStrictFDerivAt (x := ((0 : W), (0 : Y)))
    have hj' : j = fun p => (z, (0 : Y)) + A p := by
      funext p
      exact Prod.ext rfl (zero_add p.2).symm
    rw [hj']
    exact h.const_add (z, (0 : Y))
  let f := fun p : W × Y => (e p.2)⁻¹ • (z + (p.1 : Y))
  have hj0 : j (0, 0) = (z, 0) := by simp [j]
  rw [← hj0] at hd
  have hf := hd.comp (x := (0, 0)) hj
  have hf0 : f (0, 0) = z := by simp [f, h0]
  have hmap : Filter.map f (𝓝 (0, 0)) = 𝓝 z := by
    refine (hf.map_nhds_eq_of_surj ?_).trans (congrArg nhds hf0)
    apply LinearMap.range_eq_top.mpr
    intro x
    obtain ⟨_, ⟨v, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ d.toLinearMap.range ⊔ W by rw [hc]; exact Submodule.mem_top)
    exact ⟨(⟨w, hw⟩, v), add_comm w (d v)⟩
  rw [← hmap, eventually_map]
  have hfst : Tendsto (fun p : W × Y => (p.1 : Y)) (𝓝 (0, 0)) (𝓝 0) :=
    (continuous_subtype_val.comp continuous_fst).tendsto' _ _ rfl
  have hsnd : Tendsto (fun p : W × Y => e p.2) (𝓝 (0, 0)) (𝓝 1) := by
    rw [← h0]
    exact he.tendsto.comp continuousAt_snd
  have hz' : Tendsto (fun p : W × Y => z + (p.1 : Y)) (𝓝 (0, 0)) (𝓝 z) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := z)).add hfst
  have hv : Tendsto (fun p : W × Y => (e p.2)⁻¹) (𝓝 (0, 0)) (𝓝 1) := by
    simpa only [inv_one] using hsnd.inv
  filter_upwards [hz'.eventually hU, hv.eventually hV] with p hp hk
  exact ⟨_, hk, _, W.add_mem hz p.1.property, hp, rfl⟩
end

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 1800000 in
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation AmbientExponentialProof
  CharZeroLocalField CartanExponentialProof Weighted.LocalExp GroupScheme.Lie in
private theorem near_lie [IsAffine G.X.left] (z : Space G) (W : Submodule F (Space G))
    (hz : z ∈ W) (hs : (LieAlgebra.ad F (Space G) z).range ⊔ W = ⊤)
    (U : Set (Space G)) (hU : U ∈ 𝓝 z) (V : Set (rationalPoints G)) (hV : V ∈ 𝓝 1) :
    ∀ᶠ y in 𝓝 z, ∃ g ∈ V, ∃ w ∈ W, w ∈ U ∧ g • w = y := by
  classical
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := local_nonarchimedean F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨n, ρ, hρ, hgen⟩ := exists_generating_representation G
  let := supRing F n
  let := supAlgebra F n
  let : IsUltrametricDist (Matrix (Fin n) (Fin n) F) :=
    Langlands.UltrametricMatrix.isUltrametricDist
  have : @CompleteSpace (Matrix (Fin n) (Fin n) F) (supRing F n).toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → F))
  have hmono : Mono ρ.hom.hom := hρ.mono_overHom
  let d := ρ.kernelDifferential F
  have hde : Topology.IsEmbedding d := isEmbedding_kernelDifferential hmono
  have hdi : Function.Injective d := kernelDifferential_injective ρ hmono
  let N0 : NormedAddCommGroup (Space G) :=
    NormedAddCommGroup.induced (Space G) (Matrix (Fin n) (Fin n) F) d hdi
  let metric : MetricSpace (Space G) := N0.toMetricSpace.replaceTopology hde.eq_induced
  let NG : NormedAddCommGroup (Space G) :=
    { N0 with toMetricSpace := metric, dist_eq := N0.dist_eq }
  let : NormedSpace F (Space G) := ⟨fun c v => by
    change ‖d (c • v)‖ ≤ ‖c‖ * ‖d v‖
    rw [map_smul]
    exact norm_smul_le c (d v)⟩
  let : IsUltrametricDist (Space G) := ⟨fun a b c => by
    change ‖d a - d c‖ ≤ max ‖d a - d b‖ ‖d b - d c‖
    simpa only [dist_eq_norm] using dist_triangle_max (d a) (d b) (d c)⟩
  -- the exponential chart
  have : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  obtain ⟨R, hR, hR1, hRp⟩ := exists_radius F
  have hp := residue_norm_lt_one F
  have hbd := factorial_bound (norm_nat_lt_one hp) hR hR1.le hRp
  obtain ⟨e, hsrc, -, he⟩ := exists_chart hgen hR hR1.le hbd hρ hp
  let ρ' : rationalPoints G →* Matrix (Fin n) (Fin n) F :=
    (Units.coeHom _).comp ρ.rationalMatrix
  let i : Space G →L[F] Matrix (Fin n) (Fin n) F := ⟨d, hde.continuous⟩
  have h0 : (0 : Space G) ∈ e.source := by
    rw [hsrc]
    change ‖d 0‖ < R
    rw [d.map_zero, norm_zero]
    exact hR
  have he0 : e 0 = 1 := eq_one_of_matrix_eq_exp_zero hgen (he 0 h0).2
  have hrep : ∀ y ∈ e.source, ρ' (e y) = NormedSpace.exp (i y) := fun y hy => (he y hy).2
  have hact : ∀ (g : rationalPoints G) (y : Space G), i (g • y) = ρ' g * i y * ρ' g⁻¹ :=
    fun g y => WeylConcrete.kernelDifferential_smul ρ g y
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  let D := LinearMap.toContinuousLinearMap (LieAlgebra.ad F (Space G) z)
  have hd := WeylExpChart.hasStrictFDerivAt_orbit i ρ' e hde h0 hrep hact z D
    (fun m => ρ.kernelDifferential_commutator F z m)
  have hc := e.continuousAt h0
  exact near hc he0 hd W hz hs U hU V hV

set_option maxHeartbeats 800000 in
lemma open_lie_slice {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (i : Space H →ₗ[F] Space G) (hi : Injective i)
    (U : Set (Space H)) (ho : IsOpen U)
    (ht : ∀ u ∈ U, (LieAlgebra.ad F (Space G) (i u)).range ⊔ i.range = ⊤) :
    IsOpenMap (fun p : rationalPoints G × U => p.1 • i p.2.val) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  have he : IsEmbedding i := by
    let := LocalGalois.localNormedField F
    let := LocalGalois.localNormedField_complete F
    have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
    have : IsTopologicalAddGroup (Space H) := IsModuleTopology.isTopologicalAddGroup F _
    have : T2Space (Space G) := HarmonicAnalysis.t2Space_of_finiteDimensional F _
    have : T2Space (Space H) := HarmonicAnalysis.t2Space_of_finiteDimensional F _
    exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)).isEmbedding
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨g,u⟩,hgu,rfl⟩
  have hO' := hO.mem_nhds hgu
  rw [nhds_prod_eq] at hO'
  obtain ⟨V,hV,B,hB,hVB⟩ := Filter.mem_prod_iff.mp hO'
  have hB' : Subtype.val '' B ∈ 𝓝 u.val := ho.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hB
  rw [he.nhds_eq_comap] at hB'
  obtain ⟨A,hA,hAB⟩ := Filter.mem_comap.mp hB'
  have hV' : (fun k => g * k) ⁻¹' V ∈ 𝓝 1 := by
    exact (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hV)
  have h := near_lie (i u.val) i.range (LinearMap.mem_range_self i u.val) (ht _ u.property)
    A hA _ hV'
  have hinv : Tendsto (fun y : Space G => g⁻¹ • y) (𝓝 (g • i u.val)) (𝓝 (i u.val)) :=
    (continuous_const.smul continuous_id).tendsto' _ _ (inv_smul_smul g _)
  apply Filter.mem_of_superset (hinv.eventually h)
  rintro y ⟨k,hk,_,⟨w,rfl⟩,hw,heq⟩
  obtain ⟨v,hv,rfl⟩ := hAB (show w ∈ i ⁻¹' A from hw)
  exact ⟨(g*k,v),hVB ⟨hk,hv⟩,show (g*k) • i v.val = y by rw [mul_smul,heq,smul_inv_smul]⟩

end Langlands.Stabilization.Local.WeightedPadic.AdjointDescent
