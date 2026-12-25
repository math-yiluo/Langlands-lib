import Langlands.Endoscopy.Generic.StabilizerExponential

/-! # Centralizing the exponential detects the infinitesimal centralizer locally -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open MulAction NormedSpace Filter HarmonicAnalysis.UnitConjugation
universe g u

private theorem onSubspaces {Y : Type} {G : Type g} [TopologicalSpace Y] [TopologicalSpace G]
    (C : Set Y) (H : Set G) [Nonempty C] [Nonempty H] (e : OpenPartialHomeomorph Y G)
    (h : ∀ z ∈ e.source, e z ∈ H ↔ z ∈ C) :
    ∃ f : OpenPartialHomeomorph C H, f.source = Subtype.val ⁻¹' e.source ∧
      ∀ z ∈ f.source, (f z).val = e z.val := by
  let f (z : C) := Function.invFun (Subtype.val : H → G) (e z.val)
  let j (g : H) := Function.invFun (Subtype.val : C → Y) (e.symm g.val)
  have hf (z : C) (hz : z.val ∈ e.source) : (f z).val = e z.val :=
    Function.invFun_eq ⟨⟨_,(h _ hz).mpr z.property⟩,rfl⟩
  have hj (g : H) (hg : g.val ∈ e.target) : (j g).val = e.symm g.val := by
    apply Function.invFun_eq
    have hh : e.symm g.val ∈ C := (h _ (e.map_target hg)).mp (by rw [e.right_inv hg]; exact g.property)
    exact ⟨⟨_,hh⟩,rfl⟩
  have hm (z : C) (hz : z.val ∈ e.source) : (f z).val ∈ e.target :=
    (hf _ hz).symm ▸ e.map_source hz
  have hk (g : H) (hg : g.val ∈ e.target) : (j g).val ∈ e.source :=
    (hj _ hg).symm ▸ e.map_target hg
  let a : OpenPartialHomeomorph C H := {
    toFun := f
    invFun := j
    source := Subtype.val ⁻¹' e.source
    target := Subtype.val ⁻¹' e.target
    map_source' := fun {z} hz => hm z hz
    map_target' := fun {g} hg => hk g hg
    left_inv' := fun z hz => Subtype.ext (by rw [hj _ (hm z hz), hf z hz, e.left_inv hz])
    right_inv' := fun g hg => Subtype.ext (by rw [hf _ (hk g hg), hj g hg, e.right_inv hg])
    continuousOn_toFun := Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      ((e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hz => hz)).congr hf)
    continuousOn_invFun := Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      ((e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hg => hg)).congr hj)
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage continuous_subtype_val }
  exact ⟨a,rfl,hf⟩

private theorem commutes_exp_near_zero {F : Type} [NontriviallyNormedField F]
    [IsUltrametricDist F] [CharZero F] [CompleteSpace F] {A : Type u} [NormedRing A]
    [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A] (x : A) (hx : IsNilpotent x) :
    ∀ᶠ y in 𝓝 (0 : A), x * exp y = exp y * x ↔ x * y = y * x := by
  let a := hx.isUnit_one_add.unit
  let E : A ≃ₐ[F] A := MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct a)
  have he (z : A) : E z = z ↔ x * z = z * x := by
    change a.val * z * (a⁻¹).val = z ↔ _
    rw [Units.mul_inv_eq_iff_eq_mul]
    change (1 + x) * z = z * (1 + x) ↔ _
    simp only [add_mul, mul_add, one_mul, mul_one, add_right_inj]
  obtain ⟨u,hu,_,_,_,h⟩ := exponentialChart (F := F) (A := A) Set.univ isOpen_univ (Set.mem_univ 0)
  have hE : Continuous E := E.toLinearEquiv.toContinuousLinearEquiv.continuous
  filter_upwards [u.open_source.mem_nhds hu,
    hE.continuousAt.eventually (u.open_source.mem_nhds (show E 0 ∈ u.source by rwa [map_zero]))]
      with y hy hEy
  have hmap := map_exp_sub_one E y
  rw [map_sub,map_one,sub_left_inj] at hmap
  rw [← he,← he,hmap]
  refine ⟨fun h' => u.injOn hEy hy ?_,fun h' => congrArg exp h'⟩
  rw [h,h,h']

theorem stabilizerExponential : StabilizerExponentialStatement.{g,u} := by
  intro F _ _ _ _ A _ _ _ _ G _ _ Y _ _ _ i ρ e x d hi he h1 hrep hn hact hd C H
  have hs (g : G) : g ∈ H ↔ i x * ρ g = ρ g * i x := by
    rw [mem_stabilizer_iff, ← hi.eq_iff, hact]
    constructor
    · intro h
      have h' := congrArg (· * ρ g) h.symm
      simpa only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] using h'
    · intro h
      rw [← h,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  have hc (z : Y) : z ∈ C ↔ i x * i z = i z * i x := by
    rw [LinearMap.mem_ker,← hi.eq_iff,hd,map_zero,sub_eq_zero]
  have ht : Tendsto i (𝓝 0) (𝓝 0) := i.continuous.tendsto' _ _ (map_zero i)
  obtain ⟨W,hw,ho,h0⟩ := mem_nhds_iff.mp (ht.eventually (commutes_exp_near_zero (F := F) _ hn))
  let e' := e.restrOpen W ho
  have hz : 0 ∈ e'.source := ⟨he,h0⟩
  have hm (z : Y) (hz : z ∈ e'.source) : e z ∈ H ↔ z ∈ C := by
    rw [hs,hrep _ hz.1,hc]
    exact hw hz.2
  obtain ⟨f,hf,h⟩ := onSubspaces (C : Set Y) (H : Set G) e' hm
  refine ⟨e'.source,f,e'.open_source,hz,fun _ hy => hy.1,hm,hf,?_,h⟩
  exact Subtype.ext ((h 0 (hf.symm ▸ (show (0 : C) ∈ Subtype.val ⁻¹' e'.source from hz))).trans h1)

end Langlands.Endoscopy.Generic
