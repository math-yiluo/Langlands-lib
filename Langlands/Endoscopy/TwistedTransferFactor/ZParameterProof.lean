import Langlands.Endoscopy.TwistedTransferFactor.ZParameter
import Langlands.Endoscopy.TwistedTransferFactor.ZProjectionProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof

/-! # Descending the component of an auxiliary embedding to the Weil group -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology

namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme CentreLattice TransferFactor
open Langlands.GroupScheme.AlgebraicFundamentalGroup

universe u v
attribute [local instance] pointsTopology

namespace ZPair

variable {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : EndoscopicDatum L a} {J : MatrixLGroup W}
  {F : Type v} [Field F] {E : Type v} [Field E] [Algebra F E]
  {H : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension H}
  {d : DualRealization D E z J} {σ : W →* (E ≃ₐ[F] E)}

omit [TopologicalSpace W] in
/-- Restriction to the dual kernel torus respects the Weil action. -/
theorem pull_dualAct [IsSepClosure F E] (σ : W →* (E ≃ₐ[F] E)) (w : W) (t : Points (New E z)) :
    pull (inclusion E z) (dualAct σ (newAction E z) w t) =
      dualAct σ (centralAction E z) w (pull (inclusion E z) t) := by
  let hZ := z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting
  let hJ := z.isZExtension.source_reductive
  apply MonoidHom.ext
  intro y
  have h := (algebraicFundamentalGroupMap F E z.Z.toGrp z.H hZ hJ
    (chosenChoice F z.Z.toGrp hZ) (chosenChoice F z.H hJ) z.i).2.2.1 (σ w)⁻¹ y.toAdd
  exact congrArg (fun x => t (Multiplicative.ofAdd x)) h.symm

namespace Hom

variable (f : Hom d)

/-- Conjugation by an arbitrary lift acts on the new centre like the splitting. -/
theorem conj_new (hs : RespectsGalois d σ) (x : D.group) (t : Points (New E z)) :
    f.ξ x * d.new t * (f.ξ x)⁻¹ = d.new (dualAct σ (newAction E z) (source D x) t) := by
  obtain ⟨u, h, e⟩ := d.generate (f.component x)
  have he : f.ξ x = d.new u * d.i h * d.s (source D x) :=
    (mul_inv_eq_iff_eq_mul.mp e)
  apply mul_inv_eq_iff_eq_mul.mpr
  rw [he, mul_assoc, hs _ _, ← mul_assoc, ← mul_assoc]
  have hu : ∀ y, Commute (d.new u) (d.new y) := by
    intro y
    exact (map_mul d.new u y).symm.trans ((congrArg d.new (mul_comm u y)).trans (map_mul d.new y u))
  have hc : Commute (d.new u * d.i h) (d.new (dualAct σ (newAction E z) (source D x) t)) :=
    (hu _).mul_left ((new_central d _).2 h).symm
  rw [hc.eq]

private theorem component_fiber (hp : IsProjection d (project d)) (x y : D.group)
    (he : source D x = source D y) : project d (f.component x) = project d (f.component y) := by
  let k : (source D).ker := ⟨x * y⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩
  have e : ((f.component x * (f.component y)⁻¹ : (target J).ker)).val = d.new 1 * d.i k := by
    rw [map_one, one_mul, ← f.isMap.restrict k]
    change f.ξ x * (d.s (source D x))⁻¹ * (f.ξ y * (d.s (source D y))⁻¹)⁻¹ = f.ξ (x * y⁻¹)
    rw [he, map_mul, map_inv, mul_inv_rev, inv_inv]
    group
  have h := hp _ 1 k e
  rw [map_one, map_mul, map_inv, mul_inv_eq_one] at h
  exact h

theorem parameter_spec (hp : IsProjection d (project d)) : f.Induces f.parameter := by
  obtain ⟨c, _, hc⟩ := D.split
  let C := c.codRestrict D.group fun w => (hc w).1
  apply Classical.epsilon_spec
  exact ⟨fun w => project d (f.component (C w)),
    fun x => f.component_fiber hp (C (source D x)) x (hc _).2⟩

private theorem component_mul [IsSepClosure F E] (hp : IsProjection d (project d))
    (hs : RespectsGalois d σ) (x y : D.group) :
    project d (f.component (x * y)) = project d (f.component x) *
      dualAct σ (centralAction E z) (source D x) (project d (f.component y)) := by
  obtain ⟨t, h, he⟩ := d.generate (f.component y)
  let k : (source D).ker := ⟨x * h.val * x⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, show source D h = 1 from h.property,
      mul_one, mul_inv_cancel]⟩
  let t' := dualAct σ (newAction E z) (source D x) t
  have e : (f.component (x * y) * (f.component x)⁻¹).val = d.new t' * d.i k := by
    change f.ξ (x * y) * (d.s (source D (x * y)))⁻¹ * (f.ξ x * (d.s (source D x))⁻¹)⁻¹ = _
    calc
      _ = f.ξ x * (f.component y).val * (f.ξ x)⁻¹ := by
        change _ = f.ξ x * (f.ξ y * (d.s (source D y))⁻¹) * (f.ξ x)⁻¹
        rw [map_mul, map_mul, map_mul, mul_inv_rev, mul_inv_rev, inv_inv]
        group
      _ = _ := by
        rw [he, ← f.conj_new hs x t, ← f.isMap.restrict k, ← f.isMap.restrict h]
        change _ = _ * f.ξ (x * h.val * x⁻¹)
        rw [map_mul, map_mul, map_inv]
        group
  have h' := hp _ t' k e
  rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul] at h'
  rw [h', hp _ t h he, ← pull_dualAct]
  exact mul_comm (pull (inclusion E z) t') (project d (f.component x))

end Hom
end ZPair

open ZPair

theorem zParameter : ZParameterStatement.{u,v} := by
  intro W _ _ _ L a D F E _ _ _ _ H z J d hc σ hs f
  obtain ⟨hp, _, _, hq, hk⟩ := zProjection D F E H z J d hc
  obtain ⟨c, hcont, h⟩ := D.split
  let C := c.codRestrict D.group fun w => (h w).1
  have hc' : Continuous C := hcont.subtype_mk _
  have e : ∀ w, source D (C w) = w := fun w => (h w).2
  have hf := f.parameter_spec hp
  refine ⟨hf, ?_, ?_, ?_, fun x => (congrArg (· = 1) (hf x)).to_iff.trans (hk _), ?_⟩
  · intro b hb
    funext w
    rw [← e w, hb, hf]
  · have hcomp : Continuous f.component :=
      (f.isMap.continuous.mul (d.s_continuous.comp
        (show Continuous (source D) from continuous_snd.comp continuous_subtype_val)).inv).subtype_mk _
    have eq : f.parameter = (project d) ∘ f.component ∘ C := by
      funext w
      exact (congrArg f.parameter (e w)).symm.trans (hf _)
    rw [eq]
    exact hq.continuous.comp (hcomp.comp hc')
  · intro w v
    rw [← e w, ← e v, ← map_mul, hf, hf, hf, f.component_mul hp hs]
  · intro g ν hg w
    let x := C w
    have hw : source D x = w := e w
    have eq : (g.component x * (f.component x)⁻¹).val = d.new (ν w) * d.i 1 := by
      change g.ξ x * (d.s (source D x))⁻¹ * (f.ξ x * (d.s (source D x))⁻¹)⁻¹ = _
      rw [hg, hw, map_one, mul_one, mul_inv_rev, inv_inv]
      group
    have h' := hp _ (ν w) 1 eq
    rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul, ← hf, ← g.parameter_spec hp, hw] at h'
    exact h'

end Langlands.Endoscopy.TwistedTransferFactor
