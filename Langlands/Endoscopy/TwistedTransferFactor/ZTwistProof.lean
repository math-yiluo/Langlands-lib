import Langlands.Endoscopy.TwistedTransferFactor.ZTwist
import Langlands.Endoscopy.TwistedTransferFactor.ZParameterProof

/-! # The central difference of two auxiliary embeddings -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology

namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme CentreLattice TransferFactor

universe u v
attribute [local instance] pointsTopology

namespace ZPair

variable {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : EndoscopicDatum L a} {J : MatrixLGroup W}
  {F : Type v} [Field F] {E : Type v} [Field E] [Algebra F E]
  {H : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension H}
  {d : DualRealization D E z J} {σ : W →* (E ≃ₐ[F] E)}
  (f g : Hom d)

private theorem difference_mem (x : D.group) : g.ξ x * (f.ξ x)⁻¹ ∈ d.new.range := by
  let y : (target J).ker := ⟨g.ξ x * (f.ξ x)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, g.isMap.over, f.isMap.over, mul_inv_cancel]⟩
  rw [d.new_range]
  refine ⟨y, Subgroup.mem_center_iff.mpr ?_, rfl⟩
  intro v
  obtain ⟨t, h, hv⟩ := d.generate v
  have ht : Commute (d.new t) y.val := by
    have hm : d.new t ∈ d.new.range := ⟨t, rfl⟩
    rw [d.new_range] at hm
    obtain ⟨k, hk, e⟩ := hm
    rw [← e]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hk y).symm
  let u : (source D).ker := ⟨x⁻¹ * h.val * x, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, show source D h = 1 from h.property,
      mul_one, inv_mul_cancel]⟩
  have hh : Commute (d.i h) y.val := by
    have he := (g.isMap.restrict u).trans (f.isMap.restrict u).symm
    change g.ξ (x⁻¹ * h.val * x) = f.ξ (x⁻¹ * h.val * x) at he
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, g.isMap.restrict, f.isMap.restrict] at he
    change d.i h * (g.ξ x * (f.ξ x)⁻¹) = g.ξ x * (f.ξ x)⁻¹ * d.i h
    calc
      _ = g.ξ x * ((g.ξ x)⁻¹ * d.i h * g.ξ x) * (f.ξ x)⁻¹ := by group
      _ = _ := by rw [he]; group
  apply Subtype.ext
  change v.val * y.val = y.val * v.val
  rw [hv]
  exact ht.mul_left hh

private theorem difference_fiber (x y : D.group) (he : source D x = source D y) :
    g.ξ x * (f.ξ x)⁻¹ = g.ξ y * (f.ξ y)⁻¹ := by
  let k : (source D).ker := ⟨y⁻¹ * x, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]⟩
  have h := (g.isMap.restrict k).trans (f.isMap.restrict k).symm
  change g.ξ (y⁻¹ * x) = f.ξ (y⁻¹ * x) at h
  rw [map_mul, map_inv, map_mul, map_inv] at h
  calc
    _ = g.ξ y * ((g.ξ y)⁻¹ * g.ξ x) * (f.ξ x)⁻¹ := by group
    _ = _ := by rw [h]; group

private theorem exists_twist : ∃! ν, IsTwist f g ν := by
  obtain ⟨c, _, hc⟩ := D.split
  let C := c.codRestrict D.group fun w => (hc w).1
  choose ν hν using fun w => difference_mem f g (C w)
  refine ⟨ν, fun x => ?_, ?_⟩
  · rw [hν, difference_fiber f g (C (source D x)) x (hc _).2, inv_mul_cancel_right]
  · intro μ hμ
    funext w
    apply d.new_closed.injective
    have h := hμ (C w)
    rw [show source D (C w) = w from (hc w).2] at h
    rw [hν, h, mul_inv_cancel_right]

private theorem twist_continuous [IsTopologicalGroup W] {ν : W → Points (New E z)}
    (h : IsTwist f g ν) : Continuous ν := by
  obtain ⟨c, hcont, hc⟩ := D.split
  let C := c.codRestrict D.group fun w => (hc w).1
  have he : d.new ∘ ν = fun w => g.ξ (C w) * (f.ξ (C w))⁻¹ := by
    funext w
    rw [Function.comp_apply, h, show source D (C w) = w from (hc w).2, mul_inv_cancel_right]
  rw [d.new_closed.isEmbedding.continuous_iff, he]
  exact (g.isMap.continuous.mul f.isMap.continuous.inv).comp (show Continuous C from hcont.subtype_mk _)

private theorem twist_cocycle (hs : RespectsGalois d σ) {ν : W → Points (New E z)}
    (h : IsTwist f g ν) : IsDualCocycle σ (newAction E z) ν := by
  obtain ⟨c, _, hc⟩ := D.split
  let C := c.codRestrict D.group fun w => (hc w).1
  have he : ∀ w, source D (C w) = w := fun w => (hc w).2
  intro w v
  apply d.new_closed.injective
  have hm := h (C w * C v)
  rw [map_mul, h, h, map_mul, map_mul, he, he] at hm
  rw [map_mul d.new]
  have ht := f.conj_new hs (C w) (ν v)
  rw [he] at ht
  rw [← ht]
  apply mul_right_cancel (b := f.ξ (C w) * f.ξ (C v))
  rw [← hm]
  group

private theorem twist_exists [IsTopologicalGroup W] (hs : RespectsGalois d σ)
    (ν : W → Points (New E z)) (hc : Continuous ν) (hn : IsDualCocycle σ (newAction E z) ν) :
    ∃! g, IsTwist f g ν := by
  let t (x : D.group) := d.new (ν (source D x)) * f.ξ x
  have hmul : ∀ x y, t (x * y) = t x * t y := by
    intro x y
    dsimp only [t]
    rw [map_mul, hn, map_mul d.new, ← f.conj_new hs, map_mul]
    group
  let ψ := MonoidHom.mk' t hmul
  have hψ : IsZPairMap (source D) (target J) d.i ψ := by
    refine ⟨?_, ?_, ?_⟩
    · exact (d.new_closed.continuous.comp (hc.comp (show Continuous (source D) from
        continuous_snd.comp continuous_subtype_val))).mul f.isMap.continuous
    · intro x
      change target J (d.new (ν (source D x)) * f.ξ x) = _
      rw [map_mul, (new_central d _).1, one_mul, f.isMap.over]
    · intro h
      have h1 : d.new (ν 1) = 1 := by
        have e := map_one ψ
        change d.new (ν (source D 1)) * f.ξ 1 = 1 at e
        rwa [map_one, map_one, mul_one] at e
      change d.new (ν (source D h)) * f.ξ h = _
      rw [show source D h = 1 from h.property, h1, one_mul, f.isMap.restrict]
  refine ⟨⟨ψ, hψ⟩, fun _ => rfl, ?_⟩
  rintro ⟨ψ', hψ'⟩ h
  have he : ψ' = ψ := MonoidHom.ext h
  subst ψ'
  rfl

end ZPair

open ZPair

theorem zTwist : ZTwistStatement.{u,v} := by
  intro W _ _ _ L a D F E _ _ _ _ H z J d hc σ hs f
  refine ⟨exists_twist f, ?_, twist_exists f hs⟩
  intro g ν h
  exact ⟨twist_continuous f g h, twist_cocycle f g hs h,
    funext ((zParameter D F E H z J d hc σ hs f).2.2.2.2.2 g ν h)⟩

end Langlands.Endoscopy.TwistedTransferFactor
