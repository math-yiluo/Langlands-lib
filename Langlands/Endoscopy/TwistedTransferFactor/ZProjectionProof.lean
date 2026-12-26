import Langlands.Endoscopy.TwistedTransferFactor.ZProjection
import Langlands.Endoscopy.TwistedTransferFactor.ZPairMatrixProof

/-! # Descent of restriction from the new centre -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology

namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme CentreLattice

universe u v
attribute [local instance] pointsTopology

namespace ZPair

variable {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : EndoscopicDatum L a} {J : MatrixLGroup W}
  {F : Type v} [Field F] {E : Type v} [Field E] [Algebra F E]
  {H : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension H}
  (d : DualRealization D E z J)

private theorem matrixClosed (hc : IsClosed (J.dual : Set (ComplexGL J.n))) :
    IsClosedEmbedding (fun y : (target J).ker => y.val.val.1) := by
  have he (y : (target J).ker) : (y.val.val.1, (1 : W)) = y.val.val :=
    Prod.ext rfl (show y.val.val.2 = 1 from y.property).symm
  constructor
  · apply IsEmbedding.of_comp (g := fun g : ComplexGL J.n => (g, (1 : W)))
      ((continuous_subtype_val.comp continuous_subtype_val).fst)
      (continuous_id.prodMk continuous_const)
    simp only [Function.comp_def, he]
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  · convert hc using 1
    ext g
    constructor
    · rintro ⟨y, rfl⟩
      change (y.val.val.1, 1) ∈ J.group
      rw [he]
      exact y.val.property
    · intro hg
      exact ⟨⟨J.includeDual ⟨g, hg⟩, rfl⟩, rfl⟩

private def generateHom : Points (New E z) × (source D).ker →* (target J).ker where
  toFun x := ⟨d.new x.1 * d.i x.2, by
    rw [MonoidHom.mem_ker, map_mul, (new_central d _).1, d.i_over, one_mul]⟩
  map_one' := Subtype.ext (by change d.new 1 * d.i 1 = 1; rw [map_one, map_one, one_mul])
  map_mul' x y := by
    apply Subtype.ext
    change d.new (x.1 * y.1) * d.i (x.2 * y.2) = d.new x.1 * d.i x.2 * (d.new y.1 * d.i y.2)
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (d.new y.1), ((new_central d y.1).2 x.2).eq,
      mul_assoc, mul_assoc]

private theorem generateSurj : Function.Surjective (generateHom d) := by
  intro y
  obtain ⟨x, h, e⟩ := d.generate y
  exact ⟨(x, h), Subtype.ext e.symm⟩

private theorem generateQuotient [IsTopologicalGroup W]
    (hc : IsClosed (J.dual : Set (ComplexGL J.n))) : IsQuotientMap (generateHom d) := by
  let : LocallyCompactSpace (Matrix (Fin J.n) (Fin J.n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin J.n → Fin J.n → ℂ))
  let : SigmaCompactSpace (Matrix (Fin J.n) (Fin J.n) ℂ) :=
    inferInstanceAs (SigmaCompactSpace (Fin J.n → Fin J.n → ℂ))
  let : SigmaCompactSpace (Matrix (Fin J.n) (Fin J.n) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  let : SigmaCompactSpace (ComplexGL J.n) := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  let : LocallyCompactSpace (ComplexGL J.n) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have e := matrixClosed hc
  let := e.locallyCompactSpace
  let := e.sigmaCompactSpace
  let := e.isEmbedding.t2Space
  have h₁ : IsClosedEmbedding (fun x => (⟨d.new x, (new_central d x).1⟩ : (target J).ker)) :=
    .of_comp IsEmbedding.subtypeVal d.new_closed
  have h₂ : IsClosedEmbedding (fun h => (⟨d.i h, d.i_over h⟩ : (target J).ker)) :=
    .of_comp IsEmbedding.subtypeVal d.i_closed
  let := h₁.sigmaCompactSpace
  let := h₂.sigmaCompactSpace
  let := points_group (New E z)
  have h : Continuous (generateHom d) :=
    ((d.new_closed.continuous.comp continuous_fst).mul
      (d.i_closed.continuous.comp continuous_snd)).subtype_mk _
  have ho : IsOpenMap (generateHom d) := MonoidHom.isOpenMap_of_sigmaCompact
    (G := Points (New E z) × (source D).ker) (H := (target J).ker) (generateHom d) (generateSurj d) h
  exact ho.isQuotientMap h (generateSurj d)

private theorem mem_old_iff [IsSepClosure F E] (x : Points (New E z)) :
    d.new x ∈ d.i.range ↔ pull (inclusion E z) x = 1 := by
  have ex := (zCentreExact F E H z).2.1
  rw [← MonoidHom.mem_ker, ← ex]
  constructor
  · rintro ⟨h, he⟩
    have hh : h ∈ d.old.range := by
      rw [d.old_range, Subgroup.mem_center_iff]
      intro k
      apply d.i_closed.injective
      rw [map_mul, map_mul, he, ((new_central d x).2 k).eq]
    obtain ⟨b, rfl⟩ := hh
    exact ⟨b, d.new_closed.injective ((DFunLike.congr_fun d.agree b).trans he)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨d.old b, (DFunLike.congr_fun d.agree b).symm⟩

private theorem descent {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (g : A →* C) (hf : Function.Surjective f) (hk : ∀ x, f x = 1 → g x = 1) :
    ∃ π : B →* C, ∀ x, π (f x) = g x := by
  let t : { k : A →* C // f.ker ≤ k.ker } := ⟨g, fun x => hk x⟩
  exact ⟨f.liftOfSurjective hf t, f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hf) t⟩

private theorem projection_exists [IsSepClosure F E] : ∃ π, IsProjection d π := by
  let r : Points (New E z) × (source D).ker →* Points (Central E z) :=
    (pull (inclusion E z)).comp (MonoidHom.fst _ _)
  have hk : ∀ t, generateHom d t = 1 → r t = 1 := by
    rintro ⟨x, h⟩ hx
    change pull (inclusion E z) x = 1
    rw [← mem_old_iff d]
    have he : d.new x * d.i h = 1 := congrArg Subtype.val hx
    exact ⟨h⁻¹, (map_inv d.i h).trans (eq_inv_of_mul_eq_one_left he).symm⟩
  obtain ⟨π, hp⟩ := descent (A := Points (New E z) × (source D).ker) (B := (target J).ker)
    (C := Points (Central E z)) (generateHom d) r (generateSurj d) hk
  refine ⟨π, ?_⟩
  intro y x h hy
  rw [show y = generateHom d (x, h) from Subtype.ext hy]
  exact hp (x, h)

end ZPair

open ZPair

/-- Exactness and the quotient topology for the matrix projection. -/
theorem zProjection : ZProjectionStatement.{u,v} := by
  intro W _ _ _ L a D F E _ _ _ _ H z J d hc
  have hp : IsProjection d (project d) := Classical.epsilon_spec (projection_exists d)
  have hg := generateQuotient d hc
  have hpre : (project d) ∘ generateHom d = (pull (inclusion E z)) ∘ Prod.fst :=
    funext fun x => hp _ x.1 x.2 rfl
  have ho : IsOpenMap (project d) := by
    apply IsOpenMap.of_comp hg.continuous hg.surjective
    rw [hpre]
    exact (zCentreExact F E H z).2.2.1.comp isOpenMap_fst
  have hcont : Continuous (project d) := by
    rw [hg.continuous_iff, hpre]
    exact (continuous_pull _).comp continuous_fst
  have hs : Function.Surjective (project d) := by
    intro t
    obtain ⟨x, rfl⟩ := (zCentreExact F E H z).2.2.2.surjective t
    exact ⟨generateHom d (x, 1), hp _ x 1 rfl⟩
  refine ⟨hp, ?_, ho, ho.isQuotientMap hcont hs, ?_⟩
  · intro π hπ
    apply MonoidHom.ext
    intro y
    obtain ⟨x, h, he⟩ := d.generate y
    exact (hπ y x h he).trans (hp y x h he).symm
  · intro y
    obtain ⟨x, h, he⟩ := d.generate y
    rw [hp y x h he, ← mem_old_iff d, he, Subgroup.mul_mem_cancel_right _
      (show d.i h ∈ d.i.range from ⟨h, rfl⟩)]

end Langlands.Endoscopy.TwistedTransferFactor
