import Langlands.Representation.Parahoric.Coefficients.Adjunction
import Langlands.Representation.Parahoric.Product
import Langlands.Representation.FiniteVectors
import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Opposite averages and the automorphism of the ordered image -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric.Coefficients

open CategoryTheory SmoothRep Compact FiniteVectors
universe u v

variable {k : Type v} [Field k] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem isIso_of_bijective {X Y : S k G} (f : X ⟶ Y) (h : Function.Bijective (hom f)) :
    IsIso f := by
  let e := SmoothRep.mkIso ((hom f).ofBijective h)
  exact (show e.hom = f from rfl) ▸ e.isIso_hom

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- A given vector factors through a finite-dimensional smooth representation. -/
theorem exists_finite_map (N : S k G) (x : N) :
    ∃ (X : S k G) (_ : FiniteDimensional k X) (i : X ⟶ N) (y : X), hom i y = x := by
  have hf := finiteOrbit N x
  let W := orbitSubrepresentation N.representation x
  exact ⟨subrepresentation N W, FiniteDimensional.span_of_finite k hf,
    SmoothRep.subtype N W, ⟨x, self_mem_orbitSpan _ x⟩, rfl⟩

variable {L : Type u} [Group L] [TopologicalSpace L] {ι : L →* G}
  (D : Pair ι) (hG : InvertibleProOrder k G)

/-- Exchange the two subgroups, retaining the same Levi map. -/
def swap (D : Pair ι) : Pair ι := ⟨D.V, D.U, D.cont, D.normV, D.normU⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem swap_isProduct (h : D.IsProduct) : (swap D).IsProduct := by
  refine ⟨h.2.1, h.1, ?_⟩
  let e : (swap D).U × L × (swap D).V ≃ D.U × L × D.V :=
    { toFun := fun p => (p.2.2⁻¹, p.2.1⁻¹, p.1⁻¹)
      invFun := fun p => (p.2.2⁻¹, p.2.1⁻¹, p.1⁻¹)
      left_inv := by rintro ⟨b,l,a⟩; simp
      right_inv := by rintro ⟨a,l,b⟩; simp }
  have he : (fun p : (swap D).U × L × (swap D).V => p.1.val * ι p.2.1 * p.2.2.val) =
      Inv.inv ∘ (fun p : D.U × L × D.V => p.1.val * ι p.2.1 * p.2.2.val) ∘ e := by
    funext p
    simp [e, mul_assoc]
  rw [he]
  exact inv_involutive.bijective.comp (h.2.2.comp e.bijective)

/-- In the product case the opposite average detects the ordered image. -/
theorem avg_injective_on_product (h : D.IsProduct) (N : S k G) (x : N)
    (hx : x ∈ LinearMap.range ((avg hG N D.U).comp (avg hG N D.V)))
    (hz : avg hG N D.V x = 0) : x = 0 := by
  obtain ⟨y, hy⟩ := hx
  change avg hG N D.U (avg hG N D.V y) = x at hy
  have hu (a : G) (ha : a ∈ D.U) : N.representation a x = x := by
    rw [← hy, avg_fixed hG N D.U ha]
  let W := orbitSubrepresentation N.representation x
  have hw : W.toSubmodule ≤ LinearMap.ker (avg hG N D.V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨⟨b,l,a⟩, hg⟩ := (swap_isProduct D h).2.2.2 g
    change b.val * ι l * a.val = g at hg
    change avg hG N D.V (N.representation g x) = 0
    rw [← hg, map_mul, Module.End.mul_apply, hu _ a.property,
      map_mul, Module.End.mul_apply, avg_apply hG N D.V b.property,
      avg_normalizer hG N _ (D.normV l), hz, map_zero]
  let i := SmoothRep.subtype N W
  obtain ⟨p, hp⟩ := extend_map hG i (subtype_injective N W) (𝟙 _)
  let r := p ≫ i
  have hr : hom r x = x := congrArg Subtype.val (hp ⟨x, self_mem_orbitSpan _ x⟩)
  have hy' : avg hG N D.V (hom r y) = 0 := hw (hom p y).property
  calc
    x = hom r (avg hG N D.U (avg hG N D.V y)) := by rw [hy, hr]
    _ = 0 := by rw [avg_natural hG D.U (hom r), avg_natural hG D.V (hom r), hy', map_zero]

/-- Restrict the product of averages to its own image. -/
def resOp : (res D hG) ⟶ (res D hG) where
  app N := SmoothRep.imageι (op D hG N) ≫ project D hG N
  naturality {X Y} f := by
    apply hom_ext
    intro x
    apply Subtype.ext
    change avg hG Y D.U (avg hG Y D.V (hom f x.val)) = hom f (avg hG X D.U (avg hG X D.V x.val))
    rw [avg_natural hG D.U (hom f), avg_natural hG D.V (hom f)]

theorem resOp_apply (N : S k G) (x : (res D hG).obj N) :
    hom ((resOp D hG).app N) x = hom (project D hG N) x.val := rfl

/-- Checking surjectivity on finite-dimensional objects suffices. -/
theorem surjective_res_of_finite {F : S k G ⥤ S k L} (a : F ⟶ (res D hG))
    (ha : ∀ (X : S k G) [FiniteDimensional k X], Function.Surjective (hom (a.app X)))
    (N : S k G) : Function.Surjective (hom (a.app N)) := by
  intro x
  obtain ⟨z,rfl⟩ := project_surjective D hG N x
  obtain ⟨X,hX,i,y,rfl⟩ := exists_finite_map N z
  obtain ⟨w,hw⟩ := ha X (hom (project D hG X) y)
  refine ⟨hom (F.map i) w, ?_⟩
  have h := congrArg (fun b : F.obj X ⟶ (res D hG).obj N => hom b w) (a.naturality i)
  change hom (a.app N) (hom (F.map i) w) = hom ((res D hG).map i) (hom (a.app X) w) at h
  rw [h, hw]
  apply Subtype.ext
  change hom i (avg hG X D.U (avg hG X D.V y)) = avg hG N D.U (avg hG N D.V (hom i y))
  rw [avg_natural hG D.U (hom i), avg_natural hG D.V (hom i)]

theorem resOp_injective (hprod : D.IsProduct) (N : S k G) : Function.Injective (hom ((resOp D hG).app N)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h : avg hG N D.U (avg hG N D.V x.val) = 0 := congrArg Subtype.val hx
  have h' : avg hG N D.V x.val = 0 := avg_injective_on_product (swap D) hG (swap_isProduct D hprod) N _
    ⟨x.val, by
      change avg hG N D.V (avg hG N D.U x.val) = _
      rw [avg_id hG N D.U (fun _ hg => res_fixed D hG N x hg)]⟩ h
  exact Subtype.ext (avg_injective_on_product D hG hprod N x.val x.property h')

theorem resOp_bijective (hprod : D.IsProduct) (N : S k G) : Function.Bijective (hom ((resOp D hG).app N)) := by
  refine ⟨resOp_injective D hG hprod N, surjective_res_of_finite D hG (resOp D hG) ?_ N⟩
  intro X hX
  let := res_finite D hG X
  exact LinearMap.surjective_of_injective (f := (hom ((resOp D hG).app X)).toLinearMap)
    (resOp_injective D hG hprod X)

/-- The product acts invertibly on its image, naturally in the smooth module. -/
def resAut (hprod : D.IsProduct) : (res D hG) ≅ (res D hG) :=
  NatIso.ofComponents (fun X => SmoothRep.mkIso ((hom ((resOp D hG).app X)).ofBijective
    (resOp_bijective D hG hprod X))) (fun _ => (resOp D hG).naturality _)

theorem resAut_apply (hprod : D.IsProduct) (N : S k G) (x : (res D hG).obj N) :
    hom ((resAut D hG hprod).hom.app N) x = hom (project D hG N) x.val := rfl

/-- The opposite ordered operator on the image is simply the second average. -/
def swapMap : res D hG ⟶ res (swap D) hG where
  app N := SmoothRep.imageι (op D hG N) ≫ project (swap D) hG N
  naturality {X Y} f := hom_ext fun x => Subtype.ext (by
    change avg hG Y D.V (avg hG Y D.U (hom f x.val)) = hom f (avg hG X D.V (avg hG X D.U x.val))
    rw [avg_natural hG D.V (hom f), avg_natural hG D.U (hom f)])

theorem swapMap_apply (N : S k G) (x : (res D hG).obj N) :
    (hom ((swapMap D hG).app N) x).val = avg hG N D.V x.val := by
  change avg hG N D.V (avg hG N D.U x.val) = _
  rw [avg_id hG N D.U (fun _ hg => res_fixed D hG N x hg)]

theorem swapMap_bijective (h : D.IsProduct) (N : S k G) :
    Function.Bijective (hom ((swapMap D hG).app N)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hx' := swapMap_apply D hG N x
    rw [hx] at hx'
    exact Subtype.ext (avg_injective_on_product D hG h N x.val x.property hx'.symm)
  · intro y
    obtain ⟨z, rfl⟩ := (resOp_bijective (swap D) hG (swap_isProduct D h) N).2 y
    refine ⟨hom ((swapMap (swap D) hG).app N) z, ?_⟩
    apply Subtype.ext
    rw [swapMap_apply, swapMap_apply]
    rfl

/-- Opposite restrictions are naturally isomorphic by averaging over `V`. -/
def swapRes (h : D.IsProduct) : res D hG ≅ res (swap D) hG :=
  NatIso.ofComponents (fun N => SmoothRep.mkIso ((hom ((swapMap D hG).app N)).ofBijective
    (swapMap_bijective D hG h N))) (fun _ => (swapMap D hG).naturality _)

theorem swapRes_apply (h : D.IsProduct) (N : S k G) (x : (res D hG).obj N) :
    (hom ((swapRes D hG h).hom.app N) x).val = avg hG N D.V x.val := swapMap_apply D hG N x

variable [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
  (hL : InvertibleProOrder k L)

/-- The corresponding isomorphism of right adjoints. -/
def swapInd (h : D.IsProduct) : ind D hG ≅ ind (swap D) hG :=
  ((rightAdj D hG hL).ofNatIsoLeft (swapRes (swap D) hG (swap_isProduct D h)).symm).rightAdjointUniq
    (rightAdj (swap D) hG hL)

/-- On inducing functions the comparison takes the left `U`-average. -/
theorem swapInd_apply (h : D.IsProduct) (M : S k L) (x : (ind D hG).obj M) (g : G) :
    ev ι M g (hom ((swapInd D hG hL h).hom.app M) x).val =
      ev ι M 1 (avg hG ((functions ι).obj M) D.U (((functions ι).obj M).representation g x.val)) := by
  let a := (rightAdj D hG hL).ofNatIsoLeft (swapRes (swap D) hG (swap_isProduct D h)).symm
  have he : (swapInd D hG hL h).hom.app M =
      (rightAdj (swap D) hG hL).homEquiv ((ind D hG).obj M) M (a.counit.app M) :=
    ((rightAdj (swap D) hG hL).homEquiv _ M).symm_apply_eq.mp
      (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app a (rightAdj (swap D) hG hL) M)
  rw [he, rightAdj_apply]
  let N := (ind D hG).obj M
  let y := N.representation g x
  have hp : hom ((swapMap (swap D) hG).app N) (hom (project (swap D) hG N) y) =
      hom (project D hG N) (avg hG N D.U y) := by
    apply Subtype.ext
    rw [swapMap_apply]
    rfl
  change hom ((rightAdj D hG hL).counit.app M)
    (hom ((swapMap (swap D) hG).app N) (hom (project (swap D) hG N) y)) = _
  rw [hp, rightCounit_apply]
  exact congrArg (ev ι M 1) (avg_natural hG D.U (hom (SmoothRep.imageι ((standard D hG).app M))) y)

end Langlands.Parahoric.Coefficients
