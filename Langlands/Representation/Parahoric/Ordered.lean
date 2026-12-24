import Langlands.Representation.Parahoric.Functors
import Langlands.Representation.FiniteVectors

/-! # The ordered operator on the image of restriction -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric

open CategoryTheory SmoothRep FiniteVectors
universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

theorem isIso_of_bijective {X Y : S G} (f : X ⟶ Y) (h : Function.Bijective (hom f)) :
    IsIso f := by
  let e := SmoothRep.mkIso ((hom f).ofBijective h)
  exact (show e.hom = f from rfl) ▸ e.isIso_hom

variable [IsTopologicalGroup G] [CompactSpace G]

/-- A given vector factors through a finite-dimensional smooth representation. -/
theorem exists_finite_map (N : S G) (x : N) :
    ∃ (X : S G) (_ : FiniteDimensional ℂ X) (i : X ⟶ N) (y : X), hom i y = x := by
  have hf : (Set.range fun g : G => N.representation g x).Finite := by
    apply (Set.finite_coe_iff.mp (finiteOrbit N ⊤ x)).subset
    rintro _ ⟨g,rfl⟩
    exact ⟨⟨g, Subgroup.mem_top g⟩,rfl⟩
  let W := orbitSubrepresentation N.representation x
  exact ⟨subrepresentation N W, FiniteDimensional.span_of_finite ℂ hf,
    SmoothRep.subtype N W, ⟨x, self_mem_orbitSpan _ x⟩, rfl⟩

namespace Pair
variable {L : Type u} [Group L] [TopologicalSpace L] {ι : L →* G} (D : Pair ι)

/-- Restrict the product of averages to its own image. -/
def resOp : D.res ⟶ D.res where
  app N := SmoothRep.imageι (D.op N) ≫ D.project N
  naturality {X Y} f := by
    apply hom_ext
    intro x
    apply Subtype.ext
    change avg Y D.U (avg Y D.V (hom f x.val)) = hom f (avg X D.U (avg X D.V x.val))
    rw [avg_natural D.U (hom f), avg_natural D.V (hom f)]

theorem resOp_apply (N : S G) (x : D.res.obj N) :
    hom (D.resOp.app N) x = hom (D.project N) x.val := rfl

/-- Checking surjectivity on finite-dimensional objects suffices. -/
theorem surjective_res_of_finite {F : S G ⥤ S L} (a : F ⟶ D.res)
    (ha : ∀ (X : S G) [FiniteDimensional ℂ X], Function.Surjective (hom (a.app X)))
    (N : S G) : Function.Surjective (hom (a.app N)) := by
  intro x
  obtain ⟨z,rfl⟩ := D.project_surjective N x
  obtain ⟨X,hX,i,y,rfl⟩ := exists_finite_map N z
  obtain ⟨w,hw⟩ := ha X (hom (D.project X) y)
  refine ⟨hom (F.map i) w, ?_⟩
  have h := congrArg (fun b : F.obj X ⟶ D.res.obj N => hom b w) (a.naturality i)
  change hom (a.app N) (hom (F.map i) w) = hom (D.res.map i) (hom (a.app X) w) at h
  rw [h, hw]
  apply Subtype.ext
  change hom i (avg X D.U (avg X D.V y)) = avg N D.U (avg N D.V (hom i y))
  rw [avg_natural D.U (hom i), avg_natural D.V (hom i)]

variable [T2Space G] [TotallyDisconnectedSpace G]

theorem resOp_injective (N : S G) : Function.Injective (hom (D.resOp.app N)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h : avg N D.U (avg N D.V x.val) = 0 := congrArg Subtype.val hx
  have h' : avg N D.V x.val = 0 := avg_injective_on_product N D.V D.U _
    ⟨x.val, by
      change avg N D.V (avg N D.U x.val) = _
      rw [avg_id N D.U (fun _ hg => D.res_fixed N x hg)]⟩ h
  exact Subtype.ext (avg_injective_on_product N D.U D.V x.val x.property h')

theorem resOp_bijective (N : S G) : Function.Bijective (hom (D.resOp.app N)) := by
  refine ⟨D.resOp_injective N, D.surjective_res_of_finite D.resOp ?_ N⟩
  intro X hX
  let := D.res_finite X
  exact LinearMap.surjective_of_injective (f := (hom (D.resOp.app X)).toLinearMap)
    (D.resOp_injective X)

/-- The product acts invertibly on its image, naturally in the smooth module. -/
def resAut : D.res ≅ D.res :=
  NatIso.ofComponents (fun X => SmoothRep.mkIso ((hom (D.resOp.app X)).ofBijective
    (D.resOp_bijective X))) (fun _ => D.resOp.naturality _)

theorem resAut_apply (N : S G) (x : D.res.obj N) :
    hom (D.resAut.hom.app N) x = hom (D.project N) x.val := rfl

end Pair
end Langlands.Parahoric
