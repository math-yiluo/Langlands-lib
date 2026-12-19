import Langlands.Endoscopy.Weighted.InducedCenterIntersections
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Proof of the centre intersections for the twisted induced dual groups

The restriction of centrality `PlacedDual.center_inf_fixed` transports centrality from a
larger placed dual group to a smaller one by cancelling closed immersions, and compares
fixedness through the injective torus maps. The three intersections of Waldspurger,
§6.3, p. 168 follow by applying it to the Levi, the ambient group and the induced groups. -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo GroupScheme

/-- The identity component of a subgroup lies in the subgroup. -/
theorem dualNeutral_le (D : BasedDatum.{0,0,0}) (S : Subgroup (DualTorus D)) :
    dualNeutral D S ≤ S := by
  intro t ht
  unfold dualNeutral at ht
  obtain ⟨u, -, rfl⟩ := ht
  exact u.property

variable {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]

namespace PlacedDual

/-- Pulling back along the surjective map of cocharacter lattices is injective
on complex points. -/
theorem onTorus_injective (A : PlacedDual D Γ) : Function.Injective A.placement.onTorus := by
  intro κ κ' h
  refine MonoidHom.ext fun y => ?_
  obtain ⟨x, hx⟩ := A.placement.onto (Multiplicative.toAdd y)
  have hxy := DFunLike.congr_fun h (Multiplicative.ofAdd x)
  change κ (Multiplicative.ofAdd (A.placement.characters x)) =
    κ' (Multiplicative.ofAdd (A.placement.characters x)) at hxy
  rw [hx] at hxy
  exact hxy

/-- A factorization of the inclusion of `B` through that of `A` is a monomorphism. -/
theorem mono_of_comp_inclusion {A B : PlacedDual D Γ}
    {f : complexDual B.datum ⟶ complexDual A.datum}
    (hf : f ≫ A.placement.inclusion = B.placement.inclusion) : Mono f.hom.hom := by
  have hB : Mono B.placement.inclusion.hom.hom := B.placement.closed.mono_overHom
  have h : f.hom.hom ≫ A.placement.inclusion.hom.hom = B.placement.inclusion.hom.hom := by
    rw [← hf]; rfl
  rw [← h] at hB
  exact mono_of_mono _ A.placement.inclusion.hom.hom

/-- If `B` lies in `A`, a torus point of `B` whose ambient image is the image of a
point of the centre of `A` lies in the centre of `B`. -/
theorem mem_dualCentre_of_liesIn {A B : PlacedDual D Γ} (hBA : B.LiesIn A)
    {x : DualTorus A.datum} {y : DualTorus B.datum} (hx : x ∈ dualCentre A.datum)
    (hxy : A.placement.onTorus x = B.placement.onTorus y) : y ∈ dualCentre B.datum := by
  obtain ⟨f, hf⟩ := hBA
  have hmonoA : Mono A.placement.inclusion.hom.hom := A.placement.closed.mono_overHom
  have hmonof : Mono f.hom.hom := mono_of_comp_inclusion hf
  have hsec : dualSection B.datum y ≫ f.hom.hom = dualSection A.datum x := by
    apply (cancel_mono A.placement.inclusion.hom.hom).mp
    have h : f.hom.hom ≫ A.placement.inclusion.hom.hom = B.placement.inclusion.hom.hom := by
      rw [← hf]; rfl
    rw [Category.assoc, h, B.placement.torus, A.placement.torus]
    exact congrArg (dualSection D) hxy.symm
  have hA : dualSection A.datum x ∈ (dualCentre A.datum).map (dualSection A.datum) :=
    ⟨x, hx, rfl⟩
  rw [dualCentre_map] at hA
  have hB : dualSection B.datum y ∈ (GroupScheme.center (complexDual B.datum)).carrier
      (𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))) := by
    intro T' a h
    show (a ≫ dualSection B.datum y) * h = h * (a ≫ dualSection B.datum y)
    apply (cancel_mono f.hom.hom).mp
    rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, hsec]
    exact hA T' a (h ≫ f.hom.hom)
  rw [← dualCentre_map] at hB
  obtain ⟨y', hy', hyy⟩ := hB
  rwa [← dualSection_injective B.datum hyy]

/-- Restriction of centrality: `Z_A ∩ Z_B^Γ = Z_A^Γ ∩ T_B`. -/
theorem center_inf_fixed {A B : PlacedDual D Γ} (hBA : B.LiesIn A) (hag : A.AgreesOnCenter B) :
    A.center ⊓ B.fixed = A.fixed ⊓ B.torus := by
  ext t
  simp only [Subgroup.mem_inf, center, fixed, torus, DualPlacement.center,
    DualPlacement.fixedCenter, Subgroup.mem_map, MonoidHom.mem_range]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, ⟨-, hyfix⟩, hxy⟩⟩
    refine ⟨⟨x, ⟨hx, fun σ => ?_⟩, rfl⟩, ⟨y, hxy⟩⟩
    apply A.onTorus_injective
    rw [hag σ x y hx hxy.symm, hyfix σ, hxy]
  · rintro ⟨⟨x, ⟨hx, hxfix⟩, rfl⟩, ⟨y, hxy⟩⟩
    refine ⟨⟨x, hx, rfl⟩, ⟨y, ⟨mem_dualCentre_of_liesIn hBA hx hxy.symm, fun σ => ?_⟩, hxy⟩⟩
    apply B.onTorus_injective
    rw [← hag σ x y hx hxy.symm, hxfix σ, hxy]

/-- Lying in a placed group is transitive. -/
theorem LiesIn.trans {A B C : PlacedDual D Γ} (h₁ : A.LiesIn B) (h₂ : B.LiesIn C) :
    A.LiesIn C := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨f ≫ g, by rw [Category.assoc, hg, hf]⟩

/-- A neutral centralizer in `B` lies in `B`. -/
theorem liesIn_of_isInduced {A B : PlacedDual D Γ} {θ : basedAutomorphisms D.datum D.base}
    {s : DualTorus D} (h : A.placement.IsInduced B.placement θ s) : A.LiesIn B := by
  obtain ⟨C, j, -, -, hs, ha, e, he⟩ := h
  exact ⟨e.hom ≫ identityComponentι C ≫ j, by simpa only [Category.assoc] using he⟩

end PlacedDual

/-- The three intersections of Waldspurger, §6.3, p. 168, after the restriction of
centrality. -/
theorem inducedCenterIntersections (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] :
    InducedCenterIntersectionsStatement D Γ := by
  refine ⟨fun A B hBA hag => PlacedDual.center_inf_fixed hBA hag, ?_⟩
  intro X P hP
  dsimp only
  have hT := dualNeutral_le D (twistFixed D P.θ)
  have hM'M : P.M'.LiesIn P.M := PlacedDual.liesIn_of_isInduced P.initial
  have hM'G : P.M'.LiesIn P.G := hM'M.trans P.levi
  have hGM' : P.G.center ⊓ P.M'.fixed = P.G.fixed ⊓ dualNeutral D (twistFixed D P.θ) := by
    rw [PlacedDual.center_inf_fixed hM'G hP.actionGM', hP.torusM]
  refine ⟨?_, ?_, fun q => ?_⟩
  · rw [hP.M, P.fixM', P.fixM, PlacedDual.center_inf_fixed hM'M hP.actionM, hP.torusM,
      inf_assoc, inf_eq_right.mpr hT]
  · rw [hP.G, P.fixM', P.fixG, hGM', inf_assoc, inf_eq_right.mpr hT]
  · obtain ⟨z, hz⟩ := q.property
    have hGs : (P.Gs q).LiesIn P.G := PlacedDual.liesIn_of_isInduced (P.induced q z hz)
    rw [hP.G, P.fixGs q, P.fixM', PlacedDual.center_inf_fixed hGs (hP.actionG q), hGM',
      hP.torusG q]

end Langlands.Endoscopy.Weighted
