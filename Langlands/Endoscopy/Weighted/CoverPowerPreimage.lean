import Langlands.Endoscopy.Weighted.TorusPowerProduct

/-! # Restricting a power section to a subgroup and its full preimage -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CentralProjection.PowerSection
open GroupScheme SubgroupFunctor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {S : Scheme.{u}} {A G H : GroupScheme S} {π : A ⟶ G} {n : ℕ}

/-- The section descends to the full preimage since a subgroup contains
every positive power of each of its generalized points. -/
theorem onPreimage (D : PowerSection π n) {P T : GroupScheme S}
    (u : P ⟶ A) (v : T ⟶ G) (hu : Mono u.hom.hom) (hv : Mono v.hom.hom)
    (h : ∀ (V : Over S) (x : V ⟶ A.X),
      x ≫ π.hom.hom ∈ (range v).carrier V ↔ x ∈ (range u).carrier V) :
    ∃ f : P ⟶ T, f ≫ v = u ≫ π ∧ Nonempty (PowerSection f n) := by
  have h₁ : u.hom.hom ∈ (range u).carrier P.X := mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨f,hf⟩ := mem_range.mp ((h _ _).mpr h₁)
  have : IsMonHom f := Semidirect.isMonHom_of_mul_comp _ fun x y => by
    apply (cancel_mono v.hom.hom).mp
    rw [MonObj.mul_comp (x ≫ f) (y ≫ f) v.hom.hom, Category.assoc, Category.assoc,
      Category.assoc, hf, MonObj.mul_comp]
  have h₂ : (v.hom.hom ≫ D.lift) ≫ π.hom.hom ∈ (range v).carrier T.X := by
    rw [D.image_lift]
    exact Subgroup.pow_mem _ (mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩) _
  obtain ⟨g,hg⟩ := mem_range.mp ((h _ _).mp h₂)
  refine ⟨Grp.homMk f, Grp.hom_ext _ _ hf, ⟨⟨g, ?_, ?_⟩⟩⟩
  · apply (cancel_mono u.hom.hom).mp
    change (f ≫ g) ≫ u.hom.hom = ((𝟙 P.X) ^ n) ≫ u.hom.hom
    rw [Category.assoc, hg, ← Category.assoc, hf, D.lift_image,
      MonObj.pow_comp, Category.id_comp]
  · apply (cancel_mono v.hom.hom).mp
    change (g ≫ f) ≫ v.hom.hom = ((𝟙 T.X) ^ n) ≫ v.hom.hom
    rw [Category.assoc, hf, ← Category.assoc, hg, D.image_lift,
      MonObj.pow_comp, Category.id_comp]

variable {Z W T : CommGroupScheme S} {z : Z.toGrp ⟶ G} {i : H ⟶ G}
  {hz : IsCentral z} {w : W.toGrp ⟶ H} {v : T.toGrp ⟶ G}

/-- Keep the centre coordinate and include the second coordinate. -/
def productInclusion (Z : CommGroupScheme S) (w : W.toGrp ⟶ H) :
    (CommGroupScheme.prod Z W).toGrp ⟶ Z.toGrp ⊗ H :=
  Grp.homMk (CartesianMonoidalCategory.lift (fst Z.X W.X) (snd Z.X W.X ≫ w.hom.hom))

private theorem prod_fst {V : Over S} (x : V ⟶ (CommGroupScheme.prod Z W).X) :
    (x ≫ (productInclusion Z w).hom.hom) ≫ fst Z.X H.X = x ≫ fst Z.X W.X := by
  rw [Category.assoc]
  exact congrArg (fun t => x ≫ t) (lift_fst (fst Z.X W.X) (snd Z.X W.X ≫ w.hom.hom))

private theorem prod_snd {V : Over S} (x : V ⟶ (CommGroupScheme.prod Z W).X) :
    (x ≫ (productInclusion Z w).hom.hom) ≫ snd Z.X H.X =
      (x ≫ snd Z.X W.X) ≫ w.hom.hom := by
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun t => x ≫ t) (lift_snd (fst Z.X W.X) (snd Z.X W.X ≫ w.hom.hom))

theorem productInclusion_mono (Z : CommGroupScheme S) (hw : Mono w.hom.hom) :
    Mono (productInclusion Z w).hom.hom := by
  constructor
  intro V x y h
  apply (productPointsEquiv Z.toGrp W.toGrp V).injective
  apply Prod.ext
  · simpa only [productPointsEquiv_fst, prod_fst] using congrArg (fun t => t ≫ fst Z.X H.X) h
  · apply (cancel_mono w.hom.hom).mp
    simpa only [productPointsEquiv_snd, prod_snd] using congrArg (fun t => t ≫ snd Z.X H.X) h

theorem productInclusion_mem {V : Over S} (x : V ⟶ (Z.toGrp ⊗ H).X) :
    x ∈ (range (productInclusion Z w)).carrier V ↔ x ≫ snd Z.X H.X ∈ (range w).carrier V := by
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := mem_range.mp hx
    exact mem_range.mpr ⟨y ≫ snd Z.X W.X, (prod_snd y).symm⟩
  · intro hx
    obtain ⟨y,hy⟩ := mem_range.mp hx
    refine mem_range.mpr ⟨CartesianMonoidalCategory.lift (x ≫ fst Z.X H.X) y, ?_⟩
    apply (productPointsEquiv Z.toGrp H V).injective
    apply Prod.ext
    · rw [productPointsEquiv_fst, productPointsEquiv_fst, prod_fst, lift_fst]
    · rw [productPointsEquiv_snd, productPointsEquiv_snd, prod_snd, lift_snd, hy]

/-- Restrict the ambient central product to a commutative subgroup containing
the central factor, taking its entire inverse image in the other factor. -/
theorem onProduct (D : PowerSection (prodHom z i (hz.commute_values _)) n)
    (hw : Mono w.hom.hom) (hv : Mono v.hom.hom) (hc : range z ≤ range v)
    (hp : ∀ (V : Over S) (x : V ⟶ H.X),
      x ≫ i.hom.hom ∈ (range v).carrier V ↔ x ∈ (range w).carrier V) :
    ∃ f : CommGroupScheme.prod Z W ⟶ T,
      CommGroupScheme.groupHom f ≫ v = productInclusion Z w ≫ prodHom z i (hz.commute_values _) ∧
      Nonempty (PowerSection (CommGroupScheme.groupHom f) n) := by
  have h (V : Over S) (x : V ⟶ (Z.toGrp ⊗ H).X) :
      x ≫ (prodHom z i (hz.commute_values _)).hom.hom ∈ (range v).carrier V ↔
        x ∈ (range (productInclusion Z w)).carrier V := by
    have ha : (x ≫ fst Z.X H.X) ≫ z.hom.hom ∈ (range v).carrier V :=
      hc V (mem_range.mpr ⟨_,rfl⟩)
    rw [comp_prodHom, productPointsEquiv_fst, productPointsEquiv_snd,
      Subgroup.mul_mem_cancel_left _ ha, hp, productInclusion_mem]
  obtain ⟨f,hf,hD⟩ := D.onPreimage _ _ (productInclusion_mono Z hw) hv h
  exact ⟨Additive.ofMul f,hf,hD⟩

end Langlands.Endoscopy.Weighted.CentralProjection.PowerSection
