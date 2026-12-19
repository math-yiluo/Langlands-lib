import Langlands.Ngo.Hitchin.RegularPicardSheaves
import Langlands.Ngo.Hitchin.PointedAnisotropicProof
import Langlands.Ngo.Hitchin.PointedPicardSheavesProof
import Langlands.Ngo.Hitchin.PicardFamilyChartProof
import Langlands.AlgebraicGeometry.EtaleFamilyDescentProof
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints

/-! # Picard component sheaves by descent from pointed charts -/

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.EtaleFamilyComponents
open Langlands.AlgebraicGeometry.EtaleRelationQuotient

universe u v w d e

namespace Langlands.Ngo.Hitchin

namespace RegularPicard

variable {B : Scheme.{u}} {X A S : Over B} {T C : Over X.left}

/-- Pulling back through the regular parameter gives the pointed parameter. -/
private theorem pointed_eq [Smooth X.hom] (rs : C.left.Opens) (a : Parameter X C A)
    (π : T ⟶ C) (x : Over.mk (𝟙 B) ⟶ X) :
    (Over.pullback X.hom).map (pointedToRegular X rs a π x) ≫ regularParameter X rs a =
      pointedParameter X rs a π x := by
  rw [regularParameter, ← Category.assoc, ← Functor.map_comp, pointedParameter]
  congr 2
  apply Over.OverMorphism.ext
  change forgetToRegular X rs a π (fixedMark X x A) ≫ (genericallyRegular X rs a).ι = _
  rw [forgetToRegular, Category.assoc, Scheme.homOfLE_ι]
  rfl

variable {J : CommGroupScheme C.left} {a : Parameter X C A}

/-- The test projection can use any equal expression for the map to the ground scheme. -/
private theorem affine_test {Y : Scheme.{u}} (z : Y ⟶ A.left) (b : Y ⟶ B) (hb : z ≫ A.hom = b)
    (h : IsAffineHom (centralizer X J ((Over.pullback X.hom).map
      (Over.homMk z hb : Over.mk b ⟶ A) ≫ a)).X.hom) :
    IsAffineHom (testCentralizer X J a (Over.mk z)).X.hom := by
  subst b
  exact h

/-- Over a geometric point lifting to a chart, the chart's affineness hypothesis suffices. -/
private theorem affine_of_lift {c : Parameter X C S} (f : S ⟶ A) [Etale f.left]
    (hf : (Over.pullback X.hom).map f ≫ a = c) (hc : GeometricCentralizersAffine X J c)
    (p : Geometric A.left) (hp : p.s (IsLocalRing.closedPoint p.K) ∈ Set.range f.left) :
    IsAffineHom (testCentralizer X J a (Over.mk p.s)).X.hom := by
  obtain ⟨s, hs⟩ := LangWeil.SpaceFamily.exists_lift_of_mem_range f.left (Ω := p.K) p.s hp
  rw [← hs]
  apply affine_test (s ≫ f.left) (s ≫ S.hom) (by rw [Category.assoc, Over.w])
  let t : Over.mk (s ≫ S.hom) ⟶ S := Over.homMk s rfl
  change IsAffineHom (centralizer X J ((Over.pullback X.hom).map (t ≫ f) ≫ a)).X.hom
  rw [Functor.map_comp, Category.assoc, hf]
  exact hc ⟨p.K, s⟩

/-- Descend one system of quotients. Keep its identifications on each chart to
compare the restriction of any global realization with the same quotient. -/
private theorem descend [Smooth J.X.hom] {ι : Type*} {N : Type u} [AddCommGroup N]
    (S : ι → Over B) (c : ∀ i, Parameter X C (S i)) (f : ∀ i, S i ⟶ A)
    (het : ∀ i, Etale (f i).left) (cover : ∀ y : A.left, ∃ i, y ∈ Set.range (f i).left)
    (hf : ∀ i, (Over.pullback X.hom).map (f i) ≫ a = c i)
    (hc : ∀ i, GeometricCentralizersAffine X J (c i))
    (q : ∀ i, GeometricComponentMaps (geometricPicardGroup X J (c i) (hc i)) N)
    (L : ∀ i, (S i).left → AddSubgroup N)
    (hr : ∀ i, Realizes (picardFamilies X J (c i) (hc i)) (q i) (L i)) :
    Nonempty (PicardComponentSheaf X J a) ∧
    ∀ (F : PicardComponentSheaf X J a) (i : ι),
      letI := het i
      F.RestrictsBy (c i) (f i) (hc i) (q i) (L i) := by
  have ha : GeometricCentralizersAffine X J a := by
    intro p
    obtain ⟨i, hi⟩ := cover (p.s (IsLocalRing.closedPoint p.K))
    let := het i
    exact affine_of_lift (f i) (hf i) (hc i) p hi
  have stable : Stable (picardFamilies X J a ha) := by
    have : Etale (𝟙 A : A ⟶ A).left := inferInstanceAs (Etale (𝟙 A.left))
    exact (picardFamilyChart B X A A C J a a (𝟙 A) (by simp) ha ha).1
  have localChart (i : ι) :
      letI := het i
      ∃ e d, IsPicardChartEquiv X J a (c i) (f i) ha (hc i) e ∧
        Identifies (picardFamilies X J (c i) (hc i)) (q i) (L i) d ∧
        RepresentsOn (picardFamilies X J a ha) (f i).left
          (G := sheaf (L i)) (chartStalks d e) := by
    let := het i
    obtain ⟨_, ⟨e, he, _⟩, h⟩ :=
      picardFamilyChart B X A (S i) C J a (c i) (f i) (hf i) ha (hc i)
    obtain ⟨d, hd, hR⟩ := hr i
    exact ⟨e, d, he, ⟨hd, hR⟩, ((h e he).2 (sheaf (L i)) d).mp hR⟩
  have H := etaleFamilyDescent.{u, u+1} A.left (geometricPicardGroup X J a ha)
      (picardFamilies X J a ha) stable (by
    intro y
    obtain ⟨i, hi⟩ := cover y
    obtain ⟨e, d, _, _, h⟩ := localChart i
    exact ⟨(S i).left, (f i).left, het i, hi, sheaf (L i), chartStalks d e, h⟩)
  constructor
  · obtain ⟨F, e, he⟩ := H.1
    exact ⟨⟨ha, F, e, he⟩⟩
  · intro F i
    let := het i
    obtain ⟨e, d, he, hd, h⟩ := localChart i
    exact ⟨e, d, he, hd, H.2 F.obj F.stalks F.sections (S i).left (f i).left
      (sheaf (L i)) (chartStalks d e) h⟩

end RegularPicard

open RegularPicard

/-- Both component sheaves on the generically regular base and their canonical
comparison with the prescribed quotients on every pointed chart. -/
theorem regularPicardSheaves : RegularPicardSheavesStatement.{u, v, w, d, e} := by
  intro k _ _ X _ _ _ A _ T C π _ rs _ P _ a J J' _ _ _ _ i hi
    I M _ N _ _ _ R G _ _ ρ K _ _ _ W₀ D c
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let Mark := Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X
  let S := pointedSpace X rs a π
  let b := pointedParameter X rs a π
  let f := pointedToRegular X rs a π
  let p := fun x : Mark => (D x).label ∘ (D x).strata.label
  obtain ⟨het, cover, _⟩ := pointedAnisotropic.{u, d, u} k X A T C π rs a
  have localModels (x : Mark) :
      Realizes (picardFamilies X J (b x) (D x).full.affine) (D x).full.q
        (componentRelations ρ W₀ ∘ p x) ∧
      Realizes (picardFamilies X J' (b x) (D x).neutral.affine) (D x).neutral.q
        (neutralRelations ρ ∘ p x) := by
    obtain ⟨⟨_, _, hn, _⟩, ⟨_, _, hf, _⟩, _⟩ :=
      pointedPicardSheaves k X A T C π rs P a x (D x).r (D x).lift
      J J' (CommGroupScheme.groupHom i) hi I M N R (D x).full (D x).neutral
      (D x).strata G ρ K W₀ (D x).label (D x).mono (D x).neutralDual (D x).fullDual
    exact ⟨hf, hn⟩
  have full := descend (a := c) (J := J) S b f het cover (pointed_eq rs a π)
    (fun x => (D x).full.affine) (fun x => (D x).full.q)
    (fun x => componentRelations ρ W₀ ∘ p x) (fun x => (localModels x).1)
  have neutral := descend (a := c) (J := J') S b f het cover (pointed_eq rs a π)
    (fun x => (D x).neutral.affine) (fun x => (D x).neutral.q)
    (fun x => neutralRelations ρ ∘ p x) (fun x => (localModels x).2)
  exact ⟨⟨full.1, neutral.1⟩, fun F F' x => ⟨het x, full.2 F x, neutral.2 F' x⟩⟩

end Langlands.Ngo.Hitchin
