import Langlands.Ngo.KostantOrbitDimension
import Langlands.AlgebraicGeometry.ClosedRationalPoints

/-! # Detecting the image of a section orbit using orbit closures -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 6144

section Families

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
  {b : SchemeAction G Z} {ε : C ⟶ Z} {χ : Z ⟶ C}
  {K : Type u} [Field K] {j : Spec (CommRingCat.of K) ⟶ S}

lemma act_mem_orbitOver (b : SchemeAction G Z) (x : Over.mk j ⟶ Z) (g : Over.mk j ⟶ G.X) :
    (lift (b.act g x) (𝟙 (Over.mk j))).left (IsLocalRing.closedPoint K) ∈
      Set.range (orbitOver b x).left := by
  refine ⟨(lift g (𝟙 (Over.mk j))).left (IsLocalRing.closedPoint K), ?_⟩
  have he : lift g (𝟙 (Over.mk j)) ≫ orbitOver b x = lift (b.act g x) (𝟙 _) := by
    rw [comp_orbitOver, lift_fst, lift_snd_assoc, Category.id_comp, lift_snd]
  exact congrArg (fun a => a.left (IsLocalRing.closedPoint K)) he

lemma act_mem_sectionOrbit (b : SchemeAction G Z) (ε : C ⟶ Z)
    (g : Over.mk j ⟶ G.X) (a : Over.mk j ⟶ C) :
    (b.act g (a ≫ ε)).left (IsLocalRing.closedPoint K) ∈ Set.range (sectionOrbit b ε).left := by
  refine ⟨(lift g a).left (IsLocalRing.closedPoint K), ?_⟩
  have he : lift g a ≫ sectionOrbit b ε = b.act g (a ≫ ε) := by
    rw [sectionOrbit, b.naturality, lift_fst, lift_snd_assoc]
  exact congrArg (fun f => f.left (IsLocalRing.closedPoint K)) he

variable [IsAlgClosed K]

lemma exists_act_section_of_mem [LocallyOfFiniteType (sectionOrbit b ε).left]
    (hb : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C) (x : Over.mk j ⟶ Z)
    (hx : x.left (IsLocalRing.closedPoint K) ∈ Set.range (sectionOrbit b ε).left) :
    ∃ g : Over.mk j ⟶ G.X, b.act g ((x ≫ χ) ≫ ε) = x := by
  obtain ⟨z, hz⟩ := exists_rationalPoint_lift_of_mem_range (sectionOrbit b ε).left x.left hx
  let a : Over.mk j ⟶ G.X ⊗ C := Over.homMk z (by
    rw [← Over.w (sectionOrbit b ε), ← Category.assoc, hz]
    exact Over.w x)
  have he : a ≫ sectionOrbit b ε = x := Over.OverMorphism.ext hz
  have hc : x ≫ χ = a ≫ snd G.X C := by
    rw [← he, Category.assoc, sectionOrbit_comp_of_invariant hb hε]
  refine ⟨a ≫ fst G.X C, ?_⟩
  rw [hc, Category.assoc, ← b.naturality]
  exact he

lemma act_mem_sectionOrbit_iff [LocallyOfFiniteType (sectionOrbit b ε).left]
    (hb : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C) (x : Over.mk j ⟶ Z)
    (g : Over.mk j ⟶ G.X) :
    (b.act g x).left (IsLocalRing.closedPoint K) ∈ Set.range (sectionOrbit b ε).left ↔
      x.left (IsLocalRing.closedPoint K) ∈ Set.range (sectionOrbit b ε).left := by
  have h (y : Over.mk j ⟶ Z) (h : y.left (IsLocalRing.closedPoint K) ∈
      Set.range (sectionOrbit b ε).left) (a : Over.mk j ⟶ G.X) :
      (b.act a y).left (IsLocalRing.closedPoint K) ∈ Set.range (sectionOrbit b ε).left := by
    obtain ⟨c, hc⟩ := exists_act_section_of_mem hb hε y h
    exact (congrArg (fun z => (b.act a z).left (IsLocalRing.closedPoint K)) hc ▸
      (by rw [← b.act_mul]; exact act_mem_sectionOrbit _ _ _ _) :
        (b.act a y).left (IsLocalRing.closedPoint K) ∈ Set.range (sectionOrbit b ε).left)
  refine ⟨fun hg => ?_, fun hx => h x hx g⟩
  simpa only [← b.act_mul, inv_mul_cancel, b.act_one] using h _ hg g⁻¹

/-- Test containment of a geometric orbit in a closed subset on rational points. -/
theorem orbitOver_range_subset [LocallyOfFiniteType G.X.hom]
    (b : SchemeAction G Z) (x : Over.mk j ⟶ Z) {F : Set (Z ⊗ Over.mk j).left} (hF : IsClosed F)
    (h : ∀ g : Over.mk j ⟶ G.X,
      (lift (b.act g x) (𝟙 (Over.mk j))).left (IsLocalRing.closedPoint K) ∈ F) :
    Set.range (orbitOver b x).left ⊆ F := by
  rintro _ ⟨z, rfl⟩
  by_contra hz
  let T := Over.mk j
  let X : Over (Spec (CommRingCat.of K)) := Over.mk (pullback.snd G.X.hom j)
  let U : X.left.Opens := ⟨(orbitOver b x).left ⁻¹' Fᶜ,
    hF.isOpen_compl.preimage (orbitOver b x).left.continuous⟩
  have : LocallyOfFiniteType X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom j))
  obtain ⟨a, ha⟩ := Langlands.AlgebraicGeometry.ClosedRationalPoints.exists_rationalPoint_mem
    (X := X) U ⟨z, hz⟩
  have hw : a.left ≫ pullback.snd G.X.hom j = 𝟙 _ := Over.w a
  let u : T ⟶ G.X ⊗ T := Over.homMk a.left (by
    change a.left ≫ pullback.fst G.X.hom j ≫ G.X.hom = j
    rw [pullback.condition, ← Category.assoc, hw, Category.id_comp])
  have hu : u ≫ snd G.X T = 𝟙 T := Over.OverMorphism.ext hw
  have he : u ≫ orbitOver b x = lift (b.act (u ≫ fst G.X T) x) (𝟙 T) := by
    rw [comp_orbitOver, ← Category.assoc u (snd G.X T), hu, Category.id_comp]
  apply ha
  change (u ≫ orbitOver b x).left (IsLocalRing.closedPoint K) ∈ F
  rw [he]
  exact h _

end Families

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {p : SplitPinning G} {b : SchemeAction G (vectorScheme G)}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum} {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  {j : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)}

/-- A regular point whose orbit lies in the closure of the section orbit in
the same geometric fibre already belongs to the section image up to translation. -/
theorem mem_sectionOrbit_of_closure (hb : RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε) (hs : Smooth (sectionOrbit b ε).left) (x : Over.mk j ⟶ vectorScheme G)
    (hx : x.left (IsLocalRing.closedPoint K) ∈ lieRegularSet p b)
    (hcl : ∀ g : Over.mk j ⟶ G.X,
      (lift (b.act g x) (𝟙 (Over.mk j))).left (IsLocalRing.closedPoint K) ∈
        closure (Set.range (orbitOver b ((x ≫ χ) ≫ ε)).left)) :
    x.left (IsLocalRing.closedPoint K) ∈ Set.range (sectionOrbit b ε).left := by
  have hsG := p.isConnectedReductive.smooth
  have := p.isConnectedReductive.isReductive.geometricallyIrreducible
  have := smooth_lie_vectorScheme G
  obtain ⟨d, hd⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
    _ _ G.X.hom hsG p.isConnectedReductive.connectedSpace
  let T := Over.mk j
  let y := (x ≫ χ) ≫ ε
  let t := IsLocalRing.closedPoint K
  have he := orbitOver_closure_eq b x y hd (r := Module.finrank ℤ (characterLattice p.torus)) hx
    (dim_stab_section hb hχ hε hs ((x ≫ χ).left t)) (orbitOver_range_subset b x isClosed_closure hcl)
  let F : Set (vectorScheme G ⊗ T).left :=
    (fst (vectorScheme G) T).left ⁻¹' (Set.range (sectionOrbit b ε).left)ᶜ
  have hF : IsClosed F := (sectionOrbit b ε).left.isOpenMap.isOpen_range.isClosed_compl.preimage
    (fst (vectorScheme G) T).left.continuous
  by_contra hn
  have hsub : Set.range (orbitOver b x).left ⊆ F := by
    apply orbitOver_range_subset b x hF
    intro g
    change (lift (b.act g x) (𝟙 T) ≫ fst (vectorScheme G) T).left t ∉ _
    rw [lift_fst, act_mem_sectionOrbit_iff (hχ.adjoint_hom b hb) hε.1]
    exact hn
  have hcy := closure_minimal hsub hF
  rw [he] at hcy
  have hnot := hcy (subset_closure (act_mem_orbitOver b y 1))
  change (lift (b.act 1 y) (𝟙 T) ≫ fst (vectorScheme G) T).left t ∉ _ at hnot
  rw [lift_fst] at hnot
  exact hnot (act_mem_sectionOrbit b ε 1 (x ≫ χ))

end Langlands.Ngo
