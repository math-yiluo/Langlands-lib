import Langlands.AlgebraicGeometry.FiniteEtale.TorsorExtension
import Langlands.AlgebraicGeometry.FiniteEtale.TraitModelTorsor
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof
import Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry
import Langlands.AlgebraicGeometry.TraitModelGeometry

/-! # Finite geometric torsors detected on a dense set of points

Let `S` be a locally Noetherian scheme, `G` a finite group and `Q` a finite étale cover of `S`
with an action of `G`. If `W` is a dense set of points of `S` such that the cover is surjective
over `W` and `G` acts freely and transitively on the geometric fibres over the points of `W`,
then `Q` is a finite geometric `G`-torsor. Every connected component of `S` is open, so it meets
`W`, and the torsor criterion on a connected base (`isFiniteGeometricTorsor_of_fiber`) applies
to the restriction of `Q` to the component. Over a discrete valuation ring the generic fibre of
a universally open morphism is dense, so a finite étale `G`-cover of a smooth model whose
generic fibre is a torsor is a torsor. See `DenseTorsor.md`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Shimura.Coefficients

noncomputable section

namespace Langlands.AlgebraicGeometry.FiniteEtale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}} {G : Type u} [Group G]

section Restriction

variable (Q : Action (Cover S) G) {S' : Scheme.{u}} (f : S' ⟶ S)

/-- The deck transformations of the pullback of a `G`-cover along `f` are the pullbacks of the
deck transformations. -/
theorem pullbackAction_ρ_hom_left_fst (g : G) :
    ((((pullbackFunctor f).mapAction G).obj Q).ρ g).asHom.hom.left ≫
        pullback.fst Q.V.obj.hom f =
      pullback.fst Q.V.obj.hom f ≫ (Q.ρ g).asHom.hom.left :=
  pullbackFunctor_map_hom_left_fst f (Q.ρ g).asHom

theorem pullbackAction_ρ_hom_left_snd (g : G) :
    ((((pullbackFunctor f).mapAction G).obj Q).ρ g).asHom.hom.left ≫
        pullback.snd Q.V.obj.hom f =
      pullback.snd Q.V.obj.hom f :=
  pullbackFunctor_map_hom_left_snd f (Q.ρ g).asHom

/-- Two points of the pullback of a `G`-cover over the same point of `S'` are related by the
pulled-back deck transformation of `g` exactly when their images in the cover are related by
the deck transformation of `g`. -/
theorem pullbackAction_comp_ρ_iff {T : Scheme.{u}} (a b : T ⟶ pullback Q.V.obj.hom f)
    (hab : a ≫ pullback.snd Q.V.obj.hom f = b ≫ pullback.snd Q.V.obj.hom f) (g : G) :
    a ≫ ((((pullbackFunctor f).mapAction G).obj Q).ρ g).asHom.hom.left = b ↔
      (a ≫ pullback.fst Q.V.obj.hom f) ≫ (Q.ρ g).asHom.hom.left =
        b ≫ pullback.fst Q.V.obj.hom f := by
  constructor
  · intro h
    rw [← h, Category.assoc, Category.assoc, pullbackAction_ρ_hom_left_fst]
  · intro h
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackAction_ρ_hom_left_fst, ← Category.assoc, h]
    · rw [Category.assoc, pullbackAction_ρ_hom_left_snd, hab]

end Restriction

section Dense

variable [IsLocallyNoetherian S] [Finite G] (Q : Action (Cover S) G) (W : Set S)

/-- The hypothesis that `G` acts freely and transitively on the geometric fibres of `Q` over the
points of `W`. -/
def IsFreeTransitiveOver : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (a b : Spec (.of Ω) ⟶ Q.V.obj.left),
    a ≫ Q.V.obj.hom = b ≫ Q.V.obj.hom →
      (a ≫ Q.V.obj.hom) (IsLocalRing.closedPoint Ω) ∈ W →
        ∃! g : G, a ≫ (Q.ρ g).asHom.hom.left = b

/-- The restriction of `Q` to the connected component of a point is a finite geometric torsor,
provided the component meets `W`, `Q` is surjective over `W` and `G` acts freely and
transitively on the geometric fibres over `W`. -/
theorem isFiniteGeometricTorsor_connectedComponent (x : S)
    (hW : ∃ y ∈ connectedComponent x, y ∈ W)
    (hsurj : ∀ y ∈ W, y ∈ Set.range Q.V.obj.hom) (hfree : IsFreeTransitiveOver Q W) :
    IsFiniteGeometricTorsor (connectedComponentOpen S x).toScheme
      (((coverToEtale _).mapAction G).obj
        (((pullbackFunctor (connectedComponentOpen S x).ι).mapAction G).obj Q)) := by
  set Z := connectedComponentOpen S x
  obtain ⟨y, hyx, hyW⟩ := hW
  let z : Z.toScheme := ⟨y, hyx⟩
  have hz : Z.ι z = y := rfl
  have : IsLocallyNoetherian Z.toScheme := inferInstance
  have : ConnectedSpace Z.toScheme := connectedSpace_connectedComponentOpen S x
  obtain ⟨w, hw⟩ := hsurj y hyW
  have : Nonempty (((pullbackFunctor Z.ι).mapAction G).obj Q).V.obj.left := by
    obtain ⟨t, -, -⟩ := Scheme.Pullback.exists_preimage_pullback w z (hw.trans hz.symm)
    exact ⟨t⟩
  let Ω := AlgebraicClosure (Z.toScheme.residueField z)
  let s : Spec (.of Ω) ⟶ Z.toScheme :=
    Spec.map (CommRingCat.ofHom (algebraMap (Z.toScheme.residueField z) Ω)) ≫
      Z.toScheme.fromSpecResidueField z
  have hsz : s (IsLocalRing.closedPoint Ω) = z := by
    simp only [s, Scheme.Hom.comp_apply]
    convert Z.toScheme.fromSpecResidueField_apply z _
  refine isFiniteGeometricTorsor_of_fiber _ s (geometricFiberFinite s) ?_
  intro c c'
  have hc : c.left ≫ pullback.snd Q.V.obj.hom Z.ι = s := Over.w c
  have hc' : c'.left ≫ pullback.snd Q.V.obj.hom Z.ι = s := Over.w c'
  have hpt : ((c.left ≫ pullback.fst Q.V.obj.hom Z.ι) ≫ Q.V.obj.hom)
      (IsLocalRing.closedPoint Ω) ∈ W := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hc, Scheme.Hom.comp_apply]
    show Z.ι (s (IsLocalRing.closedPoint Ω)) ∈ W
    rw [hsz]
    exact hyW
  have hab : (c.left ≫ pullback.fst Q.V.obj.hom Z.ι) ≫ Q.V.obj.hom =
      (c'.left ≫ pullback.fst Q.V.obj.hom Z.ι) ≫ Q.V.obj.hom := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, hc,
      ← Category.assoc, hc']
  have hiff : ∀ g : G, c ≫ ((((pullbackFunctor Z.ι).mapAction G).obj Q).ρ g).asHom.hom = c' ↔
      (c.left ≫ pullback.fst Q.V.obj.hom Z.ι) ≫ (Q.ρ g).asHom.hom.left =
        c'.left ≫ pullback.fst Q.V.obj.hom Z.ι := by
    intro g
    rw [← pullbackAction_comp_ρ_iff Q Z.ι c.left c'.left (hc.trans hc'.symm) g]
    constructor
    · intro h
      exact congrArg CommaMorphism.left h
    · intro h
      exact Over.OverMorphism.ext h
  obtain ⟨g, hg, hu⟩ := hfree Ω _ _ hab hpt
  exact ⟨g, (hiff g).mpr hg, fun g' hg' => hu g' ((hiff g').mp hg')⟩

/-- **Torsors detected on a dense set.** Over a locally Noetherian scheme, a finite étale
`G`-cover that is surjective over a dense set `W` of points, and on whose geometric fibres over
`W` the group acts freely and transitively, is a finite geometric `G`-torsor. -/
theorem isFiniteGeometricTorsor_of_dense (hW : Dense W)
    (hsurj : ∀ y ∈ W, y ∈ Set.range Q.V.obj.hom) (hfree : IsFreeTransitiveOver Q W) :
    IsFiniteGeometricTorsor S (((coverToEtale S).mapAction G).obj Q) := by
  have hmeet : ∀ x : S, ∃ y ∈ connectedComponent x, y ∈ W := by
    intro x
    obtain ⟨y, hy⟩ := hW.inter_open_nonempty _ (connectedComponentOpen S x).isOpen
      ⟨x, mem_connectedComponent⟩
    exact ⟨y, hy.1, hy.2⟩
  have hZ := fun x => isFiniteGeometricTorsor_connectedComponent Q W x (hmeet x) hsurj hfree
  refine ⟨inferInstance, (inferInstance : IsFinite Q.V.obj.hom), ?_, ?_⟩
  · intro x
    let Z := connectedComponentOpen S x
    let z : Z.toScheme := ⟨x, mem_connectedComponent⟩
    obtain ⟨t, ht⟩ := (hZ x).2.2.1 z
    refine ⟨pullback.fst Q.V.obj.hom Z.ι t, ?_⟩
    change (pullback.fst Q.V.obj.hom Z.ι ≫ Q.V.obj.hom) t = x
    rw [pullback.condition, Scheme.Hom.comp_apply]
    rw [show (pullback.snd Q.V.obj.hom Z.ι) t = z from ht]
    rfl
  · intro Ω _ _ a b hab
    let x := (a ≫ Q.V.obj.hom) (IsLocalRing.closedPoint Ω)
    let Z := connectedComponentOpen S x
    have hrange : Set.range (a ≫ Q.V.obj.hom) ⊆ Set.range Z.ι := by
      rintro _ ⟨q, rfl⟩
      rw [Subsingleton.elim q (IsLocalRing.closedPoint Ω), Scheme.Opens.range_ι]
      exact mem_connectedComponent
    let tZ : Spec (.of Ω) ⟶ Z.toScheme := IsOpenImmersion.lift Z.ι _ hrange
    have htZ : tZ ≫ Z.ι = a ≫ Q.V.obj.hom := IsOpenImmersion.lift_fac _ _ _
    let aZ : Spec (.of Ω) ⟶ pullback Q.V.obj.hom Z.ι := pullback.lift a tZ htZ.symm
    let bZ : Spec (.of Ω) ⟶ pullback Q.V.obj.hom Z.ι := pullback.lift b tZ (htZ.trans hab).symm
    have hsnd : aZ ≫ pullback.snd Q.V.obj.hom Z.ι = bZ ≫ pullback.snd Q.V.obj.hom Z.ι := by
      simp only [aZ, bZ, pullback.lift_snd]
    obtain ⟨g, hg, hu⟩ := (hZ x).2.2.2 Ω aZ bZ hsnd
    have hiff : ∀ g' : G, aZ ≫ ((((pullbackFunctor Z.ι).mapAction G).obj Q).ρ g').asHom.hom.left =
        bZ ↔ a ≫ (Q.ρ g').asHom.hom.left = b := by
      intro g'
      have := pullbackAction_comp_ρ_iff Q Z.ι aZ bZ hsnd g'
      simpa only [aZ, bZ, pullback.lift_fst] using this
    exact ⟨g, (hiff g).mp hg, fun g' hg' => hu g' ((hiff g').mpr hg')⟩

end Dense

section Trait

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]
  {X 𝒳 : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of K)}
  (f : 𝒳 ⟶ Spec (CommRingCat.of O)) {j : X ⟶ 𝒳}

/-- **Torsors over smooth models.** Let `f : 𝒳 ⟶ Spec O` be smooth over a discrete valuation
ring `O` with fraction field `K`, with generic fibre `j : X ⟶ 𝒳`. A finite étale `G`-cover of `𝒳`, surjective
over the generic fibre, on whose geometric fibres over the generic fibre `G` acts freely and
transitively, is a finite geometric `G`-torsor. -/
theorem isFiniteGeometricTorsor_of_smooth_generic [Smooth f] [Finite G]
    (h : IsPullback j p f (Spec.map (CommRingCat.ofHom (algebraMap O K))))
    (Q : Action (Cover 𝒳) G) (hsurj : ∀ y ∈ Set.range j, y ∈ Set.range Q.V.obj.hom)
    (hfree : IsFreeTransitiveOver Q (Set.range j)) :
    IsFiniteGeometricTorsor 𝒳 (((coverToEtale 𝒳).mapAction G).obj Q) := by
  have := isLocallyNoetherian_of_smooth_trait f
  exact isFiniteGeometricTorsor_of_dense Q (Set.range j) (TraitModel.dense_range_of_isPullback h)
    hsurj hfree

end Trait

end Langlands.AlgebraicGeometry.FiniteEtale
