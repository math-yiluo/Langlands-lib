import Langlands.GroupScheme.Reductive.CentralCoverEtaleDescent
import Langlands.GroupScheme.Reductive.AffinePinnedAtlasTransitions
import Langlands.GroupScheme.Descent.DisjointGroupGluing
import Langlands.GroupScheme.NormalQuotientReductiveGluing

/-! # Simply connected central covers glued over a pinned affine atlas -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme

namespace Descent

variable {S U T V : Scheme.{u}} (p : U ⟶ S) {G : GroupScheme S}

/-- Two maps into a twice pulled-back group scheme agree when their projections to the
original group scheme agree. -/
theorem hom_ext_toOriginal (G : GroupScheme S) (r : T ⟶ U) {H : GroupScheme T}
    {a b : H ⟶ (baseChange r).obj ((baseChange p).obj G)}
    (h : a.hom.hom.left ≫ pullback.fst ((baseChange p).obj G).X.hom r ≫
        pullback.fst G.X.hom p =
      b.hom.hom.left ≫ pullback.fst ((baseChange p).obj G).X.hom r ≫
        pullback.fst G.X.hom p) : a = b := by
  apply (cancel_mono (pullbackComparison p r (r ≫ p) rfl G).hom).mp
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simpa only [Grp.comp_hom_hom, Over.comp_left, Category.assoc,
      pullbackComparison_hom_fst] using h
  · exact (Over.w (a ≫ (pullbackComparison p r (r ≫ p) rfl G).hom).hom.hom).trans
      (Over.w (b ≫ (pullbackComparison p r (r ≫ p) rfl G).hom).hom.hom).symm

@[reassoc] private theorem baseChange_map_fst' {X Y : Scheme.{u}} (f : X ⟶ Y)
    {G H : GroupScheme Y} (a : G ⟶ H) :
    ((baseChange f).map a).hom.hom.left ≫ pullback.fst H.X.hom f =
      pullback.fst G.X.hom f ≫ a.hom.hom.left :=
  pullback.lift_fst _ _ _

/-- The canonical identification of two pullbacks of `G_U` along maps `a b : T ⟶ U` with the
same composite to `S`. -/
def pullbackIdentification (a b : T ⟶ U) (k : T ⟶ S) (ha : a ≫ p = k) (hb : b ≫ p = k)
    (G : GroupScheme S) :
    (baseChange a).obj ((baseChange p).obj G) ≅ (baseChange b).obj ((baseChange p).obj G) :=
  pullbackComparison p a k ha G ≪≫ (pullbackComparison p b k hb G).symm

/-- The canonical identification does not change the projection to the original group. -/
@[reassoc] theorem pullbackIdentification_fst (a b : T ⟶ U) (k : T ⟶ S) (ha : a ≫ p = k)
    (hb : b ≫ p = k) (G : GroupScheme S) :
    (pullbackIdentification p a b k ha hb G).hom.hom.hom.left ≫
        pullback.fst ((baseChange p).obj G).X.hom b ≫ pullback.fst G.X.hom p =
      pullback.fst ((baseChange p).obj G).X.hom a ≫ pullback.fst G.X.hom p := by
  change ((pullbackComparison p a k ha G).hom.hom.hom.left ≫
    (pullbackComparison p b k hb G).inv.hom.hom.left) ≫ _ ≫ _ = _
  simp only [Category.assoc, pullbackComparison_inv_fst, pullbackComparison_hom_fst]

/-- Pulling the canonical identification back gives the canonical identification. -/
theorem pullIso_pullbackIdentification (a b : T ⟶ U) (k : T ⟶ S) (ha : a ≫ p = k)
    (hb : b ≫ p = k) (G : GroupScheme S) (q : V ⟶ T) {r s : V ⟶ U}
    (hr : q ≫ a = r) (hs : q ≫ b = s) :
    pullIso q hr hs (pullbackIdentification p a b k ha hb G) =
      pullbackIdentification p r s (q ≫ k)
        (by rw [← hr, Category.assoc, ha]) (by rw [← hs, Category.assoc, hb]) G := by
  apply Iso.ext
  apply hom_ext_toOriginal p G s
  rw [pullbackIdentification_fst]
  simp only [pullIso_hom, pullHom, Grp.comp_hom_hom, Over.comp_left, Category.assoc]
  rw [pullbackComparison_hom_fst_assoc, baseChange_map_fst'_assoc,
    pullbackIdentification_fst]
  exact pullbackComparison_inv_fst_assoc a q r hr ((baseChange p).obj G)
    (pullback.fst G.X.hom p)

variable {𝒞 : GroupScheme U} (π : 𝒞 ⟶ (baseChange p).obj G)

/-- An isomorphism between the pullbacks of `𝒞` along `a` and `b` that lifts, through `π`,
the canonical identification of the corresponding pullbacks of `G_U`. -/
def LiftsIdentification (a b : T ⟶ U) (k : T ⟶ S) (ha : a ≫ p = k) (hb : b ≫ p = k) :
    Prop :=
  ∃ e : (baseChange a).obj 𝒞 ≅ (baseChange b).obj 𝒞,
    e.hom ≫ (baseChange b).map π =
      (baseChange a).map π ≫ (pullbackIdentification p a b k ha hb G).hom

/-- Lifts of the canonical identification glue along any disjoint decomposition of the test
scheme. -/
theorem liftsIdentification_of_components {I : Type u} {Z : I → Scheme.{u}}
    (q : ∀ i, Z i ⟶ T) [IsIso (Sigma.desc q)] (a b : T ⟶ U) (k : T ⟶ S)
    (ha : a ≫ p = k) (hb : b ≫ p = k)
    (h : ∀ i, LiftsIdentification p π (q i ≫ a) (q i ≫ b) (q i ≫ k)
      (by rw [Category.assoc, ha]) (by rw [Category.assoc, hb])) :
    LiftsIdentification p π a b k ha hb := by
  choose e he using h
  refine ⟨DisjointComponents.pullbackIsoAlong q (fun _ => rfl) (fun _ => rfl) e, ?_⟩
  apply DisjointComponents.pullHom_ext_along q (fun _ => rfl) (fun _ => rfl)
  intro i
  rw [pullHom_comp (q i) rfl rfl rfl, pullHom_comp (q i) rfl rfl rfl, pullHom_map,
    pullHom_map]
  have h₁ := congrArg Iso.hom
    (DisjointComponents.pullIso_pullbackIsoAlong q (fun _ => rfl) (fun _ => rfl) e i)
  have h₂ := congrArg Iso.hom
    (pullIso_pullbackIdentification p a b k ha hb G (q i) rfl rfl)
  rw [pullIso_hom] at h₁ h₂
  rw [h₁, h₂]
  exact he i

end Descent

namespace AffinePinnedAtlas

open Descent CoproductComponents

variable {S T : Scheme.{u}} {G : GroupScheme S} (A : AffinePinnedAtlas G)

/-- Central isogenies onto the pullbacks of `G` to all charts of a pinned affine atlas, from
reductive group schemes with simply connected geometric fibres, such that the canonical
identification of the pullbacks of `G` along any two chart coordinates with the same image
in `S` lifts to the covers. -/
structure CentralCovers where
  /-- The cover over each chart. -/
  cover : ∀ i : S, GroupScheme (A.chart i).model.base
  /-- Its map to the pullback of `G` to the chart. -/
  toChart : ∀ i : S, cover i ⟶ (baseChange (A.chart i).map).obj G
  isReductive : ∀ i : S, IsReductive (cover i)
  isFibrewiseSimplyConnected : ∀ i : S, IsFibrewiseSimplyConnected (cover i)
  isCentralIsogeny : ∀ i : S, IsCentralIsogeny (toChart i)
  exists_lift : ∀ (i j : S) {T : Scheme.{u}} (f : T ⟶ (A.chart i).model.base)
    (g : T ⟶ (A.chart j).model.base) (k : T ⟶ S) (hf : f ≫ (A.chart i).map = k)
    (hg : g ≫ (A.chart j).map = k),
    ∃ e : (baseChange f).obj (cover i) ≅ (baseChange g).obj (cover j),
      e.hom ≫ (baseChange g).map (toChart j) ≫
          (pullbackComparison (A.chart j).map g k hg G).hom =
        (baseChange f).map (toChart i) ≫ (pullbackComparison (A.chart i).map f k hf G).hom

/-- The chart inclusions decompose the atlas space. -/
instance inclusion_isIso : IsIso (Sigma.desc A.inclusion) := by
  simpa only [inclusion, Sigma.desc_ι] using (inferInstance : IsIso (𝟙 A.space))

variable {A} (K : A.CentralCovers)

namespace CentralCovers

instance (i : S) : IsAffineHom (K.cover i).X.hom := (K.isReductive i).isAffineHom

instance (i : S) : Smooth (K.cover i).X.hom := (K.isReductive i).smooth

/-- The chart covers glued over the disjoint union of the charts. -/
def group : GroupScheme A.space := DisjointGroupGluing.group A.inclusion K.cover

/-- The glued cover restricts to the given cover on each chart. -/
def componentIso (i : S) : (baseChange (A.inclusion i)).obj K.group ≅ K.cover i :=
  DisjointGroupGluing.componentIso A.inclusion K.cover i

instance : IsAffineHom K.group.X.hom := by
  unfold group
  infer_instance

instance : Smooth K.group.X.hom := by
  have h₁ : Smooth (Limits.Sigma.map fun i => (K.cover i).X.hom) :=
    P2MW.S_AlgebraicGeometry_IsZariskiLocalAtTarget_sigmaMap.solution @Smooth
      (fun i => (K.cover i).X.hom) fun i => inferInstance
  have h₂ : Smooth (DisjointGroupGluing.underlying A.inclusion K.cover).hom := by
    rw [DisjointGroupGluing.underlying_hom]
    infer_instance
  unfold group
  rw [DisjointGroupGluing.group_X_hom]
  infer_instance

/-- The glued map from the glued cover to the pullback of `G` to the atlas space. -/
def groupHom : K.group ⟶ (baseChange A.projection).obj G :=
  DisjointComponents.groupHom A.inclusion (fun i => (K.componentIso i).hom ≫ K.toChart i ≫
    (pullbackComparison A.projection (A.inclusion i) (A.chart i).map
      (A.inclusion_projection i) G).inv)

theorem map_groupHom (i : S) :
    (baseChange (A.inclusion i)).map K.groupHom = (K.componentIso i).hom ≫ K.toChart i ≫
      (pullbackComparison A.projection (A.inclusion i) (A.chart i).map
        (A.inclusion_projection i) G).inv :=
  DisjointComponents.map_groupHom A.inclusion _ i

/-- The glued cover is reductive. -/
theorem group_isReductive : IsReductive K.group := by
  apply IsReductive.of_pointwise_baseChange
  intro x
  obtain ⟨i, y, hy⟩ := DisjointComponents.component_covers A.inclusion x
  exact ⟨_, A.inclusion i, ⟨y, hy⟩, IsReductive.of_iso (K.componentIso i) (K.isReductive i)⟩

/-- The glued cover has simply connected geometric fibres. -/
theorem group_isFibrewiseSimplyConnected : IsFibrewiseSimplyConnected K.group := by
  apply IsFibrewiseSimplyConnected.of_forall_exists_baseChange
  intro x
  obtain ⟨i, y, hy⟩ := DisjointComponents.component_covers A.inclusion x
  refine ⟨_, A.inclusion i, y, hy, ?_⟩
  intro v
  exact (K.isFibrewiseSimplyConnected i v).of_iso
    ((baseChange (geometricPoint _ v)).mapIso (K.componentIso i))

/-- The glued map is a central isogeny. -/
theorem groupHom_isCentralIsogeny (hG : IsReductive G) : IsCentralIsogeny K.groupHom := by
  apply isCentralIsogeny_of_forall_exists_baseChange K.group_isReductive
    (hG.baseChange A.projection)
  intro x
  obtain ⟨i, y, hy⟩ := DisjointComponents.component_covers A.inclusion x
  refine ⟨_, A.inclusion i, y, hy, ?_⟩
  rw [K.map_groupHom i, isCentralIsogeny_iso_comp_iff]
  exact (K.isCentralIsogeny i).comp_iso (pullbackComparison A.projection (A.inclusion i)
    (A.chart i).map (A.inclusion_projection i) G).symm

private theorem map_groupHom_comp (i : S) (f : T ⟶ (A.chart i).model.base) :
    (baseChange (f ≫ A.inclusion i)).map K.groupHom =
      ((pullbackComparison (A.inclusion i) f (f ≫ A.inclusion i) rfl K.group).inv ≫
        (baseChange f).map (K.componentIso i).hom) ≫
      (baseChange f).map (K.toChart i) ≫
      (baseChange f).map (pullbackComparison A.projection (A.inclusion i) (A.chart i).map
        (A.inclusion_projection i) G).inv ≫
      (pullbackComparison (A.inclusion i) f (f ≫ A.inclusion i) rfl
        ((baseChange A.projection).obj G)).hom := by
  rw [← pullHom_map f (A.inclusion i) (f ≫ A.inclusion i) rfl K.groupHom, K.map_groupHom i]
  simp only [pullHom, Functor.map_comp, Category.assoc]

/-- On a pair of chart coordinates, the canonical identification lifts to the glued cover. -/
theorem liftsIdentification_on_charts (i j : S) (f : T ⟶ (A.chart i).model.base)
    (g : T ⟶ (A.chart j).model.base) (a b : T ⟶ A.space) (k : T ⟶ S)
    (hfa : f ≫ A.inclusion i = a) (hgb : g ≫ A.inclusion j = b)
    (ha : a ≫ A.projection = k) (hb : b ≫ A.projection = k) :
    LiftsIdentification A.projection K.groupHom a b k ha hb := by
  subst hfa hgb
  have hf : f ≫ (A.chart i).map = k := by
    rw [← A.inclusion_projection i, ← Category.assoc, ha]
  have hg : g ≫ (A.chart j).map = k := by
    rw [← A.inclusion_projection j, ← Category.assoc, hb]
  obtain ⟨e, he⟩ := K.exists_lift i j f g k hf hg
  have he' : e.hom ≫ (baseChange g).map (K.toChart j) =
      (baseChange f).map (K.toChart i) ≫
        (pullbackComparison (A.chart i).map f k hf G).hom ≫
        (pullbackComparison (A.chart j).map g k hg G).inv := by
    rw [← cancel_mono (pullbackComparison (A.chart j).map g k hg G).hom]
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using he
  refine ⟨((pullbackComparison (A.inclusion i) f (f ≫ A.inclusion i) rfl K.group).symm ≪≫
      (baseChange f).mapIso (K.componentIso i)) ≪≫ e ≪≫
      ((pullbackComparison (A.inclusion j) g (g ≫ A.inclusion j) rfl K.group).symm ≪≫
      (baseChange g).mapIso (K.componentIso j)).symm, ?_⟩
  rw [map_groupHom_comp, map_groupHom_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_map_assoc]
  congr 2
  rw [reassoc_of% he']
  congr 1
  apply hom_ext_toOriginal A.projection G (g ≫ A.inclusion j)
  simp only [Grp.comp_hom_hom, Over.comp_left, Category.assoc, pullbackComparison_hom_fst,
    pullbackComparison_hom_fst_assoc, pullbackComparison_inv_fst, baseChange_map_fst'_assoc,
    pullbackIdentification_fst]

/-- On every test scheme, the canonical identification lifts to the glued cover. -/
theorem liftsIdentification (a b : T ⟶ A.space) (k : T ⟶ S)
    (ha : a ≫ A.projection = k) (hb : b ≫ A.projection = k) :
    LiftsIdentification A.projection K.groupHom a b k ha hb := by
  apply liftsIdentification_of_components A.projection K.groupHom (toBase a) a b k ha hb
  intro i
  apply liftsIdentification_of_components A.projection K.groupHom
    (toBase (toBase a i ≫ b))
  intro j
  exact K.liftsIdentification_on_charts i j
    (toBase (toBase a i ≫ b) j ≫ toComponent a i) (toComponent (toBase a i ≫ b) j) _ _ _
    (by simp only [Category.assoc, component_condition])
    (by simpa only [Category.assoc] using component_condition (toBase a i ≫ b) j) _ _

/-- The overlap isomorphism of the glued cover lifting the canonical overlap identification. -/
theorem exists_overlapLift :
    ∃ e : OverlapIso A.projection K.group,
      e.hom ≫ (baseChange (snd A.projection)).map K.groupHom =
        (baseChange (fst A.projection)).map K.groupHom ≫
          (canonicalOverlap A.projection G).hom :=
  K.liftsIdentification (fst A.projection) (snd A.projection) (fst A.projection ≫ A.projection)
    rfl pullback.condition.symm

include K in
/-- **Simply connected central covers from chart covers.** If the pullbacks of a reductive
group scheme `G` to the charts of a pinned affine atlas carry compatible simply connected
central covers, then `G` has a simply connected central cover. -/
theorem exists_simplyConnectedCentralCover (hG : IsReductive G) :
    ∃ (C : GroupScheme S) (π : C ⟶ G),
      IsReductive C ∧ IsFibrewiseSimplyConnected C ∧ IsCentralIsogeny π :=
  exists_simplyConnectedCentralCover_of_overlapLift A.projection hG K.group K.group_isReductive
    K.group_isFibrewiseSimplyConnected K.groupHom (K.groupHom_isCentralIsogeny hG)
    K.exists_overlapLift

end CentralCovers

end AffinePinnedAtlas

end Langlands.GroupScheme
