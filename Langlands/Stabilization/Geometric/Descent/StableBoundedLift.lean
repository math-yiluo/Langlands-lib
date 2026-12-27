import Langlands.Stabilization.Geometric.Descent.DescendantCentralQuotient
import Langlands.Stabilization.Geometric.Descent.CentralSemisimple
import Langlands.Stabilization.Geometric.Descent.ConnectedCentralizer
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof
import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizerProof
import Langlands.Stabilization.Geometric.Descent.GlobalBoundedLift
import Langlands.Stabilization.Geometric.Descent.InducedClassNumberProof
import Langlands.Stabilization.Geometric.Descent.MapUnipotentOrbit
import Langlands.GroupScheme.AffinePointClosedImmersion

/-! # Bounded lifts from levels on the descendant -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry Filter Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Classical NumberField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.IdentityComponent Global Global.AdelicGroupPoints

section Neutral

variable {F : Type u} [Field F] [CharZero F] {G Q : GroupScheme (Spec (CommRingCat.of F))}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}

/-- A section of the neutral centralizer lying over the defining point is central there. -/
theorem central_of_neutral_section (hQ : IsConnectedReductive Q) (x : rationalPoints Q)
    (d : rationalPoints (identityComponent (fullCentralizer hQ x).group))
    (hd : rationalPoints.map (neutralι hQ x) d = x) : CentralSection d := by
  let := (neutralι_closed hQ x).mono_overHom
  intro T a t
  have ht : t ≫ (neutralι hQ x).hom.hom ∈ (Q.pointCentralizer x).carrier T := by
    apply (fullCentralizer hQ x).represents.2.le T
    exact SubgroupFunctor.mem_range.mpr
      ⟨t ≫ (identityComponentι (fullCentralizer hQ x).group).hom.hom,
        by rw [Category.assoc, neutralι, Grp.comp_hom_hom]⟩
  rw [mem_pointCentralizer] at ht
  rw [rationalPoints.map_apply] at hd
  apply (cancel_mono (neutralι hQ x).hom.hom).mp
  rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, hd, toUnit_unique a (toUnit T)]
  exact ht.symm

/-- Connectedness upstairs places the image in the neutral centralizer downstairs. -/
theorem CentralQuotient.exists_neutral_section (h : CentralQuotient i q) (s : rationalPoints G)
    (hc : IsConnectedReductive (fullCentralizer h.source s).group) :
    ∃ d, rationalPoints.map (neutralι h.target (rationalPoints.map q s)) d = rationalPoints.map q s := by
  have hs : s ∈ (SubgroupFunctor.range (neutralι h.source s)).carrier (Over.mk (𝟙 _)) := by
    rw [(ConnectedCentralizer.neutral_represents h.source s hc).2, mem_pointCentralizer,
      toUnit_unique (toUnit (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
        (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of F))))), Category.id_comp]
  rw [(rationalComponentRatio F Z G Q i q h s).1, range_descendantι, SubgroupFunctor.mem_comap] at hs
  exact SubgroupFunctor.mem_range.mp hs

end Neutral

section Places

variable {F : Type u} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GroupScheme (Spec (CommRingCat.of F))}

theorem stableIndicator_ne_zero_iff (hQ : IsConnectedReductive Q) (S : Finset (Place F))
    (x : rationalPoints Q) :
    stableIndicator hQ S x ≠ 0 ↔ IsElliptic hQ x ∧ BoundedOutside S x := by
  simp [stableIndicator]

theorem BoundedOutside.of_closed_map [IsAffine G.X.left] [IsAffine Q.X.left]
    (f : G ⟶ Q) (hf : IsClosedSubgroup f) {x : rationalPoints G}
    (hb : BoundedOutside S (rationalPoints.map f x)) : BoundedOutside S x := by
  let : IsClosedImmersion f.hom.hom.left := hf
  intro v hv
  obtain ⟨U, hu, hx⟩ := hb v hv
  rw [localSection_map] at hx
  exact ⟨U.comap (G.affinePointsTarget f (placeCompletion F v)),
    (G.isClosedEmbedding_affinePointsTarget Q (placeCompletion F v) f).isCompact_preimage hu, hx⟩

theorem CentralSection.local_central {x : rationalPoints G} (hc : CentralSection x) (v : Place F) :
    localSection x v ∈ Subgroup.center (PlaceGroupPoints F G v) := by
  apply Subgroup.mem_center_iff.mpr
  intro t
  have he : localSection x v = toUnit _ ≫ x := by
    let f := CommAlgCat.ofHom (Algebra.ofId F (NumberField.AdeleRing (𝓞 F) F))
    let g := CommAlgCat.ofHom (adeleProjection F v)
    change (algSpec _).map g.op ≫ (algSpec _).map f.op ≫ (ringTestSelfIso F).hom ≫ x = _
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (fun z => z ≫ x) (toUnit_unique _ _)
  rw [he]
  exact (hc _ (toUnit _) t).eq.symm

theorem CentralSection.mem_levels [IsAffine G.X.left] {x : rationalPoints G}
    (hc : CentralSection x) (hb : BoundedOutside S x)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    {K : Levels G} (hK : HyperspecialOutside S K) : ∀ v ∉ S, localSection x v ∈ K v := by
  intro v hv
  obtain ⟨U, hu, hx⟩ := hb v hv
  cases v with
  | inl w => exact (hv (hS w)).elim
  | inr v =>
    obtain ⟨hk, hm⟩ := (hK v hv).maximalCompact
    exact mem_maximalCompact_of_central (hc.local_central (.inr v)) hu hx hk hm

end Places

variable {F : Type u} [Field F] [NumberField F] {S : Finset (Place F)}
    {G H Q : GlobalKGroup F} {q : GlobalCentralExtension G Q} {i : G.Index} {l : H.Index}
    {s : (G.component i).points}

/-- Compatible outside levels on the descendant and its quotient by the original torus. -/
structure GlobalDescendant.LevelPair (E : GlobalDescendant q s H l) (S : Finset (Place F)) where
  level : Levels (H.component l).G
  cover : HyperspecialOutside S level
  image : HyperspecialOutside S (quotientLevels E.projection level)
  integral : ∀ᶠ v in cofinite, H.integralLevels l v ≤ level v

namespace GlobalDescendant

local notation "hQ" => (Component.reductive (Q.component (q.index i)))
local notation "x₀" => (rationalPoints.map (q.map i) s)

/-- Use the trivial adelic conjugator on the neutral centralizer. -/
theorem boundedLift (E : GlobalDescendant q s H l) (K : E.LevelPair S)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hcl : TrivialOutsideClasses (E.center.embed l) S K.level)
    (hc : IsConnectedReductive (fullCentralizer (G.component i).reductive s).group)
    (hb : BoundedOutside S x₀) : ∃ y, q.BoundedLift S i x₀ y := by
  let := (hQ).isAffineHom
  let := (H.component l).reductive.isAffineHom
  let := E.centralQuotient.target.isAffineHom
  let := isAffine_of_isAffineHom (Q.component (q.index i)).G.X.hom
  let := isAffine_of_isAffineHom (H.component l).G.X.hom
  let := isAffine_of_isAffineHom (identityComponent (fullCentralizer hQ x₀).group).X.hom
  obtain ⟨d, hd⟩ := (q.toCentralExtension.componentQuotient i).exists_neutral_section s hc
  have hbd : BoundedOutside S d := BoundedOutside.of_closed_map (neutralι hQ x₀)
    (neutralι_closed hQ x₀) (by rw [hd]; exact hb)
  have hmem := (central_of_neutral_section hQ x₀ d hd).mem_levels hbd hS K.image
  obtain ⟨a, ha⟩ := E.centralQuotient.surjective d
  have hg : 1 ∈ CentralQuotient.levelLifts E.projection S K.level
      (rationalPoints.map E.projection a) := by
    refine ⟨Eventually.of_forall fun v => map_one _, fun v hv => ?_⟩
    rw [ha, map_one, map_one, one_mul, inv_one, mul_one]
    exact hmem v hv
  have hint : ∀ᶠ v in cofinite, localSection a v ∈ K.level v := by
    filter_upwards [K.integral, H.localSection_mem_integralLevels l a] with v hv hy
    exact hv hy
  obtain ⟨t, ht, hbt⟩ := E.centralQuotient.exists_boundedLift hS K.cover hcl hint hg
  refine ⟨rationalPoints.map E.inclusion t, ?_,
    GlobalKGroup.BoundedOutside.map E.inclusion ((H.boundedOutside_iff l).mpr hbt)⟩
  rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    ← E.projection_comp, Grp.comp_hom_hom, ← Category.assoc]
  exact (congrArg (rationalPoints.map (neutralι hQ x₀)) (ht.trans ha)).trans hd

end GlobalDescendant

/-- A common threshold depending only on the induced central kernel, before
choosing a semisimple section or its descendant. -/
theorem eventually_stableBoundedLift (q : GlobalCentralExtension G Q) :
    ∀ᶠ S : Finset (Place F) in atTop, (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) →
      ∀ (i : G.Index), HasSimplyConnectedDerivedGroup (G.component i).G →
      ∀ (s : (G.component i).points), (G.component i).Semisimple s →
      ∀ (H : GlobalKGroup F) (l : H.Index) (E : GlobalDescendant q s H l), E.LevelPair S →
        let x := rationalPoints.map (q.map i) s
        stableIndicator (Q.component (q.index i)).reductive S x ≠ 0 →
        ∃ y, q.BoundedLift S i x y := by
  filter_upwards [eventually_trivialOutsideClasses inducedClassNumber q.globalKernel.induced] with S h
  intro hS i hsc s hs H l E K x hx
  let := (H.component l).reductive.isAffineHom
  let := isAffine_of_isAffineHom (H.component l).G.X.hom
  refine E.boundedLift K hS (h hS _ _ (E.center.central l) K.level K.cover)
    ((semisimpleCentralizer F _ (G.component i).reductive s
      (((G.component i).semisimple_iff s).mp hs)).2 hsc) ?_
  exact ((stableIndicator_ne_zero_iff _ _ _).mp hx).2

end Langlands.Stabilization.Geometric.Descent
