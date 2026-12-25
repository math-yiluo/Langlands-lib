import Langlands.Ngo.Hitchin.GenericDiscComparison
import Langlands.Ngo.Hitchin.CameralDiscriminantSumProof
import Langlands.Ngo.Hitchin.DiscLaurent
import Langlands.GroupScheme.SchematicHomEquality
import Langlands.GroupScheme.Dynamic.Uniqueness
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.Ngo.Local.CameralNormalization.Proof
import Langlands.CommutativeAlgebra.NormalizedCover.Proof

/-! # Detecting the normalized comparison on geometric generic points -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open CommRingCat (ofHom)
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo.Hitchin
open DeltaCodimension
attribute [local instance] finite_weylGroup
open Langlands.GroupScheme.IntegralModel
namespace GenericDisc

/-- Flatness extends equality on the generic fibre, and smoothness allows
us to test it on points over a single algebraically closed field. -/
theorem ext {R L : Type u} [CommRing R] [Field L] [IsAlgClosed L] [Algebra R L]
    (hi : Function.Injective (algebraMap R L))
    {G H : GroupScheme (Spec (.of R))} [Smooth G.X.hom] [IsSeparated H.X.hom]
    {f g : G ⟶ H}
    (he : ∀ x : G.affinePoints (CommAlgCat.of (CommRingCat.of R) L),
      x ≫ f.hom.hom = x ≫ g.hom.hom) : f = g := by
  let b := Spec.algebraMap R L
  have : IsSchemeTheoreticallyDominant b :=
    isSchemeTheoreticallyDominant_specMap (φ := ofHom (algebraMap R L)) hi
  apply SchematicHomEquality.baseChange_hom_ext b
  apply Grp.hom_ext
  have : Smooth ((baseChange b).obj G).X.hom := by
    change Smooth (pullback.snd G.X.hom b)
    infer_instance
  have : IsReduced ((baseChange b).obj G).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field L _
      ((baseChange b).obj G).X.hom
  have : IsSeparated ((baseChange b).obj H).X.hom := by
    change IsSeparated (pullback.snd H.X.hom b)
    infer_instance
  apply hom_ext_rationalPoints
  intro z
  let x : Over.mk b ⟶ G.X := Over.homMk (z.left ≫ pullback.fst G.X.hom b) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (z.left ≫ ((baseChange b).obj G).X.hom) ≫ b = _
    rw [Over.w]
    exact Category.id_comp b)
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (z.left ≫ ((Over.pullback b).map f.hom.hom).left) ≫ pullback.fst H.X.hom b =
      (z.left ≫ ((Over.pullback b).map g.hom.hom).left) ≫ pullback.fst H.X.hom b
    simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst]
    simpa only [Over.comp_left, x, Over.homMk_left, Category.assoc] using
      congrArg Over.Hom.left (he x)
  · exact (Over.w _).trans (Over.w _).symm

/-- A geometric disc meets every nonempty open at its generic point. -/
theorem generic_mem {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω]
    {X : Over (Spec (.of k))} [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    {t : Spec (.of Ω) ⟶ Spec (.of k)} (d : FormalDisc X t)
    (V : (family X (Over.mk t)).left.Opens) (hne : (V : Set (family X (Over.mk t)).left).Nonempty) :
    Set.range ⇑(Spec.algebraMap (PowerSeries Ω) (LaurentSeries Ω) ≫ d.map) ⊆ Set.range ⇑V.ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨w,rfl⟩
  exact d.laurent_mem V hne w

private theorem comp_iff {C : Type*} [Category* C] {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z)
    [IsIso b] : IsIso (a ≫ b) ↔ IsIso a := by
  constructor
  · intro h
    have h' : IsIso ((a ≫ b) ≫ inv b) := inferInstance
    simpa using h'
  · intro h
    infer_instance

theorem isIso_generic {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω]
    {X : Over (Spec (.of k))} [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    {t : Spec (.of Ω) ⟶ Spec (.of k)} (d : FormalDisc X t)
    (V : (family X (Over.mk t)).left.Opens) (hne : (V : Set (family X (Over.mk t)).left).Nonempty)
    {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H)
    (hj : IsIso ((CommGroupScheme.baseChange V.ι).map j)) :
    IsIso ((baseChange (Spec.algebraMap (PowerSeries Ω) (LaurentSeries Ω))).map
      (CommGroupScheme.groupHom ((CommGroupScheme.baseChange d.map).map j))) := by
  let b := Spec.algebraMap (PowerSeries Ω) (LaurentSeries Ω)
  let f := CommGroupScheme.groupHom j
  have nat {S T U : Scheme.{u}} (a : T ⟶ S) (b : U ⟶ T) {G K : GroupScheme S} (l : G ⟶ K) :
      (baseChange (b ≫ a)).map l ≫ (baseChangeCompIso a b K).hom =
        (baseChangeCompIso a b G).hom ≫ (baseChange b).map ((baseChange a).map l) :=
    ((Functor.mapGrpNatIso (Over.pullbackComp b a)) ≪≫ Functor.mapGrpCompIso).hom.naturality l
  have h : IsIso ((baseChange V.ι).map f) := by
    let u := (CommGroupScheme.baseChange V.ι).map j
    change IsIso (CommGroupScheme.groupHom u)
    refine ⟨CommGroupScheme.groupHom (inv u), ?_, ?_⟩
    · exact congrArg CommGroupScheme.groupHom (IsIso.hom_inv_id u)
    · exact congrArg CommGroupScheme.groupHom (IsIso.inv_hom_id u)
  have hh : IsIso ((baseChange (b ≫ d.map)).map f) := by
    rw [← IsOpenImmersion.lift_fac V.ι (b ≫ d.map) (generic_mem d V hne)]
    apply (comp_iff _ (baseChangeCompIso _ _ _).hom).mp
    rw [nat]
    infer_instance
  have eq := nat d.map b f
  have : IsIso ((baseChangeCompIso d.map b J.toGrp).inv ≫
      (baseChange (b ≫ d.map)).map f ≫ (baseChangeCompIso d.map b H.toGrp).hom) := inferInstance
  rw [eq, Iso.inv_hom_id_assoc] at this
  exact this

open AffinePointComparison

/-- The point map on restricted algebras detects the same isomorphism as
the base change of the reconstructed morphism. -/
theorem whisker_iso {R : Type u} [CommRing R] (F : Type u) [Field F] [Algebra R F]
    {G H : GroupScheme (Spec (.of R))} [IsAffine G.X.left] [IsAffine H.X.left]
    (φ : G.affinePointFunctor ⟶ H.affinePointFunctor)
    (h : IsIso ((baseChange (Spec.algebraMap R F)).map (AffinePointComparison.map φ))) :
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars R F) φ) := by
  let f := AffinePointComparison.map φ
  let e := (baseChange (Spec.algebraMap R F)).map f
  have : IsIso e := h
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro A
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hf : Function.Bijective (fun x : affinePoints ((baseChange (Spec.algebraMap R F)).obj G) A =>
      x ≫ e.hom.hom) :=
    ⟨fun _ _ hxy => (cancel_mono e.hom.hom).mp hxy,
      fun y => ⟨y ≫ inv e.hom.hom, by simp⟩⟩
  have hu := ConcreteCategory.bijective_of_isIso ((scalarIso F G).hom.app A)
  have hv := ConcreteCategory.bijective_of_isIso ((scalarIso F H).hom.app A)
  have hc := hv.comp hf
  have he : (fun x : affinePoints ((baseChange (Spec.algebraMap R F)).obj G) A =>
      (scalarIso F H).hom.app A (x ≫ e.hom.hom)) =
      (fun x => φ.app ((AffineWeil.restrictScalars R F).obj A) ((scalarIso F G).hom.app A x)) := by
    funext x
    exact (scalarIso_comp F f A x).trans (map_points φ _ _)
  constructor
  · intro x y hxy
    obtain ⟨a,rfl⟩ := hu.2 x
    obtain ⟨b,rfl⟩ := hu.2 y
    have hab := hc.1 (a₁ := a) (a₂ := b)
      ((congrFun he a).trans (hxy.trans (congrFun he b).symm))
    rw [hab]
  · intro y
    obtain ⟨a,ha⟩ := hc.2 y
    exact ⟨(scalarIso F G).hom.app A a, (congrFun he a).symm.trans ha⟩

theorem map_eq_of_points {Ω : Type u} [Field Ω]
    {G H : GroupScheme (Spec (.of (PowerSeries Ω)))}
    [IsAffine G.X.left] [IsAffine H.X.left] [Smooth G.X.hom] [IsSeparated H.X.hom]
    (f : G ⟶ H) (φ : G.affinePointFunctor ⟶ H.affinePointFunctor)
    (hp : let A := CommAlgCat.of (CommRingCat.of (PowerSeries Ω)) (AlgebraicClosure (LaurentSeries Ω))
          ∀ x : G.affinePoints A, x ≫ f.hom.hom = φ.app A x) :
    f = AffinePointComparison.map φ := by
  have hi : Function.Injective
      (algebraMap (PowerSeries Ω) (AlgebraicClosure (LaurentSeries Ω))) := by
    rw [IsScalarTower.algebraMap_eq (PowerSeries Ω) (LaurentSeries Ω)
      (AlgebraicClosure (LaurentSeries Ω))]
    exact (algebraMap (LaurentSeries Ω) (AlgebraicClosure (LaurentSeries Ω))).injective.comp
      (IsFractionRing.injective _ _)
  apply GenericDisc.ext hi
  intro x
  exact (hp x).trans (map_points φ _ x).symm

open Langlands.CommutativeAlgebra.NormalizedCover

theorem of_generic_points {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {ι : Type v} [Finite ι] {M : Type u} {N : Type z}
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ N] [Module.Finite ℤ N] {P : RootDatum ι M N} [P.IsReduced]
    (β : P.Base) (hΩ : GoodCharacteristic Ω β)
    (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) (ha : α (rootDiscriminant Ω P) ≠ 0)
    {G H : CommGroupScheme (Spec (.of (PowerSeries Ω)))}
    [IsAffineHom G.toGrp.X.hom] [IsAffineHom H.toGrp.X.hom]
    [Smooth G.toGrp.X.hom] [Smooth H.toGrp.X.hom] (f : G ⟶ H)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries Ω) (LaurentSeries Ω))).map
      (CommGroupScheme.groupHom f)))
    (hp : IsCameralDiscMapOnGenericPoints α f) : IsCameralDiscMap α f := by
  obtain ⟨hfin, g, d, hT, hpts⟩ := hp
  have : IsAffine G.toGrp.X.left := isAffine_of_isAffineHom G.toGrp.X.hom
  have : IsAffine H.toGrp.X.left := isAffine_of_isAffineHom H.toGrp.X.hom
  let φ := normalizedComparison (LaurentSeries Ω) (Local.cameralAction α)
    (Local.characterAction P) g d
  have he := map_eq_of_points (CommGroupScheme.groupHom f) φ hpts
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, hfin, g, d, ?_, hT, he⟩
  rw [he] at hf
  have hφ := whisker_iso (LaurentSeries Ω) φ hf
  have hn := Local.CameralNormalization.cameralNormalization Ω ι M N P β hΩ α ha
  have hN := @Langlands.CommutativeAlgebra.NormalizedCover.normalization
    (PowerSeries Ω) (LaurentSeries Ω) (Local.cameralAlgebra α)
    _ _ _ _ _ _ _ _ hfin hn.choose_spec.1 hn.choose_spec.2.2.1
  have hb := hN.2.2.2.1
  unfold φ normalizedComparison at hφ
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp,
    ← FixedWeil.coverIso_hom (Local.cameralAction α) (action (LaurentSeries Ω) (Local.cameralAction α))
      (Local.characterAction P) (Langlands.CommutativeAlgebra.NormalizedCover.pullback
        (PowerSeries Ω) (LaurentSeries Ω) (Local.cameralAlgebra α))
      (action_pullback (LaurentSeries Ω) (Local.cameralAction α)) (LaurentSeries Ω)
      (bijective_lTensor_pullback hb)] at hφ
  exact (comp_iff _ _).mp hφ

end GenericDisc

/-- A direct criterion when the local chart already gives the generic isomorphism. -/
theorem isCameralDiscMap_of_generic {Ω : Type u} [Field Ω]
    {ι : Type v} [Finite ι] {M : Type u} {N : Type z}
    [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}
    (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω)
    [Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α)]
    {G H : CommGroupScheme (Spec (.of (PowerSeries Ω)))}
    [IsAffineHom G.toGrp.X.hom] [IsAffineHom H.toGrp.X.hom]
    [Smooth G.toGrp.X.hom] [Smooth H.toGrp.X.hom]
    (g : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor (Local.cameralAction α)
      (Local.characterAction P))
    (d : affinePointFunctor H.toGrp ≅ FixedWeil.pointFunctor (Local.normalizedAction α)
      (Local.characterAction P))
    (hg : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries Ω) (LaurentSeries Ω)) g))
    (ht : FixedWeil.TangentComparison g) (f : G ⟶ H)
    (hf : let A := CommAlgCat.of (CommRingCat.of (PowerSeries Ω)) (AlgebraicClosure (LaurentSeries Ω))
          ∀ x : affinePoints G.toGrp A, x ≫ (CommGroupScheme.groupHom f).hom.hom =
            (normalizedComparison (LaurentSeries Ω) (Local.cameralAction α)
              (Local.characterAction P) g d).app A x) :
    IsCameralDiscMap α f := by
  have : IsAffine G.toGrp.X.left := isAffine_of_isAffineHom G.toGrp.X.hom
  have : IsAffine H.toGrp.X.left := isAffine_of_isAffineHom H.toGrp.X.hom
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    g, d, hg, ht, GenericDisc.map_eq_of_points (CommGroupScheme.groupHom f) _ hf⟩

theorem cameralPicardDiscsOfGeneric : CameralPicardDiscsOfGenericStatement.{u,v,w,z} := by
  intro k Ω _ _ _ X _ _ t ι _ M N _ _ _ _ _ _ P _ β hk Θ _ ρ act B δ E D a J H j
  let := (Spec.preimage t).hom.toAlgebra
  intro V hne hJ hH hJs hHs hiso tests
  have hΩ : GoodCharacteristic Ω β := by
    unfold GoodCharacteristic at hk ⊢
    rwa [← Algebra.ringChar_eq k Ω]
  refine ⟨hJ,hH,hJs,hHs,hiso,?_⟩
  intro x hx
  obtain ⟨α,d,he,hpts,r,u,hα⟩ := tests x hx
  let f := Spec.map (ofHom (PowerSeries.map (RingHom.id Ω))) ≫ d.toCurve
  let r' := r.restrict (discMap d (RingHom.id Ω))
  let s' := ρ.F.map (discMap d (RingHom.id Ω)).op u
  let q := discPoint d (RingHom.id Ω) spec_id_comp a
  have hreg := d.extend_preimage_ne_bot (RingHom.id Ω) spec_id_comp V hne
  have hn := DiscCover.discriminant_ne_zero E f r' s' q α hα hreg
  refine ⟨α,d,he,?_,r,u,hα⟩
  have : IsAffineHom ((CommGroupScheme.baseChange d.map).obj J).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd J.X.hom d.map))
  have : IsAffineHom ((CommGroupScheme.baseChange d.map).obj H).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd H.X.hom d.map))
  have : Smooth ((CommGroupScheme.baseChange d.map).obj J).X.hom :=
    inferInstanceAs (Smooth (pullback.snd J.X.hom d.map))
  have : Smooth ((CommGroupScheme.baseChange d.map).obj H).X.hom :=
    inferInstanceAs (Smooth (pullback.snd H.X.hom d.map))
  exact GenericDisc.of_generic_points β hΩ α hn _ (GenericDisc.isIso_generic d V hne j hiso) hpts
end Langlands.Ngo.Hitchin
