import Langlands.MathlibBase
import Langlands.AlgebraicGeometry.GeometricFiberFrobeniusContinuousMaps
import Langlands.CategoryTheory.IsoAlgebraFrobeniusSequenceTransfer
import Langlands.Correspondence.Laumon.GeometricFiberFrobeniusTransport
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelEquivalence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.GaloisTraceInfinite.SheafColimit
import WeilConjectures.WeilSheaf.CondensedModelDescent

/-! # The regular-module unit and Frobenius on pro-étale sections -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Sections

open PadicAlgCl

variable {X : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime]

private abbrev coeff := condensedRingObj (Profinite.padicAlgClRingObj ℓ) X

/-- Sections of the condensed coefficient ring on a pro-étale object are locally finite
continuous functions on its underlying scheme. -/
def regularSectionsEquiv (V : X.ProEt) :
    ((coeff (X := X) ℓ).obj.obj (op V)) ≃ locallyFiniteFunctions ℓ V.left :=
  let e := (sheafToPresheaf _ _).mapIso (condensedRingObjIsoForgetAb ℓ X)
  ((CategoryTheory.forget Ab.{u + 1}).mapIso (e.app (op V))).toEquiv.trans Equiv.ulift

/-- The restriction of sections identified with locally finite functions is precomposition
by the underlying scheme morphism. -/
theorem regularSectionsEquiv_map {V W : X.ProEt} (g : V ⟶ W)
    (x : (coeff (X := X) ℓ).obj.obj (op W)) :
    regularSectionsEquiv ℓ V ((coeff (X := X) ℓ).obj.map g.op x) =
      locallyFiniteFunctionsComp ℓ g.left.base.hom (regularSectionsEquiv ℓ W x) := by
  let e := (condensedRingObjIsoForgetAb ℓ X).hom.hom
  have h := ConcreteCategory.congr_hom (e.naturality g.op) x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact congrArg (fun z : ULift.{u + 1} (locallyFiniteFunctions ℓ V.left) ↦ z.down) h

/-- The identification of regular sections preserves subtraction. -/
theorem regularSectionsEquiv_sub (V : X.ProEt) (x y : (coeff (X := X) ℓ).obj.obj (op V)) :
    regularSectionsEquiv ℓ V (x - y) = regularSectionsEquiv ℓ V x - regularSectionsEquiv ℓ V y := by
  let e := (condensedRingObjIsoForgetAb ℓ X).hom.hom.app (op V)
  change (e (x - y)).down = (e x).down - (e y).down
  rw [map_sub]
  rfl

end Sections

section GeometricFiber

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k))
  (V : X.ProEt)

/-- The base change of a pro-étale object along the geometric-fibre projection is the
geometric fibre of its composite structure morphism. -/
def baseChangeGeometricFiberIso :
    (V.hom ≫ t).geometricFiber ≅ ((baseChangeFunctor t.geometricFiberProj).obj V).left :=
  (Scheme.Hom.isPullback_geometricFiberMap V.hom (rfl : V.hom ≫ t = V.hom ≫ t)).flip.isoPullback

/-- The comparison identifies the two projections to the pro-étale object. -/
lemma baseChangeGeometricFiberIso_hom_proj :
    (baseChangeGeometricFiberIso t V).hom ≫ ((baseChangeProj t.geometricFiberProj).app V).left =
      (V.hom ≫ t).geometricFiberProj :=
  (Scheme.Hom.isPullback_geometricFiberMap V.hom (rfl : V.hom ≫ t = V.hom ≫ t)).flip.isoPullback_hom_fst

/-- The comparison carries Frobenius on the geometric fibre to the endomorphism induced by
Frobenius on the base change. -/
lemma baseChangeGeometricFiberIso_hom_frobenius :
    (V.hom ≫ t).geometricGaloisFrobenius.asIso.hom ≫ (baseChangeGeometricFiberIso t V).hom =
      (baseChangeGeometricFiberIso t V).hom ≫
        ((baseChangeHom t.geometricFiberProj t.geometricFiberProj
          t.geometricGaloisFrobenius.asIso.hom t.geometricGaloisFrobenius_hom_comp_geometricFiberProj).app
          V).left := by
  let p := t.geometricFiberProj
  let s := t.geometricGaloisFrobenius.asIso.hom
  let e : (V.hom ≫ t).geometricFiber ≅ pullback V.hom p := baseChangeGeometricFiberIso t V
  let q : pullback V.hom p ⟶ pullback V.hom p :=
    ((baseChangeHom p p s t.geometricGaloisFrobenius_hom_comp_geometricFiberProj).app V).left
  have hf : e.hom ≫ pullback.fst V.hom p = (V.hom ≫ t).geometricFiberProj :=
    baseChangeGeometricFiberIso_hom_proj t V
  have hs : e.hom ≫ pullback.snd V.hom p = Scheme.Hom.geometricFiberMap V.hom
      (rfl : V.hom ≫ t = V.hom ≫ t) :=
    (Scheme.Hom.isPullback_geometricFiberMap V.hom (rfl : V.hom ≫ t = V.hom ≫ t)).flip.isoPullback_hom_snd
  change (V.hom ≫ t).geometricGaloisFrobenius.asIso.hom ≫ e.hom = e.hom ≫ q
  apply pullback.hom_ext
  · have hq : q ≫ pullback.fst V.hom p = pullback.fst V.hom p :=
      baseChangeHom_app_left_fst s t.geometricGaloisFrobenius_hom_comp_geometricFiberProj V
    change ((_ ≫ e.hom) ≫ pullback.fst V.hom p) = (e.hom ≫ q) ≫ pullback.fst V.hom p
    simp only [Category.assoc, hq, hf, Scheme.Hom.geometricGaloisFrobenius_hom_comp_geometricFiberProj]
  · have hq : q ≫ pullback.snd V.hom p = pullback.snd V.hom p ≫ s :=
      baseChangeHom_app_left_snd s t.geometricGaloisFrobenius_hom_comp_geometricFiberProj V
    change ((_ ≫ e.hom) ≫ pullback.snd V.hom p) = (e.hom ≫ q) ≫ pullback.snd V.hom p
    rw [Category.assoc, Category.assoc, hs, hq, ← Category.assoc, hs]
    exact (Scheme.Hom.geometricFiberMap_comp_geometricGaloisFrobenius V.hom
      (rfl : V.hom ≫ t = V.hom ≫ t)).symm

end GeometricFiber

section Invariants

open PadicAlgCl

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k))
  (ℓ : ℕ) [Fact ℓ.Prime] (V : X.ProEt)

private abbrev fiberTest : X.ProEt := (baseChangeFunctor t.geometricFiberProj).obj V

private abbrev fiberProj : fiberTest t V ⟶ V := (baseChangeProj t.geometricFiberProj).app V

private abbrev fiberFrobenius : fiberTest t V ⟶ fiberTest t V :=
  (baseChangeHom t.geometricFiberProj t.geometricFiberProj
    t.geometricGaloisFrobenius.asIso.hom t.geometricGaloisFrobenius_hom_comp_geometricFiberProj).app V

/-- Pulling regular sections to the geometric fibre of a pro-étale object is injective. -/
theorem injective_regularSections_geometricFiberProj :
    Function.Injective ((coeff (X := X) ℓ).obj.map (fiberProj t V).op) := by
  intro x y hxy
  let e := baseChangeGeometricFiberIso t V
  let π := (fiberProj t V).left
  let a := regularSectionsEquiv ℓ V x
  let b := regularSectionsEquiv ℓ V y
  apply (regularSectionsEquiv ℓ V).injective
  have h : locallyFiniteFunctionsComp ℓ π.base.hom a =
      locallyFiniteFunctionsComp ℓ π.base.hom b :=
    (regularSectionsEquiv_map ℓ (fiberProj t V) x).symm.trans
      ((congrArg (regularSectionsEquiv ℓ (fiberTest t V)) hxy).trans
        (regularSectionsEquiv_map ℓ (fiberProj t V) y))
  apply Subtype.ext
  apply ContinuousMap.ext
  intro v
  obtain ⟨w, rfl⟩ := (V.hom ≫ t).geometricFiberProj.surjective v
  have he : π (e.hom w) = (V.hom ≫ t).geometricFiberProj w :=
    congrArg (fun φ : (V.hom ≫ t).geometricFiber ⟶ V.left ↦ φ w)
      (baseChangeGeometricFiberIso_hom_proj t V)
  change a.1 ((V.hom ≫ t).geometricFiberProj w) = b.1 ((V.hom ≫ t).geometricFiberProj w)
  rw [← he]
  exact congrArg (fun s : locallyFiniteFunctions ℓ (fiberTest t V).left ↦ s.1 (e.hom w)) h

/-- Over a quasi-compact and quasi-separated pro-étale test scheme, regular sections
fixed by Frobenius descend along the geometric-fibre projection. -/
theorem exists_regularSections_of_frobenius_fixed
    [CompactSpace V.left] [QuasiSeparatedSpace V.left]
    (y : (coeff (X := X) ℓ).obj.obj (op (fiberTest t V)))
    (hy : (coeff (X := X) ℓ).obj.map (fiberFrobenius t V).op y = y) :
    ∃ x : (coeff (X := X) ℓ).obj.obj (op V), (coeff (X := X) ℓ).obj.map (fiberProj t V).op x = y := by
  let := Fintype.ofFinite k
  let e := baseChangeGeometricFiberIso t V
  let π := (fiberProj t V).left
  let σ := (fiberFrobenius t V).left
  let v : V.left ⟶ Spec (.of k) := V.hom ≫ t
  let b := regularSectionsEquiv ℓ (fiberTest t V) y
  let s := locallyFiniteFunctionsComp ℓ e.hom.base.hom b
  have hb : locallyFiniteFunctionsComp ℓ σ.base.hom b = b :=
    (regularSectionsEquiv_map ℓ (fiberFrobenius t V) y).symm.trans
      (congrArg (regularSectionsEquiv ℓ (fiberTest t V)) hy)
  have hfix : locallyFiniteFunctionsComp ℓ v.geometricGaloisFrobenius.asIso.hom.base.hom s = s := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro w
    have he : e.hom (v.geometricGaloisFrobenius.asIso.hom w) = σ (e.hom w) :=
      congrArg (fun φ : v.geometricFiber ⟶ (fiberTest t V).left ↦ φ w)
        (baseChangeGeometricFiberIso_hom_frobenius t V)
    change b.1 (e.hom (v.geometricGaloisFrobenius.asIso.hom w)) = b.1 (e.hom w)
    rw [he]
    exact congrArg (fun f : locallyFiniteFunctions ℓ (fiberTest t V).left ↦ f.1 (e.hom w)) hb
  obtain ⟨a, ha, -⟩ := Langlands.ProEtale.existsUnique_locallyFiniteFunctions_geometricFiber_of_frobenius
    v ℓ s hfix
  refine ⟨(regularSectionsEquiv ℓ V).symm a,
    (regularSectionsEquiv ℓ (fiberTest t V)).injective ?_⟩
  rw [regularSectionsEquiv_map, Equiv.apply_symm_apply]
  apply Subtype.ext
  apply ContinuousMap.ext
  intro w
  obtain ⟨z, rfl⟩ := e.hom.surjective w
  have he : π (e.hom z) = v.geometricFiberProj z :=
    congrArg (fun φ : v.geometricFiber ⟶ V.left ↦ φ z)
      (baseChangeGeometricFiberIso_hom_proj t V)
  change a.1 (π (e.hom z)) = b.1 (e.hom z)
  rw [he]
  exact congrArg (fun f : locallyFiniteFunctions ℓ v.geometricFiber ↦ f.1 z) ha

end Invariants

section Unit

private theorem isIso_of_fixedSections {X : Scheme.{u}}
    {F G H : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}} (η : F ⟶ G)
    (i : G ⟶ H) [Mono i] (δ : H ⟶ H) (hfix : i ≫ δ = i)
    (hinj : ∀ V : X.ProEt, Function.Injective ((η ≫ i).hom.app (op V)))
    (hsurj : ∀ V : X.ProEt, IsAffine V.left → ∀ y : H.obj.obj (op V),
      δ.hom.app (op V) y = y → ∃ x : F.obj.obj (op V), (η ≫ i).hom.app (op V) x = y) :
    IsIso η := by
  let J := Scheme.ProEt.topology X
  refine (Sheaf.isLocallyBijective_iff_isIso η).1 ⟨?_, ?_⟩
  · refine Presheaf.isLocallyInjective_of_injective J η.hom ?_
    intro V x y h
    apply hinj V.unop
    change i.hom.app V (η.hom.app V x) = i.hom.app V (η.hom.app V y)
    rw [h]
  · refine ⟨?_⟩
    intro V y
    obtain ⟨S, hS, hS'⟩ := exists_mem_topology_isAffine V
    refine J.superset_covering (fun W f hf ↦ ?_) hS
    obtain ⟨Z, a, b, hZ, hab⟩ := hS' f hf
    rw [← hab]
    refine (Presheaf.imageSieve η.hom y).downward_closed (f := b) ?_ a
    let z := G.obj.map b.op y
    have hz : δ.hom.app (op Z) (i.hom.app (op Z) z) = i.hom.app (op Z) z :=
      congrArg (fun j : G ⟶ H ↦ j.hom.app (op Z) z) hfix
    obtain ⟨x, hx⟩ := hsurj Z hZ _ hz
    have : Mono i.hom := (sheafToPresheaf J Ab.{u + 1}).map_mono i
    have hi := (AddCommGrpCat.mono_iff_injective (i.hom.app (op Z))).1 inferInstance
    exact ⟨x, hi hx⟩

private theorem unitIsoLocus_of_fixedSections_comparison {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {L : C ⥤ D} {R : D ⥤ C} {T : D ⥤ D}
    [T.IsEquivalence] (e : L ⋙ T ≅ L) (a : L ⊣ R) (M : C) {X : Scheme.{u}}
    (U : C ⥤ Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [U.PreservesMonomorphisms]
    [U.ReflectsIsomorphisms]
    {H : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}}
    (r : U.obj (R.obj (L.obj M)) ≅ H) (δ : H ⟶ H)
    (hr : U.map (IsoAlgebra.transportAut e a ((IsoAlgebra.ofCompIso e).obj M)) ≫ r.hom =
      r.hom ≫ δ)
    (b : ∀ V : X.ProEt, (U.obj M).obj.obj (op V) ⟶ H.obj.obj (op V))
    (c : ∀ V : X.ProEt, H.obj.obj (op V) ⟶ H.obj.obj (op V))
    (hb : ∀ V, (U.map (a.unit.app M) ≫ r.hom).hom.app (op V) = b V)
    (hc : ∀ V, δ.hom.app (op V) = c V)
    (hI : ∀ V : X.ProEt, Function.Injective (b V))
    (hS : ∀ V : X.ProEt, IsAffine V.left → ∀ y : H.obj.obj (op V),
      c V y = y → ∃ x : (U.obj M).obj.obj (op V), b V x = y) :
    Langlands.Adjunction.unitIsoLocus (IsoAlgebra.ofCompIsoAdjunction e a) M := by
  let η := (IsoAlgebra.ofCompIsoAdjunction e a).unit.app M
  let i := IsoAlgebra.invι e a M
  let ψ := IsoAlgebra.frobAut e a M
  have hη : η ≫ i = a.unit.app M := IsoAlgebra.ofCompIsoAdjunction_unit_app_invι e a M
  have hψ : i ≫ ψ = i := IsoAlgebra.invariantsι_aut _
  have hr' : U.map ψ ≫ r.hom = r.hom ≫ δ := hr
  let j := U.map i ≫ r.hom
  have : Mono i := inferInstanceAs (Mono (IsoAlgebra.invι e a M))
  have : Mono (U.map i) := U.map_mono i
  have : Mono j := by dsimp only [j]; infer_instance
  have hu : U.map η ≫ j = U.map (a.unit.app M) ≫ r.hom := by
    dsimp only [j]
    rw [← Category.assoc, ← U.map_comp, hη]
  have hj : j ≫ δ = j := by
    dsimp only [j]
    rw [Category.assoc, ← hr', ← Category.assoc, ← U.map_comp, hψ]
  have : IsIso (U.map η) := isIso_of_fixedSections _ j δ hj
    (fun V ↦ by rw [hu, hb]; exact hI V) (fun V hV y hy ↦ by
      rw [hu, hb]
      rw [hc] at hy
      exact hS V hV y hy)
  exact (Langlands.Adjunction.unitIsoLocus_iff _ _).2 (isIso_of_reflects_iso η U)

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- A transported action described by unit transport acts by precomposition under
the restriction comparison. -/
theorem action_comp_restriction_of_eq_unitTransport {X Y : Scheme.{u}} (p : Y ⟶ X)
    [WeaklyEtale p] (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))
    (s : Y ⟶ Y) (hs : s ≫ p = p)
    {ψ : ((p)_*⟦Λ⟧.obj ((p)^*⟦Λ⟧.obj M)) ⟶ ((p)_*⟦Λ⟧.obj ((p)^*⟦Λ⟧.obj M))}
    (hψ : ψ = (unitTransport Λ s hs hs).app M) :
    (Mod.forget _).map ψ ≫ (pullPushRestrictionIso Λ p M).hom =
      (pullPushRestrictionIso Λ p M).hom ≫ (restrictionHom p p s hs).app M.X := by
  subst ψ
  exact unitTransport_comp_pullPushRestrictionIso Λ p M s hs

private theorem unit_comp_restriction_app {X Y : Scheme.{u}} (p : Y ⟶ X) [WeaklyEtale p]
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))
    (V : X.ProEt) :
    ((Mod.forget _).map ((upperStarLowerStarAdjunction Λ p).unit.app M) ≫
      (pullPushRestrictionIso Λ p M).hom).hom.app (op V) =
      M.X.obj.map ((baseChangeProj p).app V).op :=
  (congrArg (fun f ↦ f.hom.app (op V)) (unit_comp_pullPushRestrictionIso Λ p M)).trans
    (congr_app (localizationRestrictionLowerStarAdjunction_unit_app_hom p M.X) (op V))

private abbrev Modules (X : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)

private theorem unitIsoLocus_of_restrictionSections {X Y : Scheme.{u}} (p : Y ⟶ X) [WeaklyEtale p]
    (s : Y ⟶ Y) (hs : s ≫ p = p)
    {T : Modules Λ Y ⥤ Modules Λ Y} [T.IsEquivalence] (e : (p)^*⟦Λ⟧ ⋙ T ≅ (p)^*⟦Λ⟧)
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))
    (hψ : IsoAlgebra.transportAut e (upperStarLowerStarAdjunction Λ p)
      ((IsoAlgebra.ofCompIso e).obj M) = (unitTransport Λ s hs hs).app M)
    (hinj : ∀ V : X.ProEt, Function.Injective (M.X.obj.map ((baseChangeProj p).app V).op))
    (hsurj : ∀ V : X.ProEt, IsAffine V.left → ∀ y : M.X.obj.obj (op ((baseChangeFunctor p).obj V)),
      M.X.obj.map ((baseChangeHom p p s hs).app V).op y = y →
        ∃ x : M.X.obj.obj (op V), M.X.obj.map ((baseChangeProj p).app V).op x = y) :
    Langlands.Adjunction.unitIsoLocus
      (IsoAlgebra.ofCompIsoAdjunction e (upperStarLowerStarAdjunction Λ p)) M := by
  let a := upperStarLowerStarAdjunction Λ p
  let U : Modules Λ X ⥤
      Sheaf (Scheme.ProEt.topology X) Ab.{u + 1} := Mod.forget (condensedRingObj Λ X)
  let N := (p)_*⟦Λ⟧.obj ((p)^*⟦Λ⟧.obj M)
  let H := (p)_*[Ab.{u + 1}].obj ((localizationRestriction Ab.{u + 1} p inferInstance).obj M.X)
  let r : U.obj N ≅ H := pullPushRestrictionIso Λ p M
  let δ : H ⟶ H := (restrictionHom p p s hs).app M.X
  have hu (V : X.ProEt) : (U.map (a.unit.app M) ≫ r.hom).hom.app (op V) =
      M.X.obj.map ((baseChangeProj p).app V).op :=
    unit_comp_restriction_app Λ p M V
  have hr (V : X.ProEt) : δ.hom.app (op V) = M.X.obj.map ((baseChangeHom p p s hs).app V).op :=
    restrictionHom_app_hom_app s hs M.X (op V)
  exact unitIsoLocus_of_fixedSections_comparison e a M U r δ
    (action_comp_restriction_of_eq_unitTransport Λ p M s hs hψ)
    (fun V ↦ M.X.obj.map ((baseChangeProj p).app V).op)
    (fun V ↦ M.X.obj.map ((baseChangeHom p p s hs).app V).op) hu hr hinj hsurj

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k))

private theorem unitIsoLocus_of_fixedSections
    (M : Modules Λ X)
    (hinj : ∀ V : X.ProEt, Function.Injective (M.X.obj.map (fiberProj t V).op))
    (hsurj : ∀ V : X.ProEt, IsAffine V.left → ∀ y : M.X.obj.obj (op (fiberTest t V)),
      M.X.obj.map (fiberFrobenius t V).op y = y →
        ∃ x : M.X.obj.obj (op V), M.X.obj.map (fiberProj t V).op x = y) :
    Langlands.Adjunction.unitIsoLocus (geometricFiberWeilLowerStarAdjunction Λ t) M :=
  unitIsoLocus_of_restrictionSections Λ t.geometricFiberProj t.geometricGaloisFrobenius.asIso.hom
    t.geometricGaloisFrobenius_hom_comp_geometricFiberProj (geometricFiberProjLowerStarFrobeniusIso Λ t)
    M (transportAut_geometricFiberWeilLowerStar_eq_unitTransport Λ t M) hinj hsurj

/-- The unit of the geometric-fibre invariants adjunction is an isomorphism on the
regular condensed `ℚ̄_ℓ`-module. -/
theorem unitIsoLocus_geometricFiber_regular (ℓ : ℕ) [Fact ℓ.Prime] :
    Langlands.Adjunction.unitIsoLocus (geometricFiberWeilLowerStarAdjunction
      (Profinite.padicAlgClRingObj ℓ) t) (Mod.regular (coeff (X := X) ℓ)) := by
  refine unitIsoLocus_of_fixedSections (Profinite.padicAlgClRingObj ℓ) t _ ?_ ?_
  · exact injective_regularSections_geometricFiberProj t ℓ
  · intro V hV y hy
    let : IsAffine V.left := hV
    exact exists_regularSections_of_frobenius_fixed t ℓ V y hy

end Unit

end Langlands.Henniart.Laumon
