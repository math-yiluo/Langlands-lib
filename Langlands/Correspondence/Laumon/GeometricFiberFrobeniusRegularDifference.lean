import Langlands.MathlibBase
import Langlands.AlgebraicGeometry.GeometricFiberFrobeniusAdicPrimitive
import Langlands.Correspondence.Laumon.GeometricFiberFrobeniusRegularSections
import Mathlib.CategoryTheory.Sites.EpiMono

/-! # The Frobenius difference is epic for the regular module -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite PadicAlgCl
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

private theorem epi_of_surjective_on_affine_lifts {X Y : Scheme.{u}} (p : Y ⟶ X)
    [WeaklyEtale p] [Surjective p] [QuasiCompact p]
    {F G : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}} (d : F ⟶ G)
    (h : ∀ (V : X.ProEt) (q : V.left ⟶ Y), q ≫ p = V.hom → IsAffine V.left →
      Function.Surjective (d.hom.app (op V))) : Epi d := by
  apply (Sheaf.isLocallySurjective_iff_epi' Ab.{u + 1} d).mp
  refine ⟨?_⟩
  intro V y
  let J := Scheme.ProEt.topology X
  let Z := (baseChangeFunctor p).obj V
  let c : Z ⟶ V := (baseChangeProj p).app V
  let R := Presheaf.imageSieve d.hom y
  have hc : R.pullback c ∈ J Z := by
    obtain ⟨S, hS, hS'⟩ := exists_mem_topology_isAffine Z
    refine J.superset_covering (fun W f hf ↦ ?_) hS
    obtain ⟨U, a, b, hA, hab⟩ := hS' f hf
    have hb : (R.pullback c) b := by
      let q := b.left ≫ pullback.snd V.hom p
      have hq : q ≫ p = U.hom := by
        change (b.left ≫ pullback.snd V.hom p) ≫ p = U.hom
        erw [Category.assoc, ← pullback.condition, ← Category.assoc]
        let bc : U ⟶ V := b ≫ c
        exact MorphismProperty.Over.w bc
      exact h U q hq hA _
    rw [← hab]
    exact (R.pullback c).downward_closed hb a
  refine J.transitive (generate_singleton_baseChangeProj_mem p V) R (fun W f hf ↦ ?_)
  obtain ⟨U, a, b, hb, hab⟩ := hf
  cases hb
  rw [← hab, Sieve.pullback_comp]
  exact J.pullback_stable a hc

private theorem transportAutSubIdEpi_of_epi_conjugate {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {L : C ⥤ D} {R : D ⥤ C} {T : D ⥤ D}
    [T.IsEquivalence] [T.Additive] [R.Additive] (e : L ⋙ T ≅ L) (a : L ⊣ R) (M : C)
    {S : Type*} [Category* S] [Preadditive S] (U : C ⥤ S) [U.Additive] [U.Faithful]
    {H : S} (r : U.obj (R.obj (L.obj M)) ≅ H) (δ : H ⟶ H) (hδ : Epi (δ - 𝟙 H))
    (hr : U.map (IsoAlgebra.transportAut e a ((IsoAlgebra.ofCompIso e).obj M)) ≫ r.hom = r.hom ≫ δ) :
    IsoAlgebra.TransportAutSubIdEpi e a ((IsoAlgebra.ofCompIso e).obj M) := by
  let ψ : R.obj (L.obj M) ⟶ R.obj (L.obj M) :=
    IsoAlgebra.transportAut e a ((IsoAlgebra.ofCompIso e).obj M)
  have hr' : U.map ψ ≫ r.hom = r.hom ≫ δ := hr
  have he : U.map (ψ - 𝟙 _) ≫ r.hom = r.hom ≫ (δ - 𝟙 _) := by
    rw [U.map_sub, U.map_id, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, hr']
  have hcomp : Epi (U.map (ψ - 𝟙 _) ≫ r.hom) := by
    rw [he]
    infer_instance
  have hU : Epi (U.map (ψ - 𝟙 _)) := (epi_comp_iff_of_isIso _ r.hom).mp hcomp
  exact U.epi_of_epi_map hU

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

private abbrev Modules (X : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)

private theorem transportAutSubIdEpi_of_restrictionSections {X Y : Scheme.{u}} (p : Y ⟶ X)
    [WeaklyEtale p] [Surjective p] [QuasiCompact p]
    (s : Y ⟶ Y) (hs : s ≫ p = p)
    {T : Modules Λ Y ⥤ Modules Λ Y} [T.IsEquivalence] [T.Additive] (e : (p)^*⟦Λ⟧ ⋙ T ≅ (p)^*⟦Λ⟧)
    (M : Modules Λ X)
    (hψ : IsoAlgebra.transportAut e (upperStarLowerStarAdjunction Λ p)
      ((IsoAlgebra.ofCompIso e).obj M) = (unitTransport Λ s hs hs).app M)
    (hlift : ∀ (V : X.ProEt) (q : V.left ⟶ Y), q ≫ p = V.hom → IsAffine V.left →
      ∀ y : M.X.obj.obj (op ((baseChangeFunctor p).obj V)),
        ∃ x : M.X.obj.obj (op ((baseChangeFunctor p).obj V)),
          M.X.obj.map ((baseChangeHom p p s hs).app V).op x - x = y) :
    IsoAlgebra.TransportAutSubIdEpi e (upperStarLowerStarAdjunction Λ p) ((IsoAlgebra.ofCompIso e).obj M) := by
  let a := upperStarLowerStarAdjunction Λ p
  let U : Modules Λ X ⥤ Sheaf (Scheme.ProEt.topology X) Ab.{u + 1} := Mod.forget (condensedRingObj Λ X)
  let N := (p)_*⟦Λ⟧.obj ((p)^*⟦Λ⟧.obj M)
  let H := (p)_*[Ab.{u + 1}].obj ((localizationRestriction Ab.{u + 1} p inferInstance).obj M.X)
  let r : U.obj N ≅ H := pullPushRestrictionIso Λ p M
  let δ : H ⟶ H := (restrictionHom p p s hs).app M.X
  have hδ : Epi (δ - 𝟙 H) := by
    refine epi_of_surjective_on_affine_lifts p _ (fun V q hq hV y ↦ ?_)
    have he : δ.hom.app (op V) = M.X.obj.map ((baseChangeHom p p s hs).app V).op :=
      restrictionHom_app_hom_app s hs M.X (op V)
    have he' : (δ - 𝟙 H).hom.app (op V) =
        M.X.obj.map ((baseChangeHom p p s hs).app V).op - 𝟙 (M.X.obj.obj (op ((baseChangeFunctor p).obj V))) :=
      congrArg (· - 𝟙 (H.obj.obj (op V))) he
    obtain ⟨x, hx⟩ := hlift V q hq hV y
    refine ⟨x, ?_⟩
    erw [he']
    exact hx
  exact transportAutSubIdEpi_of_epi_conjugate e a M U r δ hδ
    (action_comp_restriction_of_eq_unitTransport Λ p M s hs hψ)

section GeometricFiber

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k))

private abbrev testFiber (V : X.ProEt) := (baseChangeFunctor t.geometricFiberProj).obj V

private abbrev testFrobenius (V : X.ProEt) : testFiber t V ⟶ testFiber t V :=
  (baseChangeHom t.geometricFiberProj t.geometricFiberProj t.geometricGaloisFrobenius.asIso.hom
    t.geometricGaloisFrobenius_hom_comp_geometricFiberProj).app V

private theorem transportAutSubIdEpi_geometricFiber_of_restrictionSections
    (M : Modules Λ X)
    (hlift : ∀ (V : X.ProEt) (q : V.left ⟶ t.geometricFiber),
      q ≫ t.geometricFiberProj = V.hom → IsAffine V.left →
      ∀ y : M.X.obj.obj (op (testFiber t V)), ∃ x : M.X.obj.obj (op (testFiber t V)),
        M.X.obj.map (testFrobenius t V).op x - x = y) :
    IsoAlgebra.TransportAutSubIdEpi (geometricFiberProjLowerStarFrobeniusIso Λ t)
      (upperStarLowerStarAdjunction Λ t.geometricFiberProj) ((geometricFiberWeilLowerStar Λ t).obj M) :=
  transportAutSubIdEpi_of_restrictionSections Λ t.geometricFiberProj
    t.geometricGaloisFrobenius.asIso.hom t.geometricGaloisFrobenius_hom_comp_geometricFiberProj
    (geometricFiberProjLowerStarFrobeniusIso Λ t) M
    (transportAut_geometricFiberWeilLowerStar_eq_unitTransport Λ t M) hlift

variable (ℓ : ℕ) [Fact ℓ.Prime]

private abbrev coeff := condensedRingObj (Profinite.padicAlgClRingObj ℓ) X

private theorem regularSections_surjective_frobeniusSubId (V : X.ProEt)
    (q : V.left ⟶ t.geometricFiber) (hq : q ≫ t.geometricFiberProj = V.hom)
    (hV : IsAffine V.left)
    (y : (coeff (X := X) ℓ).obj.obj (op (testFiber t V))) :
    ∃ x : (coeff (X := X) ℓ).obj.obj (op (testFiber t V)),
      (coeff (X := X) ℓ).obj.map (testFrobenius t V).op x - x = y := by
  let := Fintype.ofFinite k
  have : IsAffine V.left := hV
  have : CompactSpace V.left := inferInstance
  have : QuasiSeparatedSpace V.left := inferInstance
  let v : V.left ⟶ Spec (.of k) := V.hom ≫ t
  let r := q ≫ t.geometricFiberToAlgebraicClosure
  have hr : r ≫ (Scheme.specAlgebraicClosure k).hom = v := by
    dsimp only [r, v]
    erw [Category.assoc, ← t.isPullback_geometricFiber.w, ← Category.assoc, hq]
  let s : V.left ⟶ v.geometricFiber := pullback.lift (𝟙 _) r ((Category.id_comp v).trans hr.symm)
  have hs : s ≫ v.geometricFiberProj = 𝟙 V.left := pullback.lift_fst _ _ _
  let e := baseChangeGeometricFiberIso t V
  let W := testFiber t V
  let F := testFrobenius t V
  let a := locallyFiniteFunctionsComp ℓ e.hom.base.hom (regularSectionsEquiv ℓ W y)
  obtain ⟨b, -, hb⟩ := Langlands.ProEtale.exists_locallyFiniteFunctions_primitive_geometricFiber v s hs ℓ a
  let x := locallyFiniteFunctionsComp ℓ e.inv.base.hom b
  refine ⟨(regularSectionsEquiv ℓ W).symm x, ?_⟩
  apply (regularSectionsEquiv ℓ W).injective
  rw [regularSectionsEquiv_sub, regularSectionsEquiv_map, Equiv.apply_symm_apply]
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  let w := e.inv z
  have hz : e.hom w = z := congrArg (fun m ↦ m z) e.inv_hom_id
  have hFr : F.left (e.hom w) = e.hom (v.geometricGaloisFrobenius.asIso.hom w) :=
    (congrArg (fun m ↦ m w) (baseChangeGeometricFiberIso_hom_frobenius t V)).symm
  have hFw : e.inv (F.left z) = v.geometricGaloisFrobenius.asIso.hom w := by
    rw [← hz, hFr]
    exact congrArg (fun m ↦ m (v.geometricGaloisFrobenius.asIso.hom w)) e.hom_inv_id
  change b.1 (e.inv (F.left z)) - b.1 w = (regularSectionsEquiv ℓ W y).1 z
  rw [hFw]
  have h := hb w
  change b.1 (v.geometricGaloisFrobenius.asIso.hom w) - b.1 w =
    (regularSectionsEquiv ℓ W y).1 (e.hom w) at h
  rwa [hz] at h

/-- Frobenius minus the identity is epic on the pull-push of the regular condensed module. -/
theorem transportAutSubIdEpi_geometricFiber_regular :
    IsoAlgebra.TransportAutSubIdEpi
      (geometricFiberProjLowerStarFrobeniusIso (Profinite.padicAlgClRingObj ℓ) t)
      (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) t.geometricFiberProj)
      ((geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) t).obj
        (Mod.regular (coeff (X := X) ℓ))) :=
  transportAutSubIdEpi_geometricFiber_of_restrictionSections
    (Profinite.padicAlgClRingObj ℓ) t (Mod.regular (coeff (X := X) ℓ))
    (regularSections_surjective_frobeniusSubId t ℓ)

end GeometricFiber

end Langlands.Henniart.Laumon
