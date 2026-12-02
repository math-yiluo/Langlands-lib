import Langlands.AlgebraicGeometry.EtaleCohomologyFiniteCoproduct
import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityStrictSections
import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport
import Langlands.AlgebraicGeometry.FiniteDirectImageSections
import Langlands.AlgebraicGeometry.FiniteStrictHenselization

/-! # Étale local acyclicity under finite direct image -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

open Etale Scheme

private noncomputable def mapPullbacks {X Y S T : Scheme.{u}} (p : X ⟶ Y)
    {a : X ⟶ S} {b : Y ⟶ S} (h : a = p ≫ b) (t : T ⟶ S) : pullback a t ⟶ pullback b t :=
  (IsPullback.of_hasPullback b t).lift (pullback.fst a t ≫ p) (pullback.snd a t) (by
    rw [Category.assoc, ← h, pullback.condition])

private theorem isPullback_mapPullbacks {X Y S T : Scheme.{u}} (p : X ⟶ Y)
    {a : X ⟶ S} {b : Y ⟶ S} (h : a = p ≫ b) (t : T ⟶ S) :
    IsPullback (mapPullbacks p h t) (pullback.fst a t) (pullback.fst b t) p := by
  subst a
  exact ((IsPullback.of_hasPullback (p ≫ b) t).of_bot' (IsPullback.of_hasPullback b t)).flip

private theorem isIso_globalSectionsUpperStarMap_of_iso {X Y : Scheme.{u}} (r : Y ⟶ X)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (e : F ≅ G)
    (h : IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1} r F)) :
    IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1} r G) := by
  let A := AddCommGrpCat.{u + 1}
  have he := globalSectionsUpperStarMap_naturality r e.hom
  have hcomp : IsIso ((Sheaf.Γ X.smallEtaleTopology A).map e.hom ≫
      globalSectionsUpperStarMap A r G) := he.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left ((Sheaf.Γ X.smallEtaleTopology A).map e.hom) _

/-- Relative local acyclicity at all geometric lifts along a finite map implies relative
local acyclicity of its direct image at the original point. -/
theorem locallyAcyclicFiniteDirectImage : LocallyAcyclicFiniteDirectImageStatement.{u} := by
  intro Z X S π hπ f Ω hΩ hΩ' x H h
  classical
  let A := AddCommGrpCat.{u + 1}
  let a := strictHenselizationStructuralMap x
  let b := strictHenselizationMapOfCompEq f (x := x) (y := x ≫ f) rfl
  let P := strictHenselizationPullback π x
  let p : P ⟶ Z := pullback.fst π a
  let q : P ⟶ strictHenselizationScheme x := pullback.snd π a
  let F := (upperStar A p).obj H
  have := isIso_baseChangeMap_of_isFinite A (IsPullback.of_hasPullback π a)
  let e : (upperStar A a).obj ((lowerStar A π).obj H) ≅ (lowerStar A q).obj F :=
    asIso ((baseChangeMap A (IsPullback.of_hasPullback π a).toCommSq).app H)
  apply (isLocallyAcyclicAtRelative_iff_strictLocalSections f rfl b rfl ((lowerStar A π).obj H)).2
  intro K _ _ t
  let r := pullback.fst b t
  let Q := pullback (q ≫ b) t
  let c : Q ⟶ P := pullback.fst (q ≫ b) t
  let k : Q ⟶ pullback b t := mapPullbacks q rfl t
  have sq : IsPullback c k q r := (isPullback_mapPullbacks q rfl t).flip

  let I := StrictHenselizationClosedFiber π x
  let z (i : I) := strictHenselizationClosedFiberPoint π x i
  have hz (i : I) : z i ≫ π = x := strictHenselizationClosedFiberPoint_comp π x i
  let ι (i : I) := strictHenselizationClosedFiberInclusion π x i
  let m (i : I) := strictHenselizationMapOfCompEq π (hz i)
  have hm (i : I) : m i ≫ b = ι i ≫ (q ≫ b) :=
    (strictHenselizationToFinitePullback_snd_assoc π x (hz i) b).symm
  let V (i : I) := pullback (m i ≫ b) t
  let c' (i : I) : V i ⟶ strictHenselizationScheme (z i) := pullback.fst (m i ≫ b) t
  let j (i : I) : V i ⟶ Q := mapPullbacks (ι i) (hm i) t
  have sj (i : I) : IsPullback (j i) (c' i) c (ι i) := isPullback_mapPullbacks (ι i) (hm i) t
  obtain ⟨hP⟩ := strictHenselizationClosedFiber_cofan π x
  obtain ⟨hQ⟩ := strictHenselizationClosedFiber_cofan_of_isPullback π x c j c' sj

  have component (i : I) :
      let G := (upperStar A (ι i)).obj F
      IsIso (globalSectionsUpperStarMap A (c' i) G) ∧
        ∀ n : ℕ, 0 < n → IsZero ((cohomology A (V i) (n : ℤ)).obj
          ((DerivedCategory.singleFunctor _ 0).obj ((upperStar A (c' i)).obj G))) := by
    have himage : z i ≫ (π ≫ f) = x ≫ f :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (hz i))
    have hb : m i ≫ b = strictHenselizationMapOfCompEq (π ≫ f) himage :=
      strictHenselizationMapOfCompEq_comp π f (hz i) rfl himage
    have hlocal := (isLocallyAcyclicAtRelative_iff_strictLocalSections (π ≫ f)
      himage (m i ≫ b) hb H).1 (h (z i) (hz i)) K t
    let eᵢ : (upperStar A (strictHenselizationStructuralMap (z i))).obj H ≅
        (upperStar A (ι i)).obj F :=
      (upperStarComp A (ι i) p _ (strictHenselizationToFinitePullback_fst π x (hz i)).symm).app H
    refine ⟨isIso_globalSectionsUpperStarMap_of_iso (c' i) eᵢ hlocal.1, fun n hn => ?_⟩
    exact (hlocal.2 n hn).of_iso (((upperStar A (c' i)) ⋙ (DerivedCategory.singleFunctor _ 0) ⋙
      cohomology A (V i) (n : ℤ)).mapIso eᵢ.symm)

  have hsections : IsIso (globalSectionsUpperStarMap A c F) :=
    isIso_globalSectionsUpperStarMap_of_finiteCoproduct c ι j c'
      (fun i => (sj i).toCommSq) hP hQ F (fun i => (component i).1)
  have hzero (n : ℕ) (hn : 0 < n) : IsZero ((cohomology A Q (n : ℤ)).obj
      ((DerivedCategory.singleFunctor _ 0).obj ((upperStar A c).obj F))) := by
    apply isZero_cohomology_of_finiteCoproduct j hQ _ n
    intro i
    exact ((component i).2 n hn).of_iso (((DerivedCategory.singleFunctor _ 0) ⋙
      cohomology A (V i) (n : ℤ)).mapIso ((squareUpperStarIso A (sj i).toCommSq).app F).symm)

  have hpush := isIso_globalSectionsUpperStarMap_lowerStar_of_isPullback sq F hsections
  refine ⟨isIso_globalSectionsUpperStarMap_of_iso r e.symm hpush, fun n hn => ?_⟩
  have : IsFinite k := MorphismProperty.of_isPullback sq (inferInstance : IsFinite q)
  have := isIso_baseChangeMap_of_isFinite A sq
  let e' := asIso ((baseChangeMap A sq.toCommSq).app F)
  let ec := ((DerivedCategory.singleFunctor _ 0) ⋙ cohomology A (pullback b t) (n : ℤ)).mapIso
    ((upperStar A r).mapIso e ≪≫ e')
  exact (hzero n hn).of_iso
    (ec ≪≫ cohomologyFiniteDirectImageIso k ((upperStar A c).obj F) (n : ℤ))

end Langlands.AlgebraicGeometry
