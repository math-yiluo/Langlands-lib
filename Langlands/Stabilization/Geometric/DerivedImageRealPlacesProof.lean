import Langlands.Stabilization.Geometric.DerivedImageRealPlacesStatement
import Langlands.GroupScheme.Rational.NumberFieldHasseKernelGaloisLocal
import Langlands.GroupScheme.Rational.DerivedQuotientHasseKernel
import Langlands.GroupScheme.Rational.SimplyConnectedRealPlacesCohomologyProof
import Langlands.GroupScheme.CocycleInnerDifference
import Langlands.GroupScheme.InnerTwistQuotient
import Langlands.GroupScheme.Rational.FiniteGaloisTwistExistence
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.Derived.CocenterTorusQuotientData
import Langlands.GroupScheme.Derived.MaximalTorusProductSurjectivityProof
import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof

/-! # Real detection on the derived image via the inner difference -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.GaloisCocycle
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace DerivedImage

variable {F : Type} [Field F] [NumberField F]
  {G D H : GroupScheme (Spec (CommRingCat.of F))}

omit [NumberField F] in
private theorem at_one (p : Field.absoluteGaloisGroup F → (barSpec F ⟶ D.X))
    (hp : ∀ σ τ, p (σ * τ) = p σ * (galArrow σ ≫ p τ)) : p 1 = 1 := by
  have h := hp 1 1
  have ha : galArrow (1 : Field.absoluteGaloisGroup F) = 𝟙 _ := arrow_one _ _
  rw [one_mul, ha, Category.id_comp] at h
  exact mul_eq_left.mp h.symm

/-- A single finite Galois extension suffices for both cochains. -/
private theorem common_level (p q : Field.absoluteGaloisGroup F → (barSpec F ⟶ D.X))
    (hp : IsLocallyConstant p) (hq : IsLocallyConstant q) (hp₁ : p 1 = 1) (hq₁ : q 1 = 1) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F E)
      (_ : IsGalois F E), ∀ σ : Gal(AlgebraicClosure F/F),
        σ.restrictNormal E = 1 → p σ = 1 ∧ q σ = 1 := by
  have ho : IsOpen {σ : Gal(AlgebraicClosure F/F) | p σ = 1 ∧ q σ = 1} :=
    (hp.isOpen_fiber 1).inter (hq.isOpen_fiber 1)
  obtain ⟨E, hfin, hn, he⟩ := (krullTopology_mem_nhds_one_iff_of_normal F
    (AlgebraicClosure F) _).mp (ho.mem_nhds (x := 1) ⟨hp₁, hq₁⟩)
  refine ⟨E, hfin, IsGalois.mk, fun σ hσ => he ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h := AlgEquiv.restrictNormal_commutes σ E ⟨x, hx⟩
  rw [hσ] at h
  exact h.symm

/-- Recover a cocycle on the finite cover with prescribed values on the global closure. -/
private theorem recover [IsAffine D.X.left] (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] [IsGalois F E]
    (p : Field.absoluteGaloisGroup F → (barSpec F ⟶ D.X))
    (hp : ∀ σ τ, p (σ * τ) = p σ * (galArrow σ ≫ p τ))
    (he : ∀ σ : Gal(AlgebraicClosure F/F), σ.restrictNormal E = 1 → p σ = 1) :
    ∃ ξ : Cocycle D (cover F E), ∀ σ : Field.absoluteGaloisGroup F,
      let a := coverMap F E (AlgebraicClosure F)
      ξ.toFun a (galArrow σ ≫ a) = p σ := by
  let v := GaloisCocycleTowerRecovery.value F E (AlgebraicClosure F) D p hp he
  have hv := GaloisCocycleTowerRecovery.value_mul F E (AlgebraicClosure F) D p hp he
  refine ⟨ofValues (G := D) v hv, fun σ => ?_⟩
  have h := value_refine F E (AlgebraicClosure F) (ofValues (G := D) v hv) σ
  rw [value_ofValues] at h
  have h' := h.trans (GaloisCocycleTowerRecovery.extend_value F E (AlgebraicClosure F) D p hp he σ)
  simp only [value, Cocycle.refine_toFun, Category.id_comp] at h'
  exact h'

section Local

open NumberFieldHasseKernelGaloisLevel
omit [NumberField F]

variable {K E : Type} [Field K] [Algebra F K] [CharZero K] [Field E] [Algebra F E]
  [FiniteDimensional F E] [IsGalois F E]

/-- A point of the finite cover over the local closure supplies its own field embedding. -/
private theorem trivial_of_pair [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (θ : Cocycle H (cover F E))
    (a : (Over.map (algebraBaseMap F K)).obj (barSpec K) ⟶ cover F E)
    (z : (Over.map (algebraBaseMap F K)).obj (barSpec K) ⟶ H.X)
    (hz : ∀ σ : Field.absoluteGaloisGroup K,
      let s := (Over.map (algebraBaseMap F K)).map (galArrow σ)
      θ.toFun a (s ≫ a) = z * (s ≫ z)⁻¹) :
    (θ.baseChangePullback (algebraBaseMap F K)).IsTrivial := by
  let Ω := AlgebraicClosure K
  let j := ringTestRestrictScalarsIso F K Ω
  let t : cover F Ω ⟶ (Over.map (algebraBaseMap F K)).obj (barSpec K) := j.inv
  let b : cover F Ω ⟶ cover F E := t ≫ a
  let _ : Algebra E Ω := (coverEmbedding b).toAlgebra
  have : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq fun x =>
    ((coverEmbedding b).commutes x).symm
  have hb : coverMap F E Ω = b := coverMap_eq b
  refine NumberFieldHasseKernelGaloisLocal.isTrivial_of_galois (F := F) (E := E) (K := K)
    (G := H) θ (t ≫ z) ?_
  intro σ
  let s := (Over.map (algebraBaseMap F K)).map (galArrow σ)
  have hs : t ≫ s = arrow F Ω (σ.restrictScalars F) ≫ t := by
    apply Over.OverMorphism.ext
    simp only [t, j, s, Over.comp_left, Over.map_map_left, ringTestRestrictScalarsIso_inv_left]
    rfl
  rw [← value_refine F E Ω θ (σ.restrictScalars F)]
  change θ.toFun (𝟙 _ ≫ coverMap F E Ω) (arrow F Ω (σ.restrictScalars F) ≫ coverMap F E Ω) =
    (t ≫ z) * (arrow F Ω (σ.restrictScalars F) ≫ t ≫ z)⁻¹
  rw [Category.id_comp, hb]
  change θ.toFun (t ≫ a) (arrow F Ω (σ.restrictScalars F) ≫ t ≫ a) = _
  rw [← Category.assoc, ← hs, Category.assoc, θ.naturality, hz σ,
    MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc t s, hs, Category.assoc]

end Local

section Difference

variable {S : Scheme} {A B : GroupScheme S} {U V : Over S}

/-- The point conjugating the first cocycle to the second gives, after inversion
and transport to the twist, a coboundary for their difference. -/
private theorem difference_pair (ξ ζ : Cocycle A U) (e : LocalGroupIso A B U)
    (he : e.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 A)) ζ)
    (a : V ⟶ U) (s : V ⟶ V) (x : V ⟶ A.X)
    (hx : ζ.toFun a (s ≫ a) = x * ξ.toFun a (s ≫ a) * (s ≫ x)⁻¹) :
    (Cocycle.innerDifference ξ ζ e he).toFun a (s ≫ a) =
      e.toFun a x⁻¹ * (s ≫ e.toFun a x⁻¹)⁻¹ := by
  have hconj : e.toFun a (ζ.toFun a (s ≫ a) * (s ≫ x⁻¹) * (ζ.toFun a (s ≫ a))⁻¹) =
      e.toFun (s ≫ a) (s ≫ x⁻¹) := by
    simpa only [AutomorphicAction.conjugation_act, Grp.id_hom_hom, Category.comp_id]
      using he a (s ≫ a) (s ≫ x⁻¹)
  rw [Cocycle.innerDifference_toFun, ← e.naturality, ← hconj, ← map_inv, ← map_mul]
  apply congrArg (e.toFun a)
  rw [hx, GrpObj.comp_inv]
  group

end Difference

variable {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]

omit [NumberField F] in
/-- Pull a comparison over the global closure through the given localization,
using its commuting square to evaluate both cocycles at the same pair. -/
private theorem local_difference {K : Type} [Field K] [Algebra F K] [CharZero K]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (ξ ζ : Cocycle G (cover F E)) (e : LocalGroupIso G H (cover F E))
    (he : e.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ζ)
    (a : barSpec F ⟶ cover F E) (c : ClosureMap F K)
    (x : (Over.map (algebraBaseMap F K)).obj (barSpec K) ⟶ G.X)
    (hx : ∀ σ : Field.absoluteGaloisGroup K,
      c.embed ≫ ζ.toFun a (galArrow (c.res σ) ≫ a) =
        x * (c.embed ≫ ξ.toFun a (galArrow (c.res σ) ≫ a)) *
          ((Over.map (algebraBaseMap F K)).map (galArrow σ) ≫ x)⁻¹) :
    ((Cocycle.innerDifference ξ ζ e he).baseChangePullback (algebraBaseMap F K)).IsTrivial := by
  refine trivial_of_pair (K := K) _ (c.embed ≫ a) (e.toFun (c.embed ≫ a) x⁻¹) ?_
  intro σ
  apply difference_pair ξ ζ e he _ _ x
  rw [← Category.assoc, c.commutes, Category.assoc, ζ.naturality, ξ.naturality]
  exact hx σ

/-- A smooth quotient onto a torus with simply connected kernel detects the
neutral class when supplemented by the real tests. -/
private theorem real_trivial (hH : IsConnectedReductive H)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    (r : H ⟶ T.toGrp) [Smooth r.hom.hom.left] [Surjective r.hom.hom.left]
    (hT : IsTorus T.toGrp) (hk : IsSimplyConnected (kernel r))
    (θ : Cocycle H (cover F E)) (hq : (θ.map r).IsTrivial)
    (hl : ∀ w : RealPlaceIndex F, (θ.localizeReal w).IsTrivial) : θ.IsTrivial := by
  let : IsAffineHom H.X.hom := hH.isAffineHom
  let : Smooth H.X.hom := hH.smooth
  obtain ⟨D', d', _, _, hd'⟩ := derivedSubgroupRepresentability F H
  obtain ⟨P, i, hi⟩ := TorusExistence.exists_isMaximalTorus H
  have hsurj : Surjective (i ≫ r).hom.hom.left :=
    hd'.surjective_comp_of_surjective_product i r
      (derivedMaximalTorusProductSurjectivity F H D' P d' i hH hd' hi) inferInstance
  refine Cocycle.isTrivial_of_quotient_and_baseChanges (L := E)
    (realPlaceBaseMap (F := F)) r ?_ ?_ θ hq hl
  · intro c
    obtain ⟨z, hz⟩ := realQuotientPointApproximation F hi.1 hT (i ≫ r) hsurj c
    refine ⟨z, fun w => ?_⟩
    obtain ⟨x, hx⟩ := hz w
    let b := realPlaceBaseMap w
    let x' : Over.mk (𝟙 (Spec (CommRingCat.of
        (Langlands.Global.placeCompletion F (.inl w.1))))) ⟶
        ((GroupScheme.baseChange b).obj P.toGrp).X := x
    have hx' : c w = baseChangeSectionHom b T.toGrp z *
        (x' ≫ ((GroupScheme.baseChange b).map (i ≫ r)).hom.hom) := hx
    refine ⟨x'⁻¹ ≫ ((GroupScheme.baseChange b).map i).hom.hom, ?_⟩
    have key : c w * ((x'⁻¹ ≫ ((GroupScheme.baseChange b).map i).hom.hom) ≫
        ((GroupScheme.baseChange b).map r).hom.hom) = baseChangeSectionHom b T.toGrp z := by
      rw [hx', Category.assoc, ← Grp.comp_hom_hom, ← Functor.map_comp, GrpObj.inv_comp,
        mul_inv_cancel_right]
    change baseChangePointsEquiv b T.toGrp _ (c w * _) = _
    rw [key, baseChangePointsEquiv_baseChangeSectionHom]
    exact congrArg (· ≫ z) (toUnit_unique _ _)
  · intro L _ _ _ _ ω hω
    have h : ω.Cohomologous (Cocycle.coboundary 1) :=
      simplyConnectedRealPlacesInjectivity F (kernel r) hk L ω (Cocycle.coboundary 1)
        fun w hw => Cocycle.IsTrivial.cohomologous (hω ⟨w, hw⟩)
          (Cocycle.IsTrivial.baseChange ⟨1, fun _ _ => rfl⟩ _ _ _)
    exact Cocycle.IsTrivial.of_cohomologous h.symm ⟨1, fun _ _ => rfl⟩

/-- Work on a common finite cover. In the twist by the second projected
cocycle the difference has unit image in the unchanged cocenter. -/
private theorem on_finite_cover (d : D ⟶ G) (hG : IsConnectedReductive G)
    (hd : IsDerivedSubgroup d) (hD : IsSimplyConnected D)
    (ξ ζ : Cocycle D (cover F E)) (a : barSpec F ⟶ cover F E)
    (c : ∀ w : NumberField.InfinitePlace F, w.IsReal → ClosureMap F (AtPlace F (.inl w)))
    (hl : ∀ (w : NumberField.InfinitePlace F) (hw : w.IsReal),
      let K := AtPlace F (.inl w)
      let R := Over.map (algebraBaseMap F K)
      ∃ x : R.obj (barSpec K) ⟶ G.X, ∀ σ : Field.absoluteGaloisGroup K,
        (c w hw).embed ≫ (ζ.map d).toFun a (galArrow ((c w hw).res σ) ≫ a) =
          x * ((c w hw).embed ≫ (ξ.map d).toFun a (galArrow ((c w hw).res σ) ≫ a)) *
            (R.map (galArrow σ) ≫ x)⁻¹) :
    (ξ.map d).Cohomologous (ζ.map d) := by
  obtain ⟨T, q, hTa, hq, hT, _⟩ := cocenterQuotientExistence F G D d hG hd
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : QuasiCompact q.hom.hom.left := inferInstance
  have hrep : (SubgroupFunctor.range d).IsRepresentedBy d := hd.2 ▸ hd.isRepresentedBy
  let : Smooth q.hom.hom.left :=
    hq.smooth_of_smooth_kernel hrep hD.isSemisimple.isConnectedReductive.smooth
  let : Surjective q.hom.hom.left := hq.2.1
  have hk : IsSimplyConnected (kernel q) := IsSimplyConnected.of_iso (hq.kernelIso hrep).symm hD
  obtain ⟨H, e, haff, he⟩ := finiteGaloisTwistExistence F E G G hG.isAffineHom
    (AutomorphicAction.conjugation (𝟙 G)) (ζ.map d)
  have hH : IsConnectedReductive H := IsConnectedReductive.of_fieldExtension (K := E)
    (IsConnectedReductive.of_iso e.toBaseChangeIso.symm
      (hG.baseChange_of_algebraicExtension (K := E)))
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let : Smooth H.X.hom := hH.smooth
  obtain ⟨hs, hf, hc⟩ := fieldExtension_fpqc F E
  let : Surjective (Over.mk (algebraBaseMap F E)).hom := hs
  let : Flat (Over.mk (algebraBaseMap F E)).hom := hf
  let : QuasiCompact (Over.mk (algebraBaseMap F E)).hom := hc
  let r := e.descendInnerQuotient q (ζ.map d) he
  obtain ⟨hrsm, hrs⟩ := e.smooth_surjective_descendInnerQuotient q (ζ.map d) he
  let : Smooth r.hom.hom.left := hrsm
  let : Surjective r.hom.hom.left := hrs
  have hkr : IsSimplyConnected (kernel r) :=
    e.isSimplyConnected_kernel_descendInnerQuotient q (ζ.map d) he hk
  apply (Cocycle.isTrivial_innerDifference_iff (ξ.map d) (ζ.map d) e he).mp
  refine real_trivial (E := E) hH r hT hkr _ ?_ ?_
  · have hdq : d.hom.hom ≫ q.hom.hom = 1 := by
      simpa only [Grp.comp_hom_hom, Grp.Hom.hom_one, Mon.Hom.hom_one] using
        congrArg (fun f => f.hom.hom) (hd.comp_eq_one q)
    refine ⟨1, fun u v => ?_⟩
    rw [Cocycle.map_innerDifference_toFun (ξ.map d) (ζ.map d) e he q r
      (e.comp_descendInnerQuotient q (ζ.map d) he)]
    simp only [Cocycle.map, Category.assoc, hdq, MonObj.comp_one]
  · intro w
    obtain ⟨x, hx⟩ := hl w.1 w.2
    exact local_difference (E := E) (K := AtPlace F (.inl w.1))
      (ξ.map d) (ζ.map d) e he a (c w.1 w.2) x hx

end DerivedImage

open DerivedImage

/-- The map to the real places is injective on the image in `H¹(F,G)` of the
first cohomology of the simply connected derived group. -/
theorem derivedImageRealPlaces : DerivedImageRealPlacesStatement := by
  intro F _ _ G D d hG hd hD p q hp hq hp' hq' c
  dsimp only
  intro hl
  let : IsAffineHom D.X.hom := hD.isSemisimple.isConnectedReductive.isAffineHom
  let : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  obtain ⟨E, hfin, hg, he⟩ := common_level (D := D) p q hp hq
    (at_one (D := D) p hp') (at_one (D := D) q hq')
  let a := coverMap F E (AlgebraicClosure F)
  obtain ⟨ξ, hξ⟩ := recover (D := D) E p hp' (fun σ h => (he σ h).1)
  obtain ⟨ζ, hζ⟩ := recover (D := D) E q hq' (fun σ h => (he σ h).2)
  have h : (ξ.map d).Cohomologous (ζ.map d) := by
    apply on_finite_cover (E := E) d hG hd hD ξ ζ a c
    intro w hw
    obtain ⟨x, hx⟩ := hl w hw
    refine ⟨x, fun σ => ?_⟩
    simp only [Cocycle.map, a, hζ, hξ]
    exact hx σ
  obtain ⟨f, hf⟩ := h
  refine ⟨(a ≫ f)⁻¹, fun τ => ?_⟩
  have hv := hf a (galArrow τ ≫ a)
  simp only [Cocycle.twist, Cocycle.map, a, hζ, hξ, Category.assoc] at hv
  rw [GrpObj.comp_inv, inv_inv]
  exact hv

end Langlands.Stabilization.Geometric
