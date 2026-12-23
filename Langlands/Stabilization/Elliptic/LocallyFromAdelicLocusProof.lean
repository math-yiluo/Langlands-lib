import Langlands.Stabilization.Elliptic.LocallyFromAdelicLocus
import Langlands.Global.AdelicIdempotentPatching
import Langlands.Global.NumberFieldAdeleTensorComparison
import Langlands.GroupScheme.Rational.SplitSolvablePicardSection
import Langlands.GroupScheme.AffineClosedOrbit
import Langlands.Endoscopy.Weighted.ToralOrbitDescent
import Langlands.GroupScheme.Absolute.CentralizerProductClosedness
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof

/-! # Local stable conjugacy and the geometric adelic orbit -/

noncomputable section
namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme Global
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

namespace GeometricAdeles

variable {F : Type} [Field F] [NumberField F]
local notation "K" => AlgebraicClosure F

def stage (E : IntermediateField F K) : Adeles F ⊗[F] E →ₐ[F] GeometricAdeles F :=
  Algebra.TensorProduct.map (AlgHom.id F _) E.val

theorem stage_injective (E : IntermediateField F K) : Function.Injective (stage E) :=
  TensorProduct.map_injective_of_flat_flat (LinearMap.id : Adeles F →ₗ[F] Adeles F)
    E.val.toLinearMap Function.injective_id E.val.injective

theorem exists_stage {I : Type} [Fintype I] (d : I → GeometricAdeles F) :
    ∃ (E : IntermediateField F K) (_ : FiniteDimensional F E)
      (b : I → Adeles F ⊗[F] E), ∀ i, stage E (b i) = d i := by
  classical
  choose s hs using fun i => (d i).exists_finset
  let S := Finset.univ.biUnion fun i => (s i).image Prod.snd
  let E := IntermediateField.adjoin F (S : Set K)
  have hx (i : I) (p : ↥(s i)) : p.1.2 ∈ E :=
    IntermediateField.subset_adjoin F _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ p.2⟩)
  refine ⟨E, inferInstance, fun i => ∑ p : ↥(s i), p.1.1 ⊗ₜ[F] (⟨p.1.2, hx i p⟩ : E), ?_⟩
  intro i
  rw [map_sum, hs i]
  exact Finset.sum_coe_sort (s i) (fun p => p.1 ⊗ₜ[F] p.2)

def stageEquiv (E : IntermediateField F K) [NumberField E] :
    (Adeles F ⊗[F] E) ≃+* Adeles E :=
  (Algebra.TensorProduct.comm F _ _).toRingEquiv.trans (numberFieldAdeleTensorEquiv F E).toRingEquiv

theorem patch {I : Type} [Fintype I] (d : I → GeometricAdeles F) (hd : ∑ i, d i = 1) :
    ∃ e : I → GeometricAdeles F, (∀ i, e i * e i = e i) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧ IsUnit (∑ i, e i * d i) := by
  classical
  obtain ⟨E, hE, b, hb⟩ := exists_stage d
  let := NumberField.of_module_finite F E
  let φ := stageEquiv E
  let g := (stage E).toRingHom.comp φ.symm.toRingHom
  have h (i : I) : g (φ (b i)) = d i := by
    change stage E (φ.symm (φ (b i))) = _
    rw [φ.symm_apply_apply, hb]
  have hsum : ∑ i, b i = 1 := by
    apply stage_injective E
    rw [map_sum]
    simp only [hb, hd]
    exact (stage E).map_one.symm
  have htop : Ideal.span (Set.range (fun i => φ (b i))) = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← map_one φ, ← hsum, map_sum]
    exact Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨e, -, hi, ho, hu⟩ := exists_adele_idempotent_patch _ htop
  refine ⟨fun i => g (e i), fun i => by rw [← map_mul, hi],
    fun i j hij => by rw [← map_mul, ho i j hij, map_zero], ?_⟩
  simpa only [map_sum, map_mul, h] using hu.map g

/-- Every invertible module over the geometric adeles is free. -/
theorem pic (F : Type) [Field F] [NumberField F] :
    Subsingleton (CommRing.Pic (GeometricAdeles F)) := by
  classical
  apply CommRing.Pic.subsingleton_iff.mpr
  intro M _ _ hM
  obtain ⟨S, hS⟩ := ((Module.Invertible.linearEquiv (GeometricAdeles F) M).symm 1).exists_finset
  replace hS : 1 = ∑ i ∈ S, i.1 i.2 := by
    simpa [LinearEquiv.symm_apply_eq, Module.Invertible.linearEquiv] using hS
  let f := fun i : ↥S => i.1.1
  let m := fun i : ↥S => i.1.2
  obtain ⟨e, he, ho, hu⟩ := patch (fun i : ↥S => f i (m i))
    ((Finset.sum_coe_sort S (fun i => i.1 i.2)).trans hS.symm)
  let l := ∑ i, e i • f i
  have hl : l (∑ i, e i • m i) = ∑ i, e i * f i (m i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
      Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_eq_single i]
    · rw [he]
    · intro j _ hji
      rw [ho i j hji.symm, zero_mul]
    · simp
  exact Module.Free.of_equiv <| .symm <| .ofBijective l
    (Module.Invertible.bijective_of_surjective <| LinearMap.range_eq_top.mp <|
      Ideal.eq_top_of_isUnit_mem _ ⟨_, hl⟩ hu)

open AdelicFunctoriality

/-- The field tests at places of `F` detect zero in the geometric adeles. -/
theorem eq_zero (a : GeometricAdeles F)
    (ha : ∀ (v : Place F) (L : Type) [Field L] [IsAlgClosed L] [Algebra F L]
      (j : placeCompletion F v →ₐ[F] L) (q : GeometricAdeles F →ₐ[F] L),
      q.comp Algebra.TensorProduct.includeLeft = j.comp (adeleProjection F v) → q a = 0) :
    a = 0 := by
  obtain ⟨E, hE, b, hb⟩ := exists_stage (fun _ : Unit => a)
  let := NumberField.of_module_finite F E
  let x := b ()
  suffices stageEquiv E x = 0 by
    have hx : x = 0 := (stageEquiv E).injective (this.trans (map_zero _).symm)
    rw [← hb (), show b () = 0 from hx, map_zero]
  have test (v : Place F) (L : Type) [Field L] [Algebra E L] (π : Adeles E →ₐ[E] L)
      (c : placeCompletion F v →+* L)
      (hc : ∀ y, c (adeleProjection F v y) = π (adeleInclusion y)) : π (stageEquiv E x) = 0 := by
    let Ω := AlgebraicClosure L
    let : Algebra F Ω := ((algebraMap E Ω).comp (algebraMap F E)).toAlgebra
    let : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let u := IsScalarTower.toAlgHom E L Ω
    let i : K →ₐ[E] Ω := IsAlgClosed.lift
    let j : placeCompletion F v →ₐ[F] Ω :=
      { u.toRingHom.comp c with
        commutes' := by
          intro t
          change u (c (algebraMap F (placeCompletion F v) t)) = _
          rw [← (adeleProjection F v).commutes t, hc, adeleInclusion_diagonal,
            π.commutes, u.commutes]
          rfl }
    let q : GeometricAdeles F →ₐ[F] Ω := Algebra.TensorProduct.lift
      (j.comp (adeleProjection F v)) (i.restrictScalars F) fun _ _ => Commute.all _ _
    have hq : q.comp Algebra.TensorProduct.includeLeft = j.comp (adeleProjection F v) := by
      ext y
      simp [q]
    have he (z : Adeles F ⊗[F] E) : q (stage E z) = u (π (stageEquiv E z)) := by
      induction z with
      | tmul y t =>
        change u (c (adeleProjection F v y)) * i (algebraMap E K t) =
          u (π (algebraMap E (Adeles E) t * adeleInclusion y))
        rw [hc, i.commutes, map_mul, π.commutes, map_mul, u.commutes, mul_comm]
      | add z w hz hw => simp only [map_add, hz, hw]
    apply u.injective
    change u (π (stageEquiv E x)) = u 0
    rw [← he, show stage E x = a from hb (), ha v Ω j q hq, map_zero]
  apply Prod.ext
  · funext w
    exact test (.inl (w.comap (algebraMap F E))) w.Completion (adeleProjection E (.inl w))
      (infiniteCompletionMap (algebraMap F E) w) (fun _ => rfl)
  · apply IsDedekindDomain.FiniteAdeleRing.ext E
    intro w
    exact test (.inr (w.under (NumberField.RingOfIntegers F))) (w.adicCompletion E)
      (adeleProjection E (.inr w))
      (FiniteExtension.completionMap (w.under (NumberField.RingOfIntegers F)) w) (fun _ => rfl)

end GeometricAdeles

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

namespace ToralDescent

variable {k : Type} [Field k] [IsAlgClosed k] {H : GroupScheme (Spec (CommRingCat.of k))}
  {D : CommGroupScheme (Spec (CommRingCat.of k))} {i : D.toGrp ⟶ H}

/-- Closedness of the whole orbit map image from the rational torus-fixed orbit. -/
theorem closed (hH : IsConnectedReductive H) (w : rationalPoints H)
    (hi : IsMaximalTorus i) (hr : (H.pointCentralizer w).IsRepresentedBy i) :
    IsClosed (Set.range ((conjugationSchemeAction H).orbitMap w).left) := by
  let a := conjugationSchemeAction H
  have : Smooth H.X.hom := hH.smooth
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : ConnectedSpace H.X.left := hH.connectedSpace
  have hunit : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≫ w = w := by
    change toUnit (𝟙_ (Over (Spec (CommRingCat.of k)))) ≫ w = w
    rw [toUnit_unit, Category.id_comp]
  obtain ⟨Z, hZ, hmem⟩ := Endoscopy.Weighted.TorusFixedOrbit.exists_isClosed_orbit_of_torus
    a hi w (by
      intro t
      have hm : t ≫ i.hom.hom ∈ (H.pointCentralizer w).carrier _ := by
        rw [← hr.2]
        exact SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩
      rw [pointCentralizer, SchemeAction.mem_stabilizer, hunit] at hm
      exact hm)
  have hsubset : Set.range (a.orbitMap w).left ⊆ Z := by
    have : JacobsonSpace H.X.left := LocallyOfFiniteType.jacobsonSpace H.X.hom
    rintro _ ⟨x, rfl⟩
    by_contra hx
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
      (show ((a.orbitMap w).left ⁻¹' Zᶜ).Nonempty from ⟨x, hx⟩)
      (hZ.isOpen_compl.preimage (a.orbitMap w).left.continuous).isLocallyClosed
    let g : rationalPoints H := Over.homMk (pointOfClosedPoint H.X.hom y hyc) (by simp)
    apply hy
    have hg := (hmem (g ≫ a.orbitMap w)).mpr ⟨g, by
      rw [a.comp_orbitMap, hunit]⟩
    change (a.orbitMap w).left (pointOfClosedPoint H.X.hom y hyc (IsLocalRing.closedPoint k)) ∈ Z at hg
    rw [pointOfClosedPoint_apply] at hg
    exact hg
  apply CentralizerProduct.isClosed_range_of_rational_closure_points
  intro y hy
  obtain ⟨g, hg⟩ := (hmem y).mp (closure_minimal hsubset hZ
    (hy ⟨IsLocalRing.closedPoint k, rfl⟩))
  refine ⟨g, ?_⟩
  rw [SchemeAction.comp_orbitMap, hunit]
  exact hg.symm

/-- Correct a conjugator on a cover by a centralizer cochain and descend it. -/
theorem descend {S : Scheme} {B C : GroupScheme S} {j : C ⟶ B}
    (r s : Over.mk (𝟙 S) ⟶ B.X) (hr : (B.pointCentralizer r).IsRepresentedBy j)
    (U : Over S) [EffectiveEpi U.hom] (hv : ∀ ξ : Cocycle C U, ξ.IsTrivial)
    (g : U ⟶ B.X) (hg : g * (toUnit U ≫ r) * g⁻¹ = toUnit U ≫ s) : IsConj r s := by
  have : Mono j.hom.hom := hr.1
  have ha {Z : Over S} (a : Z ⟶ U) : (a ≫ g) * (toUnit Z ≫ r) * (a ≫ g)⁻¹ = toUnit Z ≫ s := by
    simpa only [MonObj.comp_mul, GrpObj.comp_inv, comp_toUnit_assoc] using
      congrArg (a ≫ ·) hg
  have hval : ∀ {Z : Over S} (a b : Z ⟶ U),
      ∃ t : Z ⟶ C.X, t ≫ j.hom.hom = (Cocycle.coboundary g⁻¹).toFun a b := by
    intro Z a b
    apply SubgroupFunctor.mem_range.mp
    rw [hr.2, mem_pointCentralizer]
    simp only [Cocycle.coboundary, GrpObj.comp_inv, inv_inv]
    calc
      _ = (a ≫ g)⁻¹ * ((b ≫ g) * (toUnit Z ≫ r) * (b ≫ g)⁻¹) * (b ≫ g) := by group
      _ = _ := by rw [ha b, ← ha a]; group
  obtain ⟨f, hf⟩ := hv ((Cocycle.coboundary g⁻¹).lift j hval)
  let d := f ≫ j.hom.hom
  obtain ⟨u, hu, hus⟩ := exists_section_of_forall_eq (g * d) fun {Z} a b => by
    have h := Cocycle.lift_toFun _ _ hval a b
    rw [hf a b, MonObj.mul_comp, GrpObj.inv_comp] at h
    simp only [Cocycle.coboundary, GrpObj.comp_inv, inv_inv, Category.assoc] at h
    simp only [MonObj.comp_mul, d]
    calc
      _ = (a ≫ g) * ((a ≫ f ≫ j.hom.hom) * (b ≫ f ≫ j.hom.hom)⁻¹) *
          (b ≫ f ≫ j.hom.hom) := by group
      _ = _ := by rw [h]; group
  let t : Over.mk (𝟙 S) ⟶ B.X := Over.homMk u hus
  have ht : toUnit U ≫ t = g * d := Over.OverMorphism.ext hu
  have hd : d * (toUnit U ≫ r) = (toUnit U ≫ r) * d := by
    rw [← mem_pointCentralizer, ← hr.2]
    exact SubgroupFunctor.mem_range.mpr ⟨f, rfl⟩
  have he : Epi (toUnit U).left := inferInstanceAs (Epi U.hom)
  have : Epi (toUnit U) := Over.epi_of_epi_left _
  refine isConj_iff.mpr ⟨t, (cancel_epi (toUnit U)).mp ?_⟩
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ht, mul_assoc g, hd, ← hg]
  group

open CategoryTheory.Limits

/-- Lifting from the schematic orbit over a Picard-trivial affine test. -/
theorem lift (hH : IsConnectedReductive H) (w : rationalPoints H)
    (hi : IsMaximalTorus i) (hr : (H.pointCentralizer w).IsRepresentedBy i)
    {T : Over (Spec (CommRingCat.of k))} [IsAffine T.left] [Subsingleton (CommRing.Pic Γ(T.left, ⊤))]
    (y : T ⟶ H.X) (hy : ∃ u, u ≫ (conjugationSchemeAction H).orbitImageInclusion w = y) :
    IsConj (toUnit T ≫ w) y := by
  let a := conjugationSchemeAction H
  have : Smooth H.X.hom := hH.smooth
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : IsReduced H.X.left := Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
    k H.X.left H.X.hom
  obtain ⟨v, hv⟩ := hy
  let p := a.orbitImageProjection w
  obtain ⟨hfl, hsu, -⟩ := a.orbitImageProjection_faithfullyFlat w (closed hH w hi hr)
  have : Flat p.left := hfl
  have : Surjective p.left := hsu
  let U : Over T.left := Over.mk (pullback.snd p.left v.left)
  have : Flat U.hom := inferInstanceAs (Flat (pullback.snd p.left v.left))
  have : Surjective U.hom := inferInstanceAs (Surjective (pullback.snd p.left v.left))
  have : IsAffine U.left := inferInstanceAs (IsAffine (pullback p.left v.left))
  let q : (Over.map T.hom).obj U ⟶ T := Over.homMk U.hom rfl
  let g : (Over.map T.hom).obj U ⟶ H.X := Over.homMk (pullback.fst p.left v.left) (by
    rw [← Over.w p, ← Category.assoc, pullback.condition, Category.assoc, Over.w v]
    rfl)
  have hgp : g ≫ p = q ≫ v := Over.OverMorphism.ext pullback.condition
  have hg : g * (q ≫ toUnit T ≫ w) * g⁻¹ = q ≫ y := by
    rw [comp_toUnit_assoc, ← conjugationSchemeAction_act, ← SchemeAction.comp_orbitMap,
      ← SchemeAction.orbitImageProjection_comp, ← Category.assoc, hgp, Category.assoc, hv]
  let B := (baseChange T.hom).obj H
  let r : Over.mk (𝟙 T.left) ⟶ B.X := (baseChangeBasePointsEquiv T.hom H).symm (toUnit T ≫ w)
  let s : Over.mk (𝟙 T.left) ⟶ B.X := (baseChangeBasePointsEquiv T.hom H).symm y
  have hr' := hr.baseChange T.hom
  rw [pointCentralizer_baseChange] at hr'
  have hsplit : IsSplitTorus D.toGrp := hi.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  have hvn := SplitSolvablePicard.picCocyclesVanish_of_isSplitTorus hsplit T U
  have hcon : IsConj r s := by
    apply descend r s hr' U hvn ((baseChangePointsEquiv T.hom H U).symm g)
    apply (baseChangePointsEquiv T.hom H U).injective
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    unfold r s
    rw [baseChangePointsEquiv_toUnit_comp_symm, baseChangePointsEquiv_toUnit_comp_symm]
    exact hg
  have hm := (baseChangeBasePointsEquiv T.hom H).toMonoidHom.map_isConj hcon
  simpa [r, s] using! hm

section Detection

variable {R : Type} [CommRing R] [Algebra k R]

omit [IsAlgClosed k] in
/-- Test equations of the schematic orbit by a separating family of field points. -/
theorem factor [IsAffine H.X.left] (w : rationalPoints H) (y : Lie.AffinePoints H R)
    (h : ∀ r : R, (∀ (L : Type) [Field L] [Algebra k L] (q : R →ₐ[k] L),
      IsConj (toUnit _ ≫ w) (Lie.affineMap H q y) → q r = 0) → r = 0) :
    ∃ u, u ≫ (conjugationSchemeAction H).orbitImageInclusion w = y := by
  let a := conjugationSchemeAction H
  let m := a.orbitImageInclusion w
  apply ImageGeneration.exists_over_factor_of_ker_le
  apply Scheme.IdealSheafData.le_of_isAffine
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  intro z hz
  change m.left.appTop.hom z = 0 at hz
  change y.left.appTop.hom z = 0
  let gammaIso := Scheme.ΓSpecIso (CommRingCat.of R)
  apply (ConcreteCategory.bijective_of_isIso gammaIso.hom).injective
  rw [map_zero]
  apply h
  intro L _ _ q hq
  obtain ⟨g, hg⟩ := isConj_iff.mp hq
  have he : (g ≫ a.orbitImageProjection w) ≫ m = Lie.affineMap H q y := by
    unfold m a
    rw [Category.assoc, SchemeAction.orbitImageProjection_comp, SchemeAction.comp_orbitMap,
      conjugationSchemeAction_act, hg]
  let f := CommRingCat.ofHom q.toRingHom
  have he' : (g ≫ a.orbitImageProjection w).left ≫ m.left = Spec.map f ≫ y.left :=
    congrArg Over.Hom.left he
  have hz' : (Spec.map f ≫ y.left).appTop.hom z = 0 := by
    rw [← he', Scheme.Hom.comp_appTop]
    change (g ≫ a.orbitImageProjection w).left.appTop.hom (m.left.appTop.hom z) = 0
    rw [hz, map_zero]
  rw [Scheme.Hom.comp_appTop] at hz'
  change (gammaIso.hom ≫ f).hom (y.left.appTop.hom z) = 0
  rw [← Scheme.ΓSpecIso_naturality]
  change (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom
    ((Spec.map f).appTop.hom (y.left.appTop.hom z)) = 0
  exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom hz').trans (map_zero _)

end Detection

end ToralDescent

namespace InnerIdentification

variable {F : Type} [Field F] [NumberField F] {J G : GroupScheme (Spec (CommRingCat.of F))}
local notation "K" => AlgebraicClosure F
local notation "b₀" => algebraBaseMap F K
local notation "H" => Functor.obj (GroupScheme.baseChange b₀) J

variable (e : InnerIdentification J G)

/-- Transfer on tests with a chosen geometric field structure. -/
def transfer (A : Type) [CommRing A] [Algebra F A] [Algebra K A] [IsScalarTower F K A] :
    Lie.AffinePoints H A ≃* Lie.AffinePoints G A :=
  (Lie.affineBaseChangeEquiv F K J A).trans
    (e.ψ.toFun ((algSpec (CommRingCat.of F)).map
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom F K A)).op))

omit [NumberField F] in
theorem transfer_naturality {A B : Type} [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] [Algebra K A] [Algebra K B]
    [IsScalarTower F K A] [IsScalarTower F K B]
    (q : A →ₐ[K] B) (y : Lie.AffinePoints H A) :
    e.transfer B (Lie.affineMap H q y) = Lie.affineMap G (q.restrictScalars F) (e.transfer A y) := by
  let t := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (q.restrictScalars F)).op
  let a := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom F K A)).op
  let a' := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom F K B)).op
  have h : t ≫ a = a' := by
    unfold t a a'
    rw [← Functor.map_comp]
    congr 1
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    ext c
    exact q.commutes c
  unfold transfer
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, Lie.affineBaseChangeEquiv_naturality]
  change e.ψ.toFun a' (t ≫ _) = t ≫ e.ψ.toFun a _
  rw [← h, e.ψ.naturality]

/-- The section of `J` over the algebraic closure. -/
def geometricSection (z : StrongClass F J) : rationalPoints H :=
  (baseChangeBasePointsEquiv b₀ J).symm (extendSection F J K z.rep.element)

theorem transfer_section (z : StrongClass F J) (A : Type) [CommRing A]
    [Algebra F A] [Algebra K A] [IsScalarTower F K A] :
    e.transfer A (toUnit _ ≫ geometricSection z) =
      Lie.affineMap G (IsScalarTower.toAlgHom F K A) (e.point z) := by
  let a := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom F K A)).op
  have h : Lie.affineBaseChangeEquiv F K J A (toUnit _ ≫ geometricSection z) =
      a ≫ extendSection F J K z.rep.element := by
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, Over.comp_left, Category.assoc]
    have hw := baseChangeBasePointsEquiv_left b₀ J (geometricSection z)
    unfold geometricSection at hw ⊢
    rw [MulEquiv.apply_symm_apply] at hw
    rw [← hw, Over.comp_left]
    rfl
  unfold transfer
  rw [MulEquiv.trans_apply, h]
  change e.ψ.toFun a (a ≫ _) = a ≫ e.ψ.toFun (𝟙 _) _
  simpa only [Category.comp_id] using e.ψ.naturality a (𝟙 _) (extendSection F J K z.rep.element)

private theorem conj_transfer {A B : Type*} [Group A] [Group B] (f : A ≃* B) (x y : A) :
    IsConj (f x) (f y) ↔ IsConj x y :=
  ⟨fun h => by simpa using f.symm.toMonoidHom.map_isConj h, fun h => f.toMonoidHom.map_isConj h⟩

/-- Apply the field tests to the inverse image of the adelic point, then descend a conjugator. -/
theorem conj_geometric (hJ : IsConnectedReductive J) (z : StrongClass F J)
    (x : AdelicGroupPoints F G) (hx : e.LocallyFrom z x) :
    IsConj (Lie.affineMap G (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F) x)
      (Lie.affineMap G (Algebra.TensorProduct.includeRight : K →ₐ[F] GeometricAdeles F) (e.point z)) := by
  let R := GeometricAdeles F
  let iR : K →ₐ[F] R := Algebra.TensorProduct.includeRight
  let : Algebra K R := iR.toRingHom.toAlgebra
  let : IsScalarTower F K R := IsScalarTower.of_algHom iR
  let t : Adeles F →ₐ[F] R := Algebra.TensorProduct.includeLeft
  let y := (e.transfer R).symm (Lie.affineMap G t x)
  let w := geometricSection z
  let B := H
  have hB : IsConnectedReductive B := hJ.baseChange_toAlgebraicClosure
  have : Smooth J.X.hom := hJ.smooth
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  have : IsAffineHom B.X.hom := hB.isAffineHom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have hi := (maximalTorusBaseChange F K J _ z.rep.a.inclusion
    z.rep.a.isMaximal.1 z.rep.a.isMaximal.2.1).mp z.rep.a.isMaximal
  have hr := z.rep.centralizer.baseChange b₀
  rw [pointCentralizer_baseChange] at hr
  let := GeometricAdeles.pic F
  let T := (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K R))
  have : Subsingleton (CommRing.Pic Γ(T.left, ⊤)) :=
    subsingleton_pic_Γ_Spec (CommRingCat.of R)
  have hc : IsConj (toUnit _ ≫ w) y := by
    apply ToralDescent.lift hB w hi hr (T := T) y
    apply ToralDescent.factor w y
    intro r htest
    apply GeometricAdeles.eq_zero r
    intro v L _ _ _ j q hq
    let i := q.comp iR
    let : Algebra K L := i.toRingHom.toAlgebra
    let : IsScalarTower F K L := IsScalarTower.of_algHom i
    let q' : R →ₐ[K] L := { q.toRingHom with commutes' := fun _ => rfl }
    apply htest L q'
    apply (conj_transfer (e.transfer L) _ _).mp
    unfold w y
    rw [e.transfer_section, e.transfer_naturality, MulEquiv.apply_symm_apply, ← Lie.affineMap_comp]
    have he : (q'.restrictScalars F).comp t = j.comp (adeleProjection F v) := hq
    rw [he]
    exact (hx v L j i).symm
  have hm := (conj_transfer (e.transfer R) _ _).mpr hc
  unfold w y at hm
  rw [e.transfer_section, MulEquiv.apply_symm_apply] at hm
  exact hm.symm

end InnerIdentification

/-- Local stable conjugacy puts the point in the given geometric adelic class. -/
theorem locallyFromAdelicLocus : LocallyFromAdelicLocusStatement := by
  intro F _ _ J G _ _ e hJ _ z x hx
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (e.conj_geometric hJ z x hx)

end Langlands.Stabilization.Elliptic
