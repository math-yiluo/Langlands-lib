import Langlands.Endoscopy.Rigid.AbelianizedStatement
import Langlands.Endoscopy.Rigid.InnerTwistClassificationIff
import Langlands.Endoscopy.Rigid.InnerTwistExistence
import Langlands.Endoscopy.LocalDuality.FiniteRecoveryProof
import Langlands.GroupScheme.ComponentGaloisContinuityProof
import Langlands.GroupScheme.Rational.PolynomialNormCentral
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.Derived.CommutativeTriviality
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # Injectivity of rigid abelianization over p-adic fields and for tori -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj _root_.Topology

universe u

namespace AbelianizedH1

section Conjugation

variable {A : Type*} [Group A]

private theorem conj_one_iff (x : A) : MulAut.conj x = 1 ↔ x ∈ Subgroup.center A := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h y
    have e : x * y * x⁻¹ = y := DFunLike.congr_fun h y
    exact (mul_inv_eq_iff_eq_mul.mp e).symm
  · intro h
    ext y
    exact mul_inv_eq_iff_eq_mul.mpr (h y).symm

private theorem conj_eq_of_central {x y : A} (h : x⁻¹ * y ∈ Subgroup.center A) :
    MulAut.conj x = MulAut.conj y := by
  rwa [← inv_mul_eq_one, ← map_inv, ← map_mul, conj_one_iff]

private theorem conj_smul_congr {Γ : Type*} [Group Γ] [MulDistribMulAction Γ A]
    (σ : Γ) {x y : A} (h : MulAut.conj x = MulAut.conj y) :
    MulAut.conj (σ • x) = MulAut.conj (σ • y) := by
  ext a
  have e : x * (σ⁻¹ • a) * x⁻¹ = y * (σ⁻¹ • a) * y⁻¹ := DFunLike.congr_fun h _
  change (σ • x) * a * (σ • x)⁻¹ = (σ • y) * a * (σ • y)⁻¹
  simpa only [smul_mul', smul_inv', smul_inv_smul] using congrArg (σ • ·) e

end Conjugation

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G C Z : GroupScheme (Spec (CommRingCat.of F))}

local notation "Pts" G:max => affinePoints G (CommAlgCat.of F K)
local notation "Γ" => K ≃ₐ[F] K

/-- A geometric point acting trivially by conjugation lies in the full centre. -/
private theorem center_of_conj_one [IsAlgClosed K] (hG : IsConnectedReductive G) (x : Pts G)
    (hx : MulAut.conj x = 1) : x ∈ (center G).carrier (pointTest F K) := by
  have := hG.smooth
  have := hG.isAffineHom
  let e : LocalGroupIso G G (pointTest F K) := ⟨fun _ => MulEquiv.refl _, fun _ _ _ => rfl⟩
  have he : localConjComposite e e x = e := by
    apply localGroupIso_eq_of_isoPoints
    intro a
    change (𝟙 _ ≫ x) * a * (𝟙 _ ≫ x)⁻¹ = a
    rw [Category.id_comp]
    exact DFunLike.congr_fun hx a
  intro T b g
  have h := congrArg (fun f : LocalGroupIso G G (pointTest F K) => f.toFun b g) he
  change (b ≫ x) * g * (b ≫ x)⁻¹ = g at h
  exact mul_inv_eq_iff_eq_mul.mp h

/-- For a map with central kernel from a connected reductive group, a lift of a
central geometric point is central on all tests. -/
private theorem central_lift [IsAlgClosed K] (hG : IsConnectedReductive G)
    (hC : IsConnectedReductive C) (p : C ⟶ G) (hp : IsCentral (kernelι p)) (x : Pts C)
    (hx : MulAut.conj (C.affinePointsTarget p (CommAlgCat.of F K) x) = 1) :
    x ∈ (center C).carrier (pointTest F K) := by
  have hc := center_of_conj_one hG _ hx
  apply SecondCenter.secondCenterTrivial_of_centralDerivedProduct
    reductiveCentralDerivedProduct F C hC
  intro T b g
  apply (isCentral_kernelι_iff p).mp hp
  have e : Commute (b ≫ x ≫ p.hom.hom) (g ≫ p.hom.hom) := hc T b (g ≫ p.hom.hom)
  simp only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]
  rw [e.eq, mul_inv_cancel_right, mul_inv_cancel]

private theorem conj_lift_eq [IsAlgClosed K] (hG : IsConnectedReductive G)
    (hC : IsConnectedReductive C) (p : C ⟶ G) (hp : IsCentral (kernelι p)) {x y : Pts C}
    (h : MulAut.conj (C.affinePointsTarget p (CommAlgCat.of F K) x) =
      MulAut.conj (C.affinePointsTarget p (CommAlgCat.of F K) y)) :
    MulAut.conj x = MulAut.conj y := by
  have hc := central_lift hG hC p hp (x⁻¹ * y) (by
    rw [map_mul, map_inv, map_mul, map_inv, h, inv_mul_cancel])
  exact conj_eq_of_central (Subgroup.mem_center_iff.mpr fun a => (commute_of_mem_center hc a).eq.symm)

variable [IsGalois F K] {W : UExtension F K} {z : Z ⟶ G}

local notation "pK(" p ")" => affinePointsTarget _ p (CommAlgCat.of F K)

/-- Choose lifts once per value of the rigid cocycle. A finite Galois level both
contains their coordinates and determines the conjugation action. -/
private theorem finite_lifts (hC : IsConnectedReductive C) (p : C ⟶ G)
    [IsAffine C.X.left] (hz : IsCentral z)
    (c : RigidCocycle W (Pts G) (pointSubgroup K z))
    (hl : ∀ w, ∃ x : Pts C, MulAut.conj (pK(p) x) = MulAut.conj (c.val.val w)) :
    ∃ E : FiniteGaloisIntermediateField F K,
      ∃ d : (E ≃ₐ[F] E) → C.affinePoints (CommAlgCat.of F E),
        ∀ w, MulAut.conj (pK(p) (GaloisPoint.relativeExtend F E K C
          (d ((W.proj w).restrictNormal E)))) = MulAut.conj (c.val.val w) := by
  have := hC.isAffineHom
  have := hC.smooth
  have : Finite (Set.range c.val.val) := c.property.1.range_finite
  have hl' : ∀ i : Set.range c.val.val, ∃ x : Pts C, MulAut.conj (pK(p) x) = MulAut.conj i.val := by
    rintro ⟨_, w, rfl⟩
    exact hl w
  choose t ht using hl'
  let l := fun w => t ⟨c.val.val w, w, rfl⟩
  obtain ⟨L, hL, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms F K
    (fun i => GaloisPoint.coordinates F C K (t i))
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_mul_right W c.property.1
  have hopen := isOpen_map_proj W U.toOpenSubgroup
  obtain ⟨E, hE⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp
    (Filter.inter_mem (L.fixingSubgroup_isOpen.mem_nhds L.fixingSubgroup.one_mem)
      (hopen.mem_nhds (Subgroup.one_mem _)))
  have hf : ∀ w (σ : Γ), σ ∈ E.1.fixingSubgroup → σ • l w = l w := by
    intro w σ hσ
    change GaloisPoint.conjugate F K C σ (l w) = l w
    apply (GaloisPoint.coordinates F C K).injective
    ext a
    rw [GaloisPoint.coordinates_conjugate]
    exact DFunLike.congr_fun (hfix σ (hE hσ).1 ⟨c.val.val w, w, rfl⟩) a
  refine ⟨E, descendedValue (W := W) l E.1 hf, fun w => ?_⟩
  rw [relativeExtend_descendedValue]
  let v := liftW W E.1 ((W.proj w).restrictNormal E.1)
  have hv : (W.proj v).restrictNormal E.1 = (W.proj w).restrictNormal E.1 :=
    restrictNormal_proj_liftW _ _
  have hm := inv_mul_mem_pointSubgroup c hU E.1 (fun _ h => (hE h).2) v w hv
  exact (ht ⟨c.val.val v, v, rfl⟩).trans (conj_eq_of_central
    (Subgroup.mem_center_iff.mpr fun a => (commute_of_mem_pointSubgroup hz hm a).eq.symm))

/-- The defect of the finite cochain is central as a scheme point. We test this
after the faithfully flat extension to the algebraic closure. -/
private theorem central_defect [IsAlgClosed K] (hG : IsConnectedReductive G)
    (hC : IsConnectedReductive C) (p : C ⟶ G) (hp : IsCentral (kernelι p))
    [IsAffine C.X.left] (c : RigidCocycle W (Pts G) (pointSubgroup K z))
    (E : IntermediateField F K) [Normal F E]
    (d : (E ≃ₐ[F] E) → C.affinePoints (CommAlgCat.of F E))
    (hd : ∀ w, MulAut.conj (pK(p) (GaloisPoint.relativeExtend F E K C
      (d ((W.proj w).restrictNormal E)))) = MulAut.conj (c.val.val w))
    (σ τ : E ≃ₐ[F] E) :
    (d (σ * τ))⁻¹ * (d σ * GaloisPoint.conjugate F E C σ (d τ)) ∈
      (center C).carrier (GaloisCocycle.cover F E) := by
  let v := liftW W E σ
  let w := liftW W E τ
  have hv : (W.proj v).restrictNormal E = σ := restrictNormal_proj_liftW E _
  have hw : (W.proj w).restrictNormal E = τ := restrictNormal_proj_liftW E _
  have hvw : (W.proj (v * w)).restrictNormal E = σ * τ := by
    change AlgEquiv.restrictNormalHom E (W.proj (v * w)) = _
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) hv hw
  have h1 := hd v
  have h2 := hd w
  have h3 := hd (v * w)
  rw [hv] at h1
  rw [hw] at h2
  rw [hvw] at h3
  have he := GaloisPoint.relativeExtend_conjugate F E K C (W.proj v) (d τ)
  rw [hv] at he
  have : Flat (GaloisCocycle.coverMap F E K).left := (fieldExtension_fpqc E K).2.1
  have : Surjective (GaloisCocycle.coverMap F E K).left := (fieldExtension_fpqc E K).1
  apply mem_center_of_flat_surjective (GaloisCocycle.coverMap F E K)
  apply central_lift hG hC p hp
  change MulAut.conj (pK(p) (GaloisPoint.relativeExtend F E K C
    ((d (σ * τ))⁻¹ * (d σ * GaloisPoint.conjugate F E C σ (d τ))))) = 1
  change GaloisPoint.relativeExtend F E K C (GaloisPoint.conjugate F E C σ (d τ)) =
    W.proj v • GaloisPoint.relativeExtend F E K C (d τ) at he
  simp only [map_mul, map_inv, he, affinePointsTarget_smul]
  rw [h3, h1, conj_smul_congr (W.proj v) h2, c.val.property, UExtension.smul_def,
    map_mul, inv_mul_cancel]

/-- Realize the action on the simply connected group as the Galois action of an
actual form. The formula is valid for every choice of lift at each `w`. -/
private theorem exists_cover_twist [IsAlgClosed K] (hG : IsConnectedReductive G)
    (hC : IsSimplyConnected C) (p : C ⟶ G) (hp : IsCentral (kernelι p)) (hz : IsCentral z)
    (c : RigidCocycle W (Pts G) (pointSubgroup K z))
    (hl : ∀ w, ∃ x : Pts C, MulAut.conj (pK(p) x) = MulAut.conj (c.val.val w)) :
    ∃ H : GroupScheme (Spec (CommRingCat.of F)), ∃ e : Pts C ≃* Pts H,
      IsSimplyConnected H ∧ ∀ (w : W.carrier) (x : Pts C),
        MulAut.conj (pK(p) x) = MulAut.conj (c.val.val w) →
        ∀ g, W.proj w • e g = e (x * (W.proj w • g) * x⁻¹) := by
  have hR := hC.isSemisimple.isConnectedReductive
  have := hR.isAffineHom
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  obtain ⟨E, d, hd⟩ := finite_lifts hR p hz c hl
  obtain ⟨H, e, _, he⟩ := GaloisCocycle.exists_projectiveTwist d
    (fun σ τ T a g => central_defect hG hR p hp c E.1 d hd σ τ T a g) hR.isAffineHom
  let ψ := pullbackIso (K := K) E.1 e
  refine ⟨H, isoPoints ψ, ?_, fun w x hx g => ?_⟩
  · exact (isSimplyConnected_fieldExtension_iff (K := K) H).mp
      (IsSimplyConnected.of_iso ψ.toBaseChangeIso.symm
        ((isSimplyConnected_fieldExtension_iff (K := K) C).mpr hC))
  · have hconj := conj_lift_eq hG hR p hp ((hd w).trans hx.symm)
    change GaloisCocycle.arrow F K (W.proj w) ≫
        e.toFun (𝟙 _ ≫ GaloisCocycle.coverMap F E K) g =
      e.toFun (𝟙 _ ≫ GaloisCocycle.coverMap F E K) (x * (W.proj w • g) * x⁻¹)
    rw [Category.id_comp, ← e.naturality, GaloisCocycle.arrow_coverMap, he]
    exact congrArg (e.toFun (GaloisCocycle.coverMap F E K))
      (DFunLike.congr_fun hconj (W.proj w • g))

/-- In the nonarchimedean case the difference cocycle becomes an ordinary
cocycle on the form above. Its trivialization projects to the required cochain. -/
private theorem related_eq_local [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsAlgClosed K] (hG : IsConnectedReductive G)
    (hC : IsSimplyConnected C) (p : C ⟶ G) (hp : IsCentral (kernelι p)) (hz : IsCentral z)
    (c₁ c₂ : RigidCocycle W (Pts G) (pointSubgroup K z)) (hr : AbRelation W z p c₁ c₂) :
    RigidH1.mk W c₁ = RigidH1.mk W c₂ := by
  obtain ⟨y, hy, hd, ht⟩ := hr
  have hl : ∀ (w : W.carrier) (τ : Γ), ∃ x : Pts C,
      MulAut.conj (pK(p) x) = MulAut.conj (c₁.val.val w) ∧
      (y (W.proj w))⁻¹ * y (W.proj w * τ) = x * (W.proj w • y τ) * x⁻¹ := by
    intro w τ
    obtain ⟨a, x, ha, hx, he⟩ := ht w τ
    exact ⟨x, by rw [hx, map_mul, (conj_one_iff _).mpr ha, one_mul], he⟩
  obtain ⟨H, e, hH, he⟩ := exists_cover_twist hG hC p hp hz c₁ (fun w => by
    obtain ⟨x, hx, _⟩ := hl w 1
    exact ⟨x, hx⟩)
  have := hH.isSemisimple.isConnectedReductive.isAffineHom
  have hc : ∀ (σ τ : Γ), e (y (σ * τ)) = e (y σ) * σ • e (y τ) := by
    intro σ τ
    obtain ⟨w, rfl⟩ := W.surjective_proj σ
    obtain ⟨x, hx, hxy⟩ := hl w τ
    rw [he w x hx, ← hxy, ← map_mul, mul_inv_cancel_left]
  let f : TwistedConjugacy.Cocycle (Γ) (Pts H) := ⟨fun σ => e (y σ), hc⟩
  obtain ⟨a, ha⟩ := Quotient.exact (LocalDuality.simplyConnectedH1 F K H hH f (hy.comp e))
  obtain ⟨b, rfl⟩ := e.surjective a
  refine Quotient.sound ⟨(pK(p) b)⁻¹, fun w => ?_⟩
  obtain ⟨x, hx, _⟩ := hl w 1
  have h : 1 = (e b)⁻¹ * e (y (W.proj w)) * (W.proj w • e b) := ha (W.proj w)
  rw [he w x hx b, ← map_inv, ← map_mul, ← map_mul, ← map_one e] at h
  have hyw : y (W.proj w) = b * (x * (W.proj w • b) * x⁻¹)⁻¹ := by
    apply eq_mul_inv_iff_mul_eq.mpr
    symm
    apply inv_mul_eq_one.mp
    rw [← mul_assoc]
    exact (e.injective h).symm
  have hproj : pK(p) (x * (W.proj w • b) * x⁻¹) =
      c₁.val.val w * (W.proj w • pK(p) b) * (c₁.val.val w)⁻¹ := by
    rw [map_mul, map_mul, map_inv, affinePointsTarget_smul]
    exact DFunLike.congr_fun hx _
  change c₂.val.val w = (pK(p) b)⁻¹⁻¹ * c₁.val.val w * (W.proj w • (pK(p) b)⁻¹)
  apply mul_right_cancel (b := (c₁.val.val w)⁻¹)
  rw [hd, hyw, map_mul, map_inv, hproj, smul_inv']
  group

/-- It suffices to check the generating relation, since the identity on rigid
classes then descends to a left inverse on the quotient. -/
private theorem injective_of_related_eq (W : UExtension F K) (z : Z ⟶ G) (p : C ⟶ G)
    (h : ∀ c₁ c₂, AbRelation W z p c₁ c₂ → RigidH1.mk W c₁ = RigidH1.mk W c₂) :
    Function.Injective (AbelianizedH1.mk W z p) := by
  let r : AbelianizedH1 W z p → SchemeRigidH1 W z := Quot.lift id (by
    rintro _ _ ⟨c₁, c₂, rfl, rfl, hr⟩
    exact h c₁ c₂ hr)
  exact Function.LeftInverse.injective (f := AbelianizedH1.mk W z p) (g := r) (fun _ => rfl)

end AbelianizedH1

/-- Kaletha §3.4. The projection to the abelianized quotient is injective over
nonarchimedean local fields of characteristic zero and for tori. -/
theorem abelianizedBijective : AbelianizedBijectiveStatement.{u} := by
  constructor
  · intro F K _ _ _ _ _ _ _ _ W X hX
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    have : IsSepClosed K := IsSepClosure.sep_closed F
    have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
    exact AbelianizedH1.injective_of_related_eq W X.z (X.π ≫ X.d)
      (AbelianizedH1.related_eq_local hX.reductive hX.cover.isSimplyConnectedCover.isSimplyConnected
        _ hX.cover.isCentral_kernel_comp hX.central)
  · intro F K _ _ _ _ _ W X hX hT
    have := hX.reductive.isAffineHom
    have := hT.isCommMonObj
    apply AbelianizedH1.injective_of_related_eq
    rintro c₁ c₂ ⟨y, _, hd, _⟩
    have hc : c₂ = c₁ := by
      apply Subtype.ext
      apply Subtype.ext
      funext w
      apply mul_inv_eq_one.mp
      rw [hd]
      have hm := hX.cover.range_comp_le_derivedSubgroup (pointTest F K) ⟨y (W.proj w), rfl⟩
      rw [derivedSubgroup_eq_bot_of_isCommMonObj X.G] at hm
      exact hm
    rw [hc]

end Langlands.Endoscopy.Rigid
