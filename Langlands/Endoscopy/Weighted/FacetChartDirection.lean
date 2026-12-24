import Langlands.Endoscopy.Weighted.FacetGeometricWeights
import Langlands.Endoscopy.Weighted.FacetChartHeightProof
import Langlands.GroupScheme.Rational.GenericTorusCocharacter
import Langlands.GroupScheme.Rational.FiniteFieldMaximalTorusTransporterReduction
import Langlands.GroupScheme.Rational.OriginalLeviCocharacter
import Langlands.GroupScheme.Rational.ReductiveParabolicContraction
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.Geometry.Building.MoyPrasadInstability.GenericWeights
import Langlands.ClassFieldTheory.Local.LocalFieldOrder
import Langlands.Endoscopy.Weighted.FacetWeightSplit

/-! # Directions of the rational parabolics of a chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel RealInnerProductSpace

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))

namespace Chart

/-- The pinned torus of a chart is a maximal torus over the ground field. -/
theorem isMaximalTorus_inclusion (C : Chart R P) : IsMaximalTorus C.p.inclusion := by
  have hT : IsTorus C.p.torus.toGrp := LeviHeightProof.isTorus_torus C.p
  have : IsAffine C.p.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : Flat (algebraBaseMap F K) := (fieldExtension_fpqc F K).2.1
  have : Surjective (algebraBaseMap F K) := (fieldExtension_fpqc F K).1
  have hinc : IsClosedSubgroup C.p.inclusion :=
    IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap F K) C.p.isMaximalTorus.2.1
  exact IsMaximalTorus.of_baseChange hinc C.p.isMaximalTorus

/-- A central cocharacter factors through the pinned torus. -/
theorem exists_factor_of_isCentral (C : Chart R P)
    {ψ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G} (hψ : IsCentral ψ) :
    ∃ τ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.p.torus.toGrp,
      τ ≫ C.p.inclusion = ψ :=
  hψ.exists_factor_of_isMaximalTorus isSplitTorus_gm.isTorus C.isMaximalTorus_inclusion

/-- A central cocharacter of a chart lies in the apartment of the chart: on geometric points
it is the base change of its factorization through the pinned torus, which pairs with the
characters by the lattice pairing. -/
theorem inApartment_of_isCentral (C : Chart R P)
    {ψ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G} (hψ : IsCentral ψ) :
    ∃ w : D.X →ₗ[ℤ] ℤ, C.InApartment ψ w := by
  obtain ⟨τ, hτ⟩ := C.exists_factor_of_isCentral hψ
  let ν := cocharacterLattice.baseChange (algebraBaseMap F K) C.p.torus (Additive.ofMul τ)
  refine ⟨((latticePairing _).flip ν).comp C.L.weight.toLinearMap, ?_⟩
  intro u
  let s : Lie.AffinePoints (GroupScheme.Gm (Spec (CommRingCat.of K))).toGrp K :=
    (Lie.affineBaseChangeEquiv F K (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp K).symm u ≫
      (Gm.baseChangeIso (algebraBaseMap F K)).hom.hom.hom
  have hs : Lie.affineBaseChangeEquiv F K (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp K
      (s ≫ (Gm.baseChangeIso (algebraBaseMap F K)).inv.hom.hom) = u := by
    have : s ≫ (Gm.baseChangeIso (algebraBaseMap F K)).inv.hom.hom =
        (Lie.affineBaseChangeEquiv F K (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp K).symm u := by
      simp only [s, Category.assoc]
      change _ ≫ ((Gm.baseChangeIso (algebraBaseMap F K)).hom ≫
        (Gm.baseChangeIso (algebraBaseMap F K)).inv).hom.hom = _
      rw [Iso.hom_inv_id]
      exact Category.comp_id _
    rw [this, MulEquiv.apply_symm_apply]
  refine ⟨s ≫ (CommGroupScheme.groupHom ν).hom.hom, ?_, fun χ => ?_⟩
  · have hc : Commute C.g (u ≫ ψ.hom.hom) := (commute_of_mem_center (hψ _ u) C.g).symm
    have hpt : Lie.affineBaseChangeEquiv F K C.G K
        ((s ≫ (CommGroupScheme.groupHom ν).hom.hom) ≫ C.p.toSplitPinning.inclusion.hom.hom) =
        u ≫ ψ.hom.hom := by
      refine (Lie.affineBaseChangeEquiv_target F K C.p.inclusion
        (s ≫ (CommGroupScheme.groupHom ν).hom.hom)).trans ?_
      rw [show CommGroupScheme.groupHom ν =
        Dynamic.baseChangeCocharacter (algebraBaseMap F K) τ from rfl]
      rw [IntegralModel.affineBaseChangeEquiv_cocharacter, hs, ← hτ]
      simp only [Grp.comp_hom_hom, Category.assoc]
    change u ≫ ψ.hom.hom = C.g * _ * C.g⁻¹
    rw [hpt, hc.eq, mul_assoc, mul_inv_cancel, mul_one]
  · rw [CoordinateWeights.characterValue_cocharacter, ← hs,
      IntegralModel.characterValue_powerHom_pullback,
      SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom]
    rfl

/-- The roots of a chart are stable under negation. -/
theorem exists_neg_root (C : Chart R P) (a : R) : ∃ b : R, D.datum.root b = -D.datum.root a := by
  obtain ⟨i, rfl⟩ := C.L.index.surjective a
  refine ⟨C.L.index (C.p.toSplitPinning.rootDatum.reflectionPerm i i), C.L.weight.injective ?_⟩
  rw [C.L.root, map_neg, C.L.root, RootPairing.root_reflectionPerm,
    RootPairing.reflection_apply_self]

/-- A cocharacter in the apartment of a restricted chart lies, after the embedding, in the
apartment of the ambient chart with the same pairing. -/
theorem Restricts.inApartment_comp {T : Set D.I} {C : Chart R P} {L : Chart T P} {h : T ⊆ R}
    {l : L.G ⟶ C.G} (hl : C.Restricts L h l)
    {ψ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ L.G} {w : D.X →ₗ[ℤ] ℤ}
    (hψ : L.InApartment ψ w) : C.InApartment (ψ ≫ l) w := by
  intro u
  obtain ⟨b, hb, hχ⟩ := hψ u
  obtain ⟨a, ha, he⟩ := hl.torus_reverse b
  refine ⟨a, ?_, fun χ => (he χ).trans (hχ χ)⟩
  rw [← ha, ← hb]
  simp only [Grp.comp_hom_hom, Category.assoc]

/-- The uniformizer of the ground field has infinite order among the geometric units. -/
theorem not_isOfFinOrder_uniformizer :
    ¬IsOfFinOrder (Units.map (algebraMap F K).toMonoidHom
      (ClassFieldTheory.Local.localUniformizer F)) := by
  intro hfin
  obtain ⟨n, hn, hpow⟩ := hfin.exists_pow_eq_one
  have h₁ : ClassFieldTheory.Local.localUniformizer F ^ n = 1 := by
    apply Units.ext
    apply (algebraMap F K).injective
    have := congrArg (fun w : Kˣ => (w : K)) hpow
    simpa using this
  have h₂ := congrArg
    (fun w : Fˣ => ClassFieldTheory.Local.normalizedUnitOrder F (Additive.ofMul w)) h₁
  simp only [ofMul_pow, map_nsmul, ClassFieldTheory.Local.normalizedUnitOrder_localUniformizer,
    ofMul_one, map_zero] at h₂
  simp at h₂
  omega

/-- The pairing of a rational cocharacter in the apartment of a chart realizing a transport
is invariant under the transport. A Galois automorphism realizing the tame operator moves the
image of a geometric point `u` of the multiplicative group to the image of its conjugate, so
the two pairings agree on the conjugate of the base change of a uniformizer, which has
infinite order. -/
theorem InApartment.weight_transport {C : Chart R P} {t : Transport R k} (ht : C.Realizes t)
    {ψ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}
    (hψ : C.InApartment ψ w) (τ : TameOperator k) (χ : D.X) : w (t.weight τ χ) = w χ := by
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
  let c : Kˣ := Units.map (algebraMap F K).toMonoidHom (ClassFieldTheory.Local.localUniformizer F)
  let u : Lie.AffinePoints (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp K :=
    (Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F K))).hom).symm c
  have hpow (n : ℤ) :
      Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of F)) n) u = c ^ n := by
    rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom]
    exact congrArg (· ^ n) (MulEquiv.apply_symm_apply _ c)
  let σu : Lie.AffinePoints (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp K :=
    GaloisPoint.conjugate F K (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp σ u
  have hσu (n : ℤ) : Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of F)) n) σu =
      Units.map σ.toAlgHom.toRingHom.toMonoidHom
        (Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of F)) n) u) :=
    CoordinateWeights.characterValue_affineMap σ.toAlgHom _ u
  obtain ⟨h, hu, hval⟩ := hψ u
  obtain ⟨h₂, hu₂, hval₂⟩ := hψ σu
  obtain ⟨h', hh', hval'⟩ := ht.torus τ σ hσ h
  have hnat : σ • (u ≫ ψ.hom.hom) = σu ≫ ψ.hom.hom :=
    DFunLike.congr_fun (GroupScheme.affinePointsTarget_naturality _ ψ
      (CommAlgCat.ofHom σ.toAlgHom)) u
  have hh : h' = h₂ := WeightImage.point_injective C (by rw [← hh', ← hu, hnat, hu₂])
  have e := hval' χ
  rw [hh, hval, hval₂, hσu, hpow, hpow] at e
  have e' : ((c ^ w χ : Kˣ) : K) = ((c ^ w (t.weight τ χ) : Kˣ) : K) :=
    σ.injective (e.trans (Units.coe_map _ _))
  exact (injective_zpow_iff_not_isOfFinOrder.mpr not_isOfFinOrder_uniformizer
    (Units.ext e')).symm

/-- A rational parabolic whose Levi is a restricted chart is the dynamic parabolic of a
rational cocharacter in the apartment of the ambient chart, whose centralizer is the Levi. -/
theorem Restricts.exists_direction {T : Set D.I} {C : Chart R P} {L : Chart T P} {h : T ⊆ R}
    {l : L.G ⟶ C.G} (hl : C.Restricts L h l) {Bm : IntegralModel ↥𝒪[F] F C.G}
    (Q : LocalParabolic Bm l) :
    ∃ (ψ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G) (w : D.X →ₗ[ℤ] ℤ),
      C.InApartment ψ w ∧ (Dynamic.parabolic ψ).IsRepresentedBy Q.p ∧
      Dynamic.centralizer ψ = SubgroupFunctor.range l := by
  obtain ⟨χ, hχ⟩ := (parabolicDynamic F C.G C.redG Q.P Q.p Q.parabolic.isClosedSubgroup).mp
    Q.parabolic
  obtain ⟨ψ, hψ, hp⟩ := Q.levi.exists_centralCocharacter_of_dynamicParabolic C.redG χ
    ⟨Q.parabolic.isClosedSubgroup.mono_overHom, hχ⟩
  have hc := Q.levi.centralizer_eq_of_dynamicParabolic C.redG ψ hp
  rw [Q.inclusion] at hp hc
  obtain ⟨w, hw⟩ := L.inApartment_of_isCentral hψ
  exact ⟨ψ ≫ l, w, hl.inApartment_comp hw, hp, hc⟩

/-- In apartment coordinates, the Lie algebra of a parabolic represented by the dynamic
parabolic of a cocharacter in the apartment consists of the vectors whose root coordinates
vanish on the roots of negative pairing. -/
theorem InApartment.mem_range_iff_of_parabolic {C : Chart R P}
    {ψ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}
    (hw : C.InApartment ψ w) {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    {j : H ⟶ C.G} (hp : (Dynamic.parabolic ψ).IsRepresentedBy j) (X : ToralPoint D K)
    (z : R → K) :
    C.expand (X, z) ∈ LinearMap.range (Lie.targetMapLinear j K) ↔
      ∀ a : R, w (D.datum.root a) < 0 → z a = 0 := by
  rw [mem_range_of_represented_iff hp]
  exact hw.mem_parabolic_iff X z

/-- If the centralizer of a cocharacter in the apartment is a restricted chart, the roots of
zero pairing are exactly the roots of the restricted chart. -/
theorem Restricts.pairing_eq_zero_iff {T : Set D.I} {C : Chart R P} {L : Chart T P}
    {h : T ⊆ R} {l : L.G ⟶ C.G} (hl : C.Restricts L h l)
    {ψ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}
    (hw : C.InApartment ψ w) (hc : Dynamic.centralizer ψ = SubgroupFunctor.range l) (a : R) :
    w (D.datum.root a) = 0 ↔ a.val ∈ T := by
  classical
  have hr : (Dynamic.centralizer ψ).IsRepresentedBy l := hc ▸ ⟨hl.closed.mono_overHom, rfl⟩
  have key (z : R → K) : C.expand (0, z) ∈ LinearMap.range (Lie.targetMapLinear l K) ↔
      ∀ b : R, w (D.datum.root b) ≠ 0 → z b = 0 :=
    (mem_range_of_represented_iff hr _).trans (hw.mem_centralizer_iff 0 z)
  let δ : R → K := fun b => if b = a then 1 else 0
  constructor
  · intro h0
    have hmem : C.expand (0, δ) ∈ LinearMap.range (Lie.targetMapLinear l K) := by
      refine (key δ).mpr fun b hb => ?_
      have hba : b ≠ a := fun e => hb (e ▸ h0)
      simp [δ, hba]
    obtain ⟨y, hy⟩ := hmem
    obtain ⟨⟨X', z'⟩, rfl⟩ := L.expand.surjective y
    rw [hl.expand] at hy
    have he := congrArg (fun p : ToralPoint D K × (R → K) => p.2 a) (C.expand.injective hy)
    by_contra ha
    simp [insertRoots, ha, δ] at he
  · intro ha
    let δ' : T → K := fun b => if b.val = a.val then 1 else 0
    have hins : insertRoots h δ' = δ := by
      funext b
      by_cases hb : b = a
      · subst hb
        simp [insertRoots, δ', δ, ha]
      · have hb' : b.val ≠ a.val := fun e => hb (Subtype.ext e)
        simp [insertRoots, δ', δ, hb, hb']
    have hmem : C.expand (0, δ) ∈ LinearMap.range (Lie.targetMapLinear l K) :=
      ⟨L.expand (0, δ'), by rw [hl.expand, hins]⟩
    by_contra hne
    simpa [δ] using (key δ).mp hmem a hne

end Chart

/-- The real cocharacter of an integral pairing on the characters: its rational extension,
followed by the inclusion of the rationals into the reals. -/
def realDirection (w : D.X →ₗ[ℤ] ℤ) : RealCocharacters D :=
  LinearMap.liftBaseChange ℚ ((Int.castAddHom ℝ).toIntLinearMap ∘ₗ w)

@[simp]
theorem realDirection_ratMap (w : D.X →ₗ[ℤ] ℤ) (χ : D.X) :
    realDirection w (ratMap D.X χ) = (w χ : ℝ) := by
  simp [realDirection, ratMap]

/-- The real cocharacter of a pairing invariant under an automorphism of the characters is
invariant under its rational extension. -/
theorem realDirection_baseChange (w : D.X →ₗ[ℤ] ℤ) (f : D.X ≃ₗ[ℤ] D.X)
    (hf : ∀ χ, w (f χ) = w χ) (z : D.XQ) :
    realDirection w (f.baseChange ℤ ℚ _ _ z) = realDirection w z := by
  induction z using TensorProduct.inductionOn with
  | tmul q χ => simp [realDirection, hf]
  | add x y hx hy => simp only [map_add, hx, hy]

namespace Chart

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The real cocharacter of a rational cocharacter in the apartment of a chart realizing a
transport lies in the fixed apartment of the transport. -/
theorem InApartment.symm_realDirection_mem_flat {C : Chart R P} {t : Transport R k}
    (ht : C.Realizes t) {ψ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G}
    {w : D.X →ₗ[ℤ] ℤ} (hψ : C.InApartment ψ w) (e : V ≃ₗ[ℝ] RealCocharacters D) :
    e.symm (realDirection w) ∈ t.flat e ∅ := by
  refine ⟨?_, fun τ z => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    simp at ha
  · rw [LinearEquiv.apply_symm_apply]
    exact realDirection_baseChange w _ (InApartment.weight_transport ht hψ τ) z

end Chart

omit [Finite k] in
/-- The inner product of a root vector of the fixed apartment with the real cocharacter of a
pairing is the value of the pairing on the root. -/
theorem inner_rootVector_realDirection {V : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (t : Transport R k)
    (e : V ≃ₗ[ℝ] RealCocharacters D) {w : D.X →ₗ[ℤ] ℤ}
    (hw : e.symm (realDirection w) ∈ t.flat e ∅) (a : D.I) :
    ⟪t.rootVector e a, ⟨e.symm (realDirection w), hw⟩⟫ = (w (D.datum.root a) : ℝ) := by
  rw [Transport.inner_rootVector]
  simp

end Langlands.Endoscopy.Weighted.Facet
