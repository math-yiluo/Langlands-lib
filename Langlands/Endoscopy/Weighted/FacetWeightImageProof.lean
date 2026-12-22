import Langlands.Endoscopy.Weighted.FacetDenominator
import Langlands.Endoscopy.Weighted.TameOperatorProof
import Langlands.Endoscopy.Weighted.LeviCoverIndexProof
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent

/-! # Finiteness of the character action of a realized chart: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open EquivariantCharacterValueDescent
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace WeightImage

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B}

local notation "K" => SeparableClosure F

/-- A unit of infinite order in the separable closure: the image of an element of
valuation strictly between `0` and `1`. -/
theorem exists_unit_zpow_eq_one :
    ∃ v : (SeparableClosure F)ˣ, ∀ n : ℤ, v ^ n = 1 → n = 0 := by
  obtain ⟨c, h0, h1⟩ := ValuativeRel.IsNontrivial.exists_lt_one (R := F)
  obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective c
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact h0.ne ha
  have hpow : ∀ m : ℕ, a ^ m = 1 → m = 0 := by
    intro m hm
    by_contra hm0
    have e := congrArg (ValuativeRel.valuation F) hm
    rw [map_pow, map_one, ha] at e
    exact (pow_lt_one₀ h0.le h1 hm0).ne e
  refine ⟨Units.mk0 (algebraMap F (SeparableClosure F) a) ((map_ne_zero _).mpr ha0),
    fun n hn => ?_⟩
  have hn' : (algebraMap F (SeparableClosure F) a) ^ n = 1 := by
    have e := congrArg Units.val hn
    simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one] using e
  rw [← map_zpow₀] at hn'
  have hn'' : a ^ n = 1 := (algebraMap F (SeparableClosure F)).injective (by rw [hn', map_one])
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast] at hn''
    simp [hpow m hn'']
  · rw [zpow_neg, zpow_natCast, inv_eq_one] at hn''
    simp [hpow m hn'']

/-- Characters of the split torus of a chart are determined by their values at the
geometric points. -/
theorem character_ext (C : Chart R P) {χ ψ : D.X}
    (h : ∀ s : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      (Lie.characterValue (C.L.weight χ) s : K) = Lie.characterValue (C.L.weight ψ) s) :
    χ = ψ := by
  by_contra hne
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℤ (sub_ne_zero.mpr hne)
  obtain ⟨v, hv⟩ := exists_unit_zpow_eq_one (F := F)
  let φ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj C.p.torus) →+
      Additive Kˣ :=
    ((zmultiplesHom (Additive Kˣ) (Additive.ofMul v)).comp f.toAddMonoidHom).comp
      C.L.weight.symm.toLinearMap.toAddMonoidHom
  obtain ⟨s, hs⟩ := exists_characterValue_eq C.p.isSplitTorus φ
  have e := Units.ext (h s)
  rw [hs, hs] at e
  have e' : v ^ f χ = v ^ f ψ := by
    have e'' : v ^ f (C.L.weight.symm (C.L.weight χ)) =
        v ^ f (C.L.weight.symm (C.L.weight ψ)) := by
      simp [φ] at e
      exact e
    rwa [C.L.weight.symm_apply_apply, C.L.weight.symm_apply_apply] at e''
  apply hf
  rw [map_sub]
  exact hv _ (by rw [zpow_sub, e', mul_inv_cancel])

/-- The embedded torus is injective on geometric points. -/
theorem point_injective (C : Chart R P) : Function.Injective C.point := by
  have : Mono C.p.toSplitPinning.inclusion.hom.hom := C.p.isMaximalTorus.2.1.mono_overHom
  intro h h' e
  have e' : Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom) =
      Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom) :=
    mul_left_cancel (mul_right_cancel e)
  exact (cancel_mono C.p.toSplitPinning.inclusion.hom.hom).mp
    ((Lie.affineBaseChangeEquiv F K C.G K).injective e')

/-- The two coefficient conjugations of torus points are inverse to each other. -/
theorem inverseConjugate_inv (C : Chart R P) (σ : Gal(K/F))
    (s : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    inverseConjugate F K C.p.torus σ⁻¹ (inverseConjugate F K C.p.torus σ s) = s := by
  apply (Lie.affineBaseChangeEquiv F K C.p.torus.toGrp K).injective
  rw [affineBaseChangeEquiv_inverseConjugate, affineBaseChangeEquiv_inverseConjugate,
    ← GaloisPoint.conjugate_mul]
  have e : σ⁻¹.symm * σ.symm = 1 := mul_inv_cancel σ
  rw [e, GaloisPoint.conjugate_one]

/-- If `σ⁻¹` fixes the character lattice, then the characters intertwine the conjugation
of torus points by `σ⁻¹` with `σ` on values. -/
theorem characterValue_inverseConjugate_inv (C : Chart R P) (σ : Gal(K/F))
    (hχ : characterLattice.galoisRepresentation F K C.p.torus σ⁻¹ = 1) (χ : D.X)
    (s : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    (Lie.characterValue (C.L.weight χ) (inverseConjugate F K C.p.torus σ⁻¹ s) : K) =
      σ (Lie.characterValue (C.L.weight χ) s : K) := by
  have e := characterValue_inverseConjugate F K C.p.torus σ⁻¹ (C.L.weight χ) s
  have e₂ : characterLattice.galoisRepresentation F K C.p.torus σ⁻¹ (C.L.weight χ) =
      C.L.weight χ := by
    rw [hχ]
    rfl
  exact e.trans (congrArg (fun ψ => σ⁻¹.symm (Lie.characterValue ψ s : K)) e₂)

/-- When the conjugator is fixed, a coefficient automorphism moves the embedded torus
points by the conjugation of torus points. -/
theorem smul_point (C : Chart R P) (σ : Gal(K/F))
    (hg : GaloisPoint.conjugate F K C.G σ C.g = C.g)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    σ • C.point h = C.point (inverseConjugate F K C.p.torus σ⁻¹ h) := by
  change GaloisPoint.conjugate F K C.G σ (C.g * _ * C.g⁻¹) = C.g * _ * C.g⁻¹
  rw [map_mul, map_mul, map_inv, hg]
  refine congrArg (fun z => C.g * z * C.g⁻¹) ?_
  refine Eq.trans ?_ (Lie.affineBaseChangeEquiv_target F K C.p.inclusion
    (inverseConjugate F K C.p.torus σ⁻¹ h)).symm
  refine (congrArg (GaloisPoint.conjugate F K C.G σ)
    (Lie.affineBaseChangeEquiv_target F K C.p.inclusion h)).trans ?_
  refine Eq.trans ?_ (congrArg (fun w => w ≫ C.p.inclusion.hom.hom)
    (affineBaseChangeEquiv_inverseConjugate F K C.p.torus σ⁻¹ h)).symm
  exact DFunLike.congr_fun (GroupScheme.affinePointsTarget_naturality C.p.torus.toGrp
    C.p.inclusion (CommAlgCat.ofHom σ.toAlgHom))
    (Lie.affineBaseChangeEquiv F K C.p.torus.toGrp K h)

/-- Every absolute Galois element realizes a tame operator. -/
theorem exists_realizedBy (B : TameFrame A) (σ : Gal(K/F)) : ∃ τ : TameOperator k, τ.RealizedBy B σ := by
  obtain ⟨hn, -, h⟩ := tameOperatorStatement.{u, r} B
  obtain ⟨τ, hτ, -⟩ := h (σ.restrictNormal B.tameField)
  exact ⟨τ, σ.restrictNormal B.tameField, hτ, fun z =>
    (AlgEquiv.restrictNormal_commutes σ B.tameField z).symm⟩

/-- Every tame operator is realized by an absolute Galois element. -/
theorem exists_realizer (B : TameFrame A) (τ : TameOperator k) : ∃ σ : Gal(K/F), τ.RealizedBy B σ := by
  obtain ⟨-, h, -⟩ := tameOperatorStatement.{u, r} B
  obtain ⟨σ, hσ, -⟩ := h τ
  exact ⟨σ.liftNormal K, σ, hσ, fun z => σ.liftNormal_commutes K z⟩

variable {C : Chart R P} {t : Transport R k}

/-- A tame operator realized by an element fixing the conjugator and the characters of
the torus acts trivially on the whole character lattice. -/
theorem weight_eq_one (ht : C.Realizes t) {σ : Gal(K/F)} {τ : TameOperator k}
    (hτ : τ.RealizedBy B σ) (hg : GaloisPoint.conjugate F K C.G σ C.g = C.g)
    (hχ : characterLattice.galoisRepresentation F K C.p.torus σ⁻¹ = 1) : t.weight τ = 1 := by
  ext χ
  change t.weight τ χ = χ
  apply character_ext C
  intro s
  obtain ⟨h', e, hv⟩ := ht.torus τ σ hτ (inverseConjugate F K C.p.torus σ s)
  rw [smul_point C σ hg, inverseConjugate_inv] at e
  have hs : s = h' := point_injective C e
  rw [hs, ← hv χ, ← hs]
  exact (characterValue_inverseConjugate_inv C σ hχ χ
    (inverseConjugate F K C.p.torus σ s)).symm.trans (by rw [inverseConjugate_inv])

/-- The action law: the weights of tame operators realized by `σ₁`, `σ₂` and `σ₁ σ₂`
compose. -/
theorem weight_mul (ht : C.Realizes t) {σ₁ σ₂ : Gal(K/F)} {τ₁ τ₂ τ₃ : TameOperator k}
    (h₁ : τ₁.RealizedBy B σ₁) (h₂ : τ₂.RealizedBy B σ₂) (h₃ : τ₃.RealizedBy B (σ₁ * σ₂)) :
    t.weight τ₃ = t.weight τ₁ * t.weight τ₂ := by
  ext χ
  change t.weight τ₃ χ = t.weight τ₁ (t.weight τ₂ χ)
  apply character_ext C
  intro s
  obtain ⟨τ₄, h₄⟩ := exists_realizedBy B (σ₁ * σ₂)⁻¹
  obtain ⟨h, e₄, -⟩ := ht.torus τ₄ _ h₄ s
  have e : (σ₁ * σ₂) • C.point h = C.point s := by rw [← e₄, smul_inv_smul]
  obtain ⟨h₂', e₂, v₂⟩ := ht.torus τ₂ σ₂ h₂ h
  obtain ⟨h₁', e₁, v₁⟩ := ht.torus τ₁ σ₁ h₁ h₂'
  obtain ⟨h₃', e₃, v₃⟩ := ht.torus τ₃ _ h₃ h
  have hs₁ : s = h₁' := point_injective C (by rw [← e, mul_smul, e₂, e₁])
  have hs₃ : s = h₃' := point_injective C (by rw [← e, e₃])
  have l : (Lie.characterValue (C.L.weight (t.weight τ₃ χ)) s : K) =
      (σ₁ * σ₂) (Lie.characterValue (C.L.weight χ) h : K) := by
    rw [hs₃, v₃ χ]
  have m : (Lie.characterValue (C.L.weight (t.weight τ₁ (t.weight τ₂ χ))) s : K) =
      (σ₁ * σ₂) (Lie.characterValue (C.L.weight χ) h : K) := by
    rw [hs₁, ← v₁ (t.weight τ₂ χ), ← v₂ χ]
    rfl
  exact l.trans m.symm

/-- The weight of a tame operator depends only on a realizing element. -/
theorem weight_eq (ht : C.Realizes t) {σ : Gal(K/F)} {τ τ' : TameOperator k}
    (h : τ.RealizedBy B σ) (h' : τ'.RealizedBy B σ) : t.weight τ = t.weight τ' := by
  obtain ⟨τ₀, h₀⟩ := exists_realizedBy B (1 : Gal(K/F))
  have e := weight_mul (τ₃ := τ) ht h' h₀ (by rw [mul_one]; exact h)
  rw [weight_eq_one ht h₀ (GaloisPoint.conjugate_one F K C.G C.g)
    (by rw [inv_one, map_one]), mul_one] at e
  exact e

/-- The weight of a chosen tame operator realized by an absolute Galois element. -/
def weightOf (B : TameFrame A) (t : Transport R k) (σ : Gal(K/F)) : D.X ≃ₗ[ℤ] D.X :=
  t.weight (exists_realizedBy B σ).choose

theorem weightOf_mul (ht : C.Realizes t) (σ₁ σ₂ : Gal(K/F)) :
    weightOf B t (σ₁ * σ₂) = weightOf B t σ₁ * weightOf B t σ₂ :=
  weight_mul ht (exists_realizedBy B σ₁).choose_spec (exists_realizedBy B σ₂).choose_spec
    (exists_realizedBy B (σ₁ * σ₂)).choose_spec

/-- The character action as a homomorphism on the absolute Galois group. -/
def weightHom (ht : C.Realizes t) : Gal(K/F) →* (D.X ≃ₗ[ℤ] D.X) :=
  MonoidHom.mk' (weightOf B t) (weightOf_mul ht)

theorem weightHom_eq (ht : C.Realizes t) {σ : Gal(K/F)} {τ : TameOperator k}
    (h : τ.RealizedBy B σ) : weightHom ht σ = t.weight τ :=
  weight_eq ht (exists_realizedBy B σ).choose_spec h

end WeightImage

open WeightImage in
theorem weightImageStatement : WeightImageStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t ht
  refine ⟨(weightHom ht).range, ?_, ?_⟩
  · rw [MonoidHom.coe_range]
    ext w
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨τ, rfl⟩
      obtain ⟨σ, hσ⟩ := exists_realizer B τ
      exact ⟨σ, weightHom_eq ht hσ⟩
  · obtain ⟨Eg, hEg, hg⟩ := LeviCoverIndexProof.exists_finite_fixing C.G
      (fun _ : PUnit.{u + 1} => C.g)
    obtain ⟨L, hL, hLfix⟩ :=
      torusLatticeGaloisContinuity F (SeparableClosure F) C.p.torus C.p.isSplitTorus
    have hker : (Eg ⊔ L).fixingSubgroup ≤ (weightHom ht).ker := by
      intro σ hσ
      rw [IntermediateField.fixingSubgroup_sup] at hσ
      obtain ⟨hσg, hσL⟩ := Subgroup.mem_inf.mp hσ
      have hσL' := (IntermediateField.mem_fixingSubgroup_iff _ _).mp (L.fixingSubgroup.inv_mem hσL)
      rw [MonoidHom.mem_ker, weightHom_eq ht (exists_realizedBy B σ).choose_spec]
      exact weight_eq_one ht (exists_realizedBy B σ).choose_spec (hg σ hσg PUnit.unit)
        (hLfix σ⁻¹ hσL').1
    have : (Eg ⊔ L).fixingSubgroup.FiniteIndex :=
      ⟨by
        rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
        exact Module.finrank_pos.ne'⟩
    have : (weightHom ht).ker.FiniteIndex := Subgroup.finiteIndex_of_le hker
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (weightHom ht)).toEquiv

end Langlands.Endoscopy.Weighted.Facet
