import Langlands.Endoscopy.Weighted.FacetNormalizerComparison
import Langlands.Endoscopy.Weighted.TameOperatorRelation
import Langlands.Endoscopy.Weighted.FacetTransportProof

/-! # Moving a tame cocycle along a twisted normalizer comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'

set_option maxHeartbeats 900000

namespace NormalizerCocycleReduction

variable {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A}

local notation "Γ" => Gal(SeparableClosure F/F)

variable {J : GroupScheme (Spec (CommRingCat.of F))}
  (c : TwistedConjugacy.Cocycle (Gal(SeparableClosure F/F)) (GeometricLie.Points (SeparableClosure F) J))

private theorem wild_fixed (hw : ∀ σ ∈ B.tameField.fixingSubgroup, c.val σ = 1)
    (σ : Γ) (ρ : Γ) (hρ : ρ ∈ B.tameField.fixingSubgroup) : ρ • c.val σ = c.val σ := by
  have hm : σ⁻¹ * ρ * σ ∈ B.tameField.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff] at hρ ⊢
    intro x hx
    have hx' : σ x ∈ B.tameField := B.map_tameField_le σ ⟨x, hx, rfl⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hρ _ hx', ← AlgEquiv.mul_apply,
      inv_mul_cancel, AlgEquiv.one_apply]
  have he := c.property σ (σ⁻¹ * ρ * σ)
  rw [show σ * (σ⁻¹ * ρ * σ) = ρ * σ by group, c.property, hw ρ hρ, hw _ hm,
    smul_one, one_mul, mul_one] at he
  exact he

private theorem value_eq (hw : ∀ σ ∈ B.tameField.fixingSubgroup, c.val σ = 1)
    {σ ρ : Γ} (h : B.operatorOf σ = B.operatorOf ρ) : c.val σ = c.val ρ := by
  have hσ := B.operatorOf_realizedBy σ
  rw [h] at hσ
  have hm := mem_fixing_of_realizedBy hσ (B.operatorOf_realizedBy ρ)
  have he := c.property ρ (ρ⁻¹ * σ)
  rw [mul_inv_cancel_left, hw _ hm, smul_one, mul_one] at he
  exact he

variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'}
  {J' : GroupScheme (Spec (CommRingCat.of L))}

local notation "Γ'" => Gal(SeparableClosure L/L)

private theorem one_eq (B : TameFrame A) (ρ : Γ') (hρ : ρ ∈ B'.tameField.fixingSubgroup) :
    B.operatorOf 1 = B'.operatorOf ρ := by
  rw [IntermediateField.mem_fixingSubgroup_iff] at hρ
  have h : (⟨1, 1⟩ : TameOperator k).RealizedBy B' ρ :=
    (TransportGeneration.realizedBy_congr (B := B') (g := ρ) (g' := 1)
      (fun x => hρ x.val x.property)).mpr TransportGeneration.realizedBy_one
  exact (B.operatorOf_eq TransportGeneration.realizedBy_one).trans (B'.operatorOf_eq h).symm

private theorem transfer (hc : IsLocallyConstant c.val)
    (hw : ∀ σ ∈ B.tameField.fixingSubgroup, c.val σ = 1)
    {M : Subgroup (GeometricLie.Points (SeparableClosure F) J)} (hm : ∀ σ, c.val σ ∈ M)
    (φ : M →* GeometricLie.Points (SeparableClosure L) J')
    (b : TwistedConjugacy.Cocycle Γ' (GeometricLie.Points (SeparableClosure L) J'))
    (hb : IsLocallyConstant b.val)
    (hbw : ∀ σ' ∈ B'.tameField.fixingSubgroup, b.val σ' = 1)
    (hφ : ∀ (τ : TameOperator k) (σ : Γ) (σ' : Γ'),
      τ.RealizedBy B σ → τ.RealizedBy B' σ' → ∀ a a' : M, a'.val = σ • a.val →
        φ a' = b.val σ' * (σ' • φ a) * (b.val σ')⁻¹) :
    ∃ c' : TwistedConjugacy.Cocycle Γ' (GeometricLie.Points (SeparableClosure L) J'),
      IsLocallyConstant c'.val ∧ (∀ σ' ∈ B'.tameField.fixingSubgroup, c'.val σ' = 1) ∧
      ∀ (σ : Γ) (σ' : Γ'), B.operatorOf σ = B'.operatorOf σ' →
        c'.val σ' = φ ⟨c.val σ, hm σ⟩ * b.val σ' := by
  let m (σ : Γ) : M := ⟨c.val σ, hm σ⟩
  choose s hs using fun σ' : Γ' => B.operatorOf_surjective (B'.operatorOf σ')
  let f (σ' : Γ') := φ (m (s σ'))
  have hf (σ : Γ) (σ' : Γ') (h : B.operatorOf σ = B'.operatorOf σ') : φ (m σ) = f σ' :=
    congrArg φ (Subtype.ext (value_eq c hw (h.trans (hs σ').symm)))
  have hlcm : IsLocallyConstant m := IsLocallyConstant.desc m Subtype.val hc Subtype.val_injective
  have hlcf : IsLocallyConstant f := B.locallyConstant_of_operatorOf_eq B' (hlcm.comp φ) hf
  have hmul (σ' ρ' : Γ') : f (σ' * ρ') * b.val (σ' * ρ') =
      f σ' * b.val σ' * σ' • (f ρ' * b.val ρ') := by
    let σ := s σ'
    let ρ := s ρ'
    let a := (m σ)⁻¹ * m (σ * ρ)
    have ha : a.val = σ • (m ρ).val := by
      change (c.val σ)⁻¹ * c.val (σ * ρ) = σ • c.val ρ
      rw [c.property, inv_mul_cancel_left]
    have hσ : (B.operatorOf σ).RealizedBy B' σ' := by
      rw [show B.operatorOf σ = B'.operatorOf σ' from hs σ']
      exact B'.operatorOf_realizedBy σ'
    have he := hφ _ σ σ' (B.operatorOf_realizedBy σ) hσ (m ρ) a ha
    have hprod : m (σ * ρ) = m σ * a := (mul_inv_cancel_left _ _).symm
    rw [← hf (σ * ρ) _ (B.operatorOf_mul_eq B' (hs σ') (hs ρ')), hprod, map_mul, he,
      b.property, smul_mul', ← hf σ σ' (hs σ'), ← hf ρ ρ' (hs ρ')]
    group
  refine ⟨⟨fun σ' => f σ' * b.val σ', hmul⟩, hlcf.mul hb, ?_, ?_⟩
  · intro σ' hσ'
    have hm1 : m 1 = 1 := Subtype.ext (hw 1 (Subgroup.one_mem _))
    change f σ' * b.val σ' = 1
    rw [← hf 1 σ' (one_eq B σ' hσ'), hm1, map_one, hbw σ' hσ', one_mul]
  · intro σ σ' h
    exact congrArg (· * b.val σ') (hf σ σ' h).symm

end NormalizerCocycleReduction

open NormalizerCocycleReduction in
/-- A single comparison of the two normalizers transfers every tame cocycle. -/
theorem facetNormalizerCocycle_of_comparison
    (h : FacetNormalizerComparisonStatement.{i,x,y,r,u,u'}) :
    FacetNormalizerCocycleStatement.{i,x,y,r,u,u'} := by
  intro D R k _ _ N hp hr F _ _ _ _ L _ _ _ _ A B P A' B' Q C E U W t hc he ht ht'
    H J _ H' J' _ d π d' π' hd hd' c hlc hw hn
  obtain ⟨M, φ, b, hM, hb, hbw, hφ, hpairs⟩ := h hp hr W t hc he ht ht' d π d' π' hd hd'
  have hm (σ : Gal(SeparableClosure F/F)) : c.val σ ∈ M := by
    refine hM _ (wild_fixed c hw σ) (fun a => ?_)
    obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ⁻¹
    obtain ⟨a', ha', -⟩ := ht.torus τ σ⁻¹ hτ a
    have ha : σ • C.point a' = C.point a := by rw [← ha', smul_inv_smul]
    obtain ⟨a'', ha''⟩ := hn σ a'
    exact ⟨a'', by rw [ha] at ha''; exact ha''⟩
  obtain ⟨c', hlc', hw', hc'⟩ := transfer c hlc hw hm φ b hb hbw hφ
  refine ⟨c', hlc', hw', fun τ σ σ' hσ hσ' => ?_⟩
  have heq := hc' σ σ' ((B.operatorOf_eq hσ).trans (B'.operatorOf_eq hσ').symm)
  dsimp only
  rw [heq]
  exact hpairs σ' ⟨c.val σ, hm σ⟩

end Langlands.Endoscopy.Weighted.Facet
