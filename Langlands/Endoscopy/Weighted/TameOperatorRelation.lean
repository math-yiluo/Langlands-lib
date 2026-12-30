import Langlands.Endoscopy.Weighted.FacetTransportGenerationProof
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Endoscopy.Weighted.TameQuotientProof

/-! # Closed correspondence of absolute Galois elements with the same tame operator -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TameFrame

open LocalGalois LocalGalois.Separable Henniart.Laumon IsLocalRing Facet

universe r u u'

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} (B : TameFrame A)

local notation "Γ" => Gal(SeparableClosure F/F)

theorem operatorOf_realizedBy (σ : Γ) : (B.operatorOf σ).RealizedBy B σ :=
  ⟨σ.restrictNormal B.tameField, B.operatorOf_realizes σ,
    fun x => (AlgEquiv.restrictNormal_commutes σ B.tameField x).symm⟩

theorem operatorOf_eq {τ : TameOperator k} {σ : Γ} (h : τ.RealizedBy B σ) :
    B.operatorOf σ = τ := by
  obtain ⟨s, hs, he⟩ := h
  have es : s = σ.restrictNormal B.tameField := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (he x).symm.trans (AlgEquiv.restrictNormal_commutes σ B.tameField x).symm
  subst s
  exact (B.existsUnique_operator _).unique (B.operatorOf_realizes σ) hs

theorem operatorOf_surjective : Function.Surjective B.operatorOf := by
  intro τ
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
  exact ⟨σ, B.operatorOf_eq hσ⟩

private theorem component_lc (e : TameIndex (ringChar k)) :
    IsLocallyConstant (fun σ : Γ => (B.operatorOf σ).zeta.component e) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := (stabilizer_isOpen_of_isIntegral (K := F) (B.root e)).preimage
    (show Continuous (fun τ : Γ => σ⁻¹ * τ) from continuous_const.mul continuous_id)
  have hs : σ ∈ (fun τ : Γ => σ⁻¹ * τ) ⁻¹' (MulAction.stabilizer Γ (B.root e) : Set Γ) := by simp
  filter_upwards [ho.mem_nhds hs] with τ ht
  have he : τ (B.root e) = σ (B.root e) := σ.symm_apply_eq.mp ht
  have he' : B.rootRatio τ e = B.rootRatio σ e := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (· / B.root e) he
  change B.residue (IsLocalRing.residue _ (B.rootRatio τ e)) = B.residue (IsLocalRing.residue _ (B.rootRatio σ e))
  rw [he']

private def composeOperators (s t : TameOperator k) : TameOperator k where
  gamma := s.gamma * t.gamma
  zeta := mkTameRoots (fun e => s.gamma (t.zeta.component e) * s.zeta.component e)
    (fun e => by rw [mul_pow, ← map_pow, tameRoots_component_pow, tameRoots_component_pow,
      map_one, one_mul])
    (fun e m h => by rw [mul_pow, ← map_pow, tameRoots_component_pow_div _ h,
      tameRoots_component_pow_div _ h])

private theorem operatorOf_mul (σ τ : Γ) :
    B.operatorOf (σ * τ) = composeOperators (B.operatorOf σ) (B.operatorOf τ) :=
  B.operatorOf_eq (TransportGeneration.realizedBy_mul (B.operatorOf_realizedBy σ)
    (B.operatorOf_realizedBy τ) rfl (fun _ => rfl))

variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} (B' : TameFrame A')

local notation "Γ'" => Gal(SeparableClosure L/L)

theorem operatorOf_mul_eq {σ τ : Γ} {σ' τ' : Γ'}
    (h : B.operatorOf σ = B'.operatorOf σ') (h' : B.operatorOf τ = B'.operatorOf τ') :
    B.operatorOf (σ * τ) = B'.operatorOf (σ' * τ') := by
  rw [B.operatorOf_mul, B'.operatorOf_mul, h, h']

/-- Equality of the residue action and equality of every root ratio are closed conditions. -/
theorem isClosed_operatorOf_eq :
    IsClosed {p : Γ × Γ' | B.operatorOf p.1 = B'.operatorOf p.2} := by
  have he : {p : Γ × Γ' | B.operatorOf p.1 = B'.operatorOf p.2} =
      {p : Γ × Γ' | B.residueAction p.1 = B'.residueAction p.2} ∩
      ⋂ e, {p : Γ × Γ' | (B.operatorOf p.1).zeta.component e =
        (B'.operatorOf p.2).zeta.component e} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨congrArg TameOperator.gamma h,
      fun e => congrArg (fun t : TameOperator k => t.zeta.component e) h⟩,
      fun h => TameOperator.ext h.1 (tameRoots_ext h.2)⟩
  rw [he]
  refine (isClosed_eq (B.residueAction_continuous.comp continuous_fst)
    (B'.residueAction_continuous.comp continuous_snd)).inter (isClosed_iInter fun e => ?_)
  have hf : IsLocallyConstant (fun p : Γ × Γ' => (B.operatorOf p.1).zeta.component e) :=
    (B.component_lc e).comp_continuous continuous_fst
  have hg : IsLocallyConstant (fun p : Γ × Γ' => (B'.operatorOf p.2).zeta.component e) :=
    (B'.component_lc e).comp_continuous continuous_snd
  simpa only [eq_iff_iff, iff_true] using (hf.comp₂ hg Eq).isClosed_fiber True

/-- Local constancy descends along the correspondence, without choosing a
continuous section of either projection. -/
theorem locallyConstant_of_operatorOf_eq {X : Type*} {f : Γ → X} {g : Γ' → X}
    (hf : IsLocallyConstant f)
    (h : ∀ (σ : Γ) (σ' : Γ'), B.operatorOf σ = B'.operatorOf σ' → f σ = g σ') :
    IsLocallyConstant g := by
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro x
  let S := {p : Γ × Γ' | B.operatorOf p.1 = B'.operatorOf p.2} ∩
    (Prod.fst ⁻¹' {σ | f σ = x}ᶜ)
  have hs : IsClosed S := (B.isClosed_operatorOf_eq B').inter
    ((hf.isOpen_fiber x).isClosed_compl.preimage continuous_fst)
  have he : {σ' | g σ' = x}ᶜ = Prod.snd '' S := by
    ext σ'
    constructor
    · intro hne
      obtain ⟨σ, hσ⟩ := B.operatorOf_surjective (B'.operatorOf σ')
      exact ⟨(σ, σ'), ⟨hσ, fun heq => hne ((h σ σ' hσ).symm.trans heq)⟩, rfl⟩
    · rintro ⟨⟨σ, τ⟩, ⟨hστ, hne⟩, rfl⟩ heq
      exact hne ((h σ τ hστ).trans heq)
  apply isClosed_compl_iff.mp
  change IsClosed {σ' | g σ' = x}ᶜ
  rw [he]
  exact isClosedMap_snd_of_compactSpace S hs

end Langlands.Endoscopy.Weighted.TameFrame
