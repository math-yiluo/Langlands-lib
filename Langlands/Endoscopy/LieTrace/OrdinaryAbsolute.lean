import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof
import Langlands.Endoscopy.TransferFactor.InvariantUniquenessProof
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois

/-! # Separating the quasi-split relative Lie transfer factor -/

noncomputable section

namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality Data Parameter Generic TransferFactor LieKernel HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y y' : Space H} {x x' : Space G}
  {d : C.Diagram y x} {d' : C.Diagram y' x'}

/-- A single diagram contributes the splitting term divided by the pairing
of the lift cocycle with the restriction of the dual element. -/
def Diagram.AbsoluteValue (d : C.Diagram y x) (v : ℂˣ) : Prop :=
  ∃ (c : FactorChoice d) (t : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
      (affinePoints d.choice.scTorus.toGrp (CommAlgCat.of F K)))
    (ht : IsLocallyConstant t.val) (κ : fixedDual (torusAction F K d.choice.scTorus)) (w : ℂˣ),
    (∀ σ, scTorusPoints F K d.choice (t.val σ) = d.lift * (σ • d.lift)⁻¹) ∧
    κ.val = scRestriction F K d.choice c.sT ∧
    HasTorusValue F K d.choice.scTorus κ (lcClass t ht) w ∧ v = c.I / w

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem lift_cocycle
    (t : (K ≃ₐ[F] K) → affinePoints d.choice.scTorus.toGrp (CommAlgCat.of F K))
    (ht : ∀ σ, scTorusPoints F K d.choice (t σ) = d.lift * (σ • d.lift)⁻¹) :
    ∃ z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
        (affinePoints d.choice.scTorus.toGrp (CommAlgCat.of F K)),
      z.val = t ∧ IsLocallyConstant z.val := by
  have hl : IsLocallyConstant t := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    have h := InnerFormGalois.isLocallyConstant_smul (F := F) (K := K) (G := C.sc.cover) d.lift
    refine ((IsLocallyConstant.iff_eventually_eq _).mp h σ).mono fun τ hτ => ?_
    apply scTorusPoints_injective F K d.choice
    rw [ht, ht, show τ • d.lift = σ • d.lift from hτ]
  refine ⟨⟨t, ?_⟩, rfl, hl⟩
  intro σ τ
  apply scTorusPoints_injective F K d.choice
  rw [map_mul, scTorusPoints_smul, ht, ht, ht]
  simp only [smul_mul', smul_inv', mul_smul]
  group

section Quotient

variable {T T' U : CommGroupScheme (Spec (CommRingCat.of F))}
  (l : T ⟶ U) (r : T' ⟶ U)
  (t : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
  (t' : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T'.toGrp (CommAlgCat.of F K)))
  (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp (CommAlgCat.of F K)))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K] in
private theorem quotient_class (ht : IsLocallyConstant t.val) (ht' : IsLocallyConstant t'.val)
    (hz : IsLocallyConstant z.val)
    (he : ∀ σ, z.val σ =
      (affinePointsTarget _ (CommGroupScheme.groupHom l) (CommAlgCat.of F K) (t.val σ))⁻¹ *
        affinePointsTarget _ (CommGroupScheme.groupHom r) (CommAlgCat.of F K) (t'.val σ)) :
    lcClass z hz = (torusH1Map F K l (lcClass t ht))⁻¹ * torusH1Map F K r (lcClass t' ht') := by
  have h : z = mulCocycle (invCocycle (mapCocycle _ (affinePointsTarget_smul l) t))
      (mapCocycle _ (affinePointsTarget_smul r) t') := Subtype.ext (funext he)
  subst z
  rfl

end Quotient

/-- For a trivial twisting cochain, the two lifts contribute separately.
The inverse in the left inclusion of the relative cocycle fixes the sign. -/
theorem RelativeValue.absolute {v : ℂ} (h : RelativeValue d d' v) (hu : ∀ σ, C.u σ = 1) :
    ∃ a b : ℂˣ, d.AbsoluteValue a ∧ d'.AbsoluteValue b ∧ v = (↑(a / b) : ℂ) := by
  obtain ⟨c, c', U, l, r, z, hz, κ, w, hU, ⟨f, g, hfg⟩, hs, hw, rfl⟩ := h
  have hf : ∀ σ, scTorusPoints F K d.choice (f σ) = d.lift * (σ • d.lift)⁻¹ := by
    intro σ
    rw [(hfg σ).1, hu, mul_one]
  have hg : ∀ σ, scTorusPoints F K d'.choice (g σ) = d'.lift * (σ • d'.lift)⁻¹ := by
    intro σ
    rw [(hfg σ).2.1, hu, mul_one]
  obtain ⟨t, rfl, ht⟩ := lift_cocycle (d := d) f hf
  obtain ⟨t', rfl, ht'⟩ := lift_cocycle (d := d') g hg
  have he := quotient_class l r t t' z ht ht' hz fun σ => (hfg σ).2.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hl, hr, -⟩ := hs
  obtain ⟨-, -, -, -, k, -, -, hk, -⟩ := c.splitting
  obtain ⟨-, -, -, -, k', -, -, hk', -⟩ := c'.splitting
  have hkl : IsDualPullback F K l k κ := by
    intro ν
    rw [hk, hl]
    rfl
  have hkr : IsDualPullback F K r k' κ := by
    intro ν
    rw [hk', hr]
    rfl
  obtain ⟨a, ha, -⟩ := existsUnique_hasTorusValue F K _ d.choice.scPreimage_isTorus k (lcClass t ht)
  obtain ⟨b, hb, -⟩ := existsUnique_hasTorusValue F K _ d'.choice.scPreimage_isTorus k' (lcClass t' ht')
  obtain ⟨χ, hχ⟩ := exists_hom_hasTorusValue_iff U hU.isTorus κ
  have h₁ := (hχ _ _).mp (hasTorusValue_torusH1Map d.choice.scPreimage_isTorus hU.isTorus l hkl ha)
  have h₂ := (hχ _ _).mp (hasTorusValue_torusH1Map d'.choice.scPreimage_isTorus hU.isTorus r hkr hb)
  have hw' := (hχ _ _).mp hw
  rw [he, map_mul, map_inv, h₁, h₂] at hw'
  refine ⟨c.I / a, c'.I / b, ⟨c, t, ht, k, a, hf, hk, ha, rfl⟩,
    ⟨c', t', ht', k', b, hg, hk', hb, rfl⟩, ?_⟩
  rw [← hw']
  apply congrArg (fun u : ℂˣ => (u : ℂ))
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ac_rfl

end Langlands.Endoscopy.LieTrace.OrdinaryContext

namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted.RationalLie LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {D : OrdinaryData G H}
  {y y₀ : Space H} {x x₀ : Space G}

/-- A common change of splitting scalar cancels against the absolute
value at one normalized pair. -/
theorem OrdinaryGeometry.eq_of_absolute (h : OrdinaryGeometry C D) (hu : ∀ σ, C.u σ = 1)
    (hi : D.image y x) (hi₀ : D.image y₀ x₀) (hn : D.Δ y₀ x₀ = 1)
    (q : ℂˣ) (w : ℂ)
    (h₀ : ∀ (d : C.Diagram y₀ x₀) (a : ℂˣ), d.AbsoluteValue a → a = q)
    (hw : ∀ (d : C.Diagram y x) (a : ℂˣ), d.AbsoluteValue a → (a : ℂ) = w * q) :
    D.Δ y x = w := by
  obtain ⟨d, d₀, hrel⟩ := h.2.2 y x y₀ x₀ hi hi₀
  obtain ⟨a, b, ha, hb, he⟩ := hrel.absolute hu
  rw [hn, div_one, h₀ d₀ b hb, Units.val_div_eq_div_val, hw d a ha,
    mul_div_cancel_right₀ _ q.ne_zero] at he
  exact he

end Langlands.Endoscopy.LieTrace
