import Langlands.Endoscopy.Cover.TwistedSections
import Langlands.Endoscopy.Cover.CanonicalEmbeddingConstruction
import Langlands.Endoscopy.Cover.LGroupProof

/-! # Computing the relative section from the two χ-twists -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor LocalDuality Data Generic Parameter

universe u v w

section
variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {ρ : Representation ℤ Γ M} {t tG tH : TwoCocycle ρ}
  {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}

private theorem comparisonCochain (ht : t = tG / tH) (rG : ParameterCochain tG q)
    (rH : ParameterCochain tH q) (a : ordinaryCocycles ρ q) :
    ∃ c : ParameterCochain t q, ∀ w, c.val w = rG.val w / rH.val w * a.val w := by
  subst t
  refine ⟨⟨rG.val / rH.val * a.val, ?_⟩, fun _ => rfl⟩
  intro w v
  have ha : a.val (w * v) = a.val w * (q w • a.val v) := a.property w v
  have h : lCocycle (tG / tH) (q w, q v) =
      lCocycle tG (q w, q v) / lCocycle tH (q w, q v) := rfl
  simp only [ContinuousMap.mul_apply, ContinuousMap.div_apply, rG.property, rH.property,
    ha, h, smul_mul', smul_div', mul_div_mul_comm]
  ac_rfl

private theorem ordinaryRatio (c r : ParameterCochain t q) :
    ∃ z : ordinaryCocycles ρ q, ∀ w, c.val w = r.val w * z.val w := by
  refine ⟨⟨c.val / r.val, ?_⟩, fun w => (mul_div_cancel _ _).symm⟩
  intro w v
  simp only [ContinuousMap.div_apply, c.property, r.property, mul_div_mul_right_eq_div,
    smul_div']
  exact mul_div_mul_comm _ _ _ _

end

section
variable {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {i : T.toGrp ⟶ G}
  {D : CoverDatum F K T ↥(rootFinset K i)} {C : D.TitsSystem}
  {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)}
  {art : Subgroup W → W → Kˣ} {L : MatrixLGroup W} {j : SplitDual F K T →* ComplexGL L.n}
  {p : D.Gauge} {f : weilPullback (C.cocycle p) q →ₜ* L.group}

private theorem untwistSection {χ : splitCharacters F K T → Kˣ → ℂˣ}
    {θ : GenuineCharacter D.inl} {A : D.WeilChoice q} {ξ : TorusLHom q L T}
    {c : W → ComplexGL L.n} (ht : IsChiTwist C q art L p f χ θ A ξ)
    (hm : HasWeilMatrix q L j ξ c) :
    ∃ r : ParameterCochain (C.cocycle p) q,
      (∀ w, r.val w = A.chiParameter art p (χ ∘ Subtype.val) w) ∧
      ∀ w, c w = j (AnalyticDual.character _ (r.val w)) * coveredSection f w := by
  obtain ⟨_, _, φ, hφ, _, e, he, hf⟩ := ht
  refine ⟨liftCoordinate _ _ φ, hφ, ?_⟩
  intro w
  have h := congrArg Prod.fst (hm (φ.val w).left⁻¹ w)
  rw [hf, he, inv_mul_cancel, map_inv, map_inv] at h
  exact (eq_mul_of_inv_mul_eq h.symm)

end

private theorem sectionRatio {A B : Type*} [CommGroup A] [Group B]
    (j : A →* B) (g h : B) (rG rH a : A)
    (he : j rH * h = j a * (j rG * g)) : h * g⁻¹ = j (rG / rH * a) := by
  have h' := congrArg (fun b => (j rH)⁻¹ * b) he
  rw [inv_mul_cancel_left] at h'
  rw [h', show rG / rH * a = rH⁻¹ * (a * rG) by rw [div_eq_mul_inv]; ac_rfl]
  simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel, mul_one]

/-- The cochain of the relative section and its quotient by any difference parameter. -/
theorem twistedSections : TwistedSectionsStatement := by
  intro hroot F K _ _ _ _ _ G H _ _ T iG iH DG DH S _ Q i l hi hl CG CH CQ p
    W _ _ q art L aL D hc I IH _ _ P b PH bH j x xH s₀ sH fG fH LH lawG lawH
    hfH hfQ σ ρ χ χQ hg hh hhχ hhc hqχ hqc a ha t k
  have hsplit := hroot F K T _ _ S DG DH Q i l hl
  have ht : t = CG.cocycle p / CH.cocycle (i.gauge p) := by
    apply (TwoCocycle.rep ρ).injective
    apply Subtype.ext
    change TwoCocycle.eval ρ (CQ.cocycle (l.gauge p)) =
      TwoCocycle.eval ρ (CG.cocycle p / CH.cocycle (i.gauge p))
    rw [map_div, CQ.eval, CG.eval, CH.eval]
    exact funext (hsplit.1 p)
  obtain ⟨hG, _, cG, cH, hcG, hcH, hrel⟩ := ha
  obtain ⟨θG, hθG, _⟩ := (lawG.2 χ hg).1
  obtain ⟨θH, hθH, _⟩ := (lawH.2 χ hh).1
  obtain ⟨A, ξG, htG, hmG⟩ := ((lawG.2 χ hg).2 θG hθG).2.2.1 cG hcG
  obtain ⟨B, ξH, htH, hmH⟩ := ((lawH.2 χ hh).2 θH hθH).2.2.1 cH hcH
  obtain ⟨rG, hrG, heG⟩ := untwistSection htG hmG
  obtain ⟨rH, hrH, heH⟩ := untwistSection htH hmH
  obtain ⟨c, hval⟩ := comparisonCochain ht rG rH a
  have ratio (w) : coveredSection fH w * (coveredSection fG w)⁻¹ =
      j (AnalyticDual.character ρ (c.val w)) := by
    rw [hval, map_mul, map_div]
    apply sectionRatio
    rw [← heG, ← heH, hrel]
  have hcoord (w) : AnalyticDual.character ρ (c.val w) = k w := by
    change _ = Function.invFun j (coveredSection fH w * (coveredSection fG w)⁻¹)
    rw [ratio, Function.leftInverse_invFun hG.injective]
  refine ⟨ht, ?_, c, ⟨hcoord, ?_⟩, ?_⟩
  · intro w
    rw [← hcoord, ← ratio, inv_mul_cancel_right]
  · intro C
    obtain ⟨φ, hφ⟩ := (hfQ.2.2 χQ hqχ hqc).1 CQ (l.gauge p) C
    let r : ParameterCochain t q := liftCoordinate _ _ φ
    have hr : ∀ w, r.val w = C.chiParameter art (l.gauge p) χQ w := hφ
    obtain ⟨z, hz⟩ := ordinaryRatio c r
    have heq : (χ ∘ Subtype.val) ∘ i.index = χ ∘ Subtype.val := by
      funext b
      exact congrArg χ (hi b)
    have hchoices := (hsplit.2.2 W q A).2.2 art (χ ∘ Subtype.val) p
    obtain ⟨d, hd⟩ := hchoices.2 hfH hfQ (heq.symm ▸ hhχ) (heq.symm ▸ hhc) hqχ hqc B C
    have hb : ∃ d : AnalyticDual ρ, ∀ w, z.val w = d * a.val w * (q w • d⁻¹) := by
      refine ⟨d, fun w => ?_⟩
      have hw : rG.val w / rH.val w = d * r.val w * (q w • d⁻¹) := by
        rw [hrG, hrH, hr, ← heq]
        exact hd w
      apply mul_left_cancel (a := r.val w)
      rw [← hz, hval, hw]
      ac_rfl
    exact ⟨r, z, hr, hz, hb, fun _M hM => ((hM.2.1 a z).2 hb).symm⟩
  · intro c' hc'
    apply Subtype.ext
    apply ContinuousMap.ext
    intro w
    exact (AnalyticDual.character ρ).injective ((hc'.1 w).trans (hcoord w).symm)

end Langlands.Endoscopy.Cover
