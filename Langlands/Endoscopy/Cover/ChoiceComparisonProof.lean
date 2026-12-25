import Langlands.Endoscopy.Cover.ChoiceComparison

/-! # Proof of the comparison at a single quasi-split choice -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor Langlands.GroupTheory
open scoped Classical

namespace Langlands.Endoscopy.Cover

universe u v w t r

section
variable {B : Type u} {A : Type v} {E : Type w} [Group B] [Group A] [Group E]
  (C : GroupExtension A E B) (χ : A →* ℂˣ) (e : E) (d : ℂ)

private theorem fibre_shift (a : A) :
    fibreFactor C χ e d (C.inl a * e) = (((χ a)⁻¹ : ℂˣ) : ℂ) * d := by
  rw [fibreFactor, ite_eq_left (by rw [map_mul, C.rightHom_inl, one_mul]),
    mul_inv_cancel_right, Function.leftInverse_invFun C.inl_injective a]

private theorem fibre_lift (y : E) (hy : C.rightHom y = C.rightHom e) :
    ∃ a, y = C.inl a * e := by
  have h : y / e ∈ C.inl.range := by
    rw [C.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_div, hy, div_self']
  obtain ⟨a, ha⟩ := h
  exact ⟨a, div_eq_iff_eq_mul.mp ha.symm⟩

private theorem fibre_anti : fibreFactor C χ e d ∈ antiGenuineSpace C χ := by
  intro a y
  change fibreFactor C χ e d (C.inl a * y) = (((χ a)⁻¹ : ℂˣ) : ℂ) * fibreFactor C χ e d y
  by_cases hy : C.rightHom y = C.rightHom e
  · obtain ⟨b, rfl⟩ := fibre_lift C e y hy
    rw [← mul_assoc, ← map_mul, fibre_shift, fibre_shift, map_mul, mul_inv, Units.val_mul,
      mul_assoc]
  · simp only [fibreFactor, map_mul, C.rightHom_inl, one_mul, ite_eq_right hy, mul_zero]

private theorem fibre_product (μ : ExtensionCharacter C χ) (y : E)
    (hy : C.rightHom y = C.rightHom e) :
    fibreFactor C χ e d y * (μ.val y : ℂ) = d * (μ.val e : ℂ) := by
  obtain ⟨a, rfl⟩ := fibre_lift C e y hy
  rw [fibre_shift, map_mul, μ.property, Units.val_mul, mul_mul_mul_comm,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

end

private theorem evaluate_choice (heval : WeilEvaluationStatement.{u,u,u})
    {W M B : Type u} [Group W] [TopologicalSpace W] [AddCommGroup M] [Group B]
    (γ : B) (a r r₁ k : W → DualPoints M) (vχ v₃ : ℂˣ) (d Δ R : ℂ)
    (hk : k = r * a * r₁) (hΔ : Δ = d * (vχ : ℂ) * (v₃ : ℂ)) :
    ChoiceEvaluation.{u,v,w,t,r} γ a r r₁ k vχ v₃ d Δ R (Δ * R) := by
  intro Γ _ _ ρ q S _ _ L hL hd p z ha hv tr tx η hr hη
  obtain ⟨ord, unique, prod⟩ := (heval ρ q L hL hd).2 p
  have hz : HasWeilValue p 1 a v₃ := by
    rw [← funext ha, ← hv]
    exact ord z
  have hkval : HasWeilValue p (tr / tx) k (vχ * v₃ / η) := by
    have hm := (prod _ _ _ _ _ _ hr hz).1
    rw [mul_one] at hm
    have hq := (prod _ _ _ _ _ _ hm hη).2
    have hdiv : r * a / r₁⁻¹ = k := (div_inv_eq_mul (r * a) r₁).trans hk.symm
    rw [hdiv] at hq
    exact hq
  refine ⟨⟨_, hkval, fun _ h => unique _ _ _ _ h hkval⟩, ?_⟩
  intro I hI dx
  have he : vχ * v₃ = I * η := div_eq_iff_eq_mul.mp (unique _ _ _ _ hkval hI)
  have hf : Δ = dx * (η : ℂ) := by
    rw [hΔ, mul_assoc, ← Units.val_mul, he, Units.val_mul, ← mul_assoc]
  refine ⟨he, hf, congrArg (· * R) hf, ?_⟩
  intro A E Z Y _ _ _ _ C P χ μ ν p₀ hp hμ μ₁ lam Δx
  refine ⟨⟨?_, ?_⟩, fibre_anti C χ p₀.val.1 dx, ?_⟩
  · intro a
    change μ.val (C.inl a) * ν 1 = χ a
    rw [μ.property, map_one, mul_one]
  · intro b
    change μ.val 1 * ν (P.inl b) = ((ν (P.inl b))⁻¹)⁻¹
    rw [map_one, one_mul, inv_inv]
  · intro y hy
    have hvy : Δ * (ν y.val.2 : ℂ) = Δx y.val.1 * (μ₁ y : ℂ) := by
      change _ = fibreFactor C χ p₀.val.1 dx y.val.1 * (↑(μ.val y.val.1 * ν y.val.2) : ℂ)
      rw [Units.val_mul, ← mul_assoc, fibre_product C χ _ _ μ _ (hy.trans hp.symm), hμ, hf]
    refine ⟨hvy, ?_, ?_⟩
    · rw [mul_right_comm Δ, hvy]
    · intro b
      change _ = (↑(((ν (P.inl b))⁻¹)⁻¹) : ℂ) * _
      rw [map_mul, Units.val_mul, inv_inv, mul_left_comm]

open scoped CategoryTheory.MonObj

/-- The comparison on the fibre for every compatible realization of the LS witnesses. -/
theorem choiceComparison : ChoiceComparisonStatement.{u,v,w,t,r} := by
  intro hroots hmat heval F K _ _ _ _ _ _ _ W _ _ L aL D D' q G H _ _ _ _ a₀ _ _
    dsc dG dH ℓ pair art jH s₀ sH vF γH γG c hinv hc hG hH hmH hi hs hsH
    ρ τ S γT j d Δ hreg
  have roots := hroots F K G H c.torus c.torusH c.inclusion c.inclusionH (asIso c.embedding)
    hG hH c.isMaximal hmH hs hsH c.point c.aData c.chi hc.aDatum hc.chiDatum hreg
  have val := isDeltaIIITwoValue_deltaIIITwo D' c.rootDatum c.base c.rootDatumH c.baseH
    ρ τ q (pair c.torus) (Abelianization.of c.image) c.weilChi j c.rootHom c.rootHomH s₀ sH
    hc.deltaIIITwo
  obtain ⟨a', ⟨splitG, splitH, cG', cH', g', h', eq'⟩, he⟩ := val.2.2.2.2
  refine ⟨hc.sT.trans hinv.2, roots.1, ⟨a', cG', cH', g', h', eq', congrArg Units.val he⟩, ?_⟩
  intro a cG cH hcg hch hrel v₃ Δa Gcoord Hcoord
  obtain ⟨hg, hh, hcoords⟩ := hmat D' c.rootDatum c.base c.rootDatumH c.baseH ρ τ q c.weilChi j
    c.rootHom c.rootHomH s₀ sH cG cH a splitG splitH hcg hch hrel
  refine ⟨hg, hh, ?_⟩
  intro rG mG rH mH hg' hh' x hx hdiff r₁ sX hX hcomm k
  have hk : k = rG / rH * a * r₁ := by
    have heq : (fun w => mH w * sX w) = fun w => j (r₁ w) * (mH w * sH w) := by
      funext w
      rw [← hX, ← mul_assoc, hcomm, mul_assoc]
    unfold k
    rw [heq]
    exact (hcoords rG mG rH mH hg' hh' r₁).2.1
  refine ⟨hk, ?_⟩
  intro eval
  have hII : choiceDeltaII c = (tupleChi ρ S c.chi x : ℂ) := roots.2.2.1 x hx hdiff
  have hΔ : Δa = d * (tupleChi ρ S c.chi x : ℂ) * (v₃ : ℂ) := by
    unfold Δa d
    rw [hII, mul_right_comm (choiceDeltaI a₀ dsc c)]
  have h : eval Δa (choiceDeltaIV vF c) (Δa * choiceDeltaIV vF c) :=
    evaluate_choice.{u,v,w,t,r} heval γH a (rG / rH) r₁ k (tupleChi ρ S c.chi x)
      v₃ d Δa (choiceDeltaIV vF c) hk hΔ
  refine ⟨h, ?_⟩
  intro hv
  change eval Δ (choiceDeltaIV vF c) (Δ * choiceDeltaIV vF c)
  have hd : Δ = Δa := by unfold Δ Δa; rw [hv]
  rw [hd]
  exact @h

end Langlands.Endoscopy.Cover
