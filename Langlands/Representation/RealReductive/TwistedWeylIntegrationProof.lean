import Langlands.Representation.RealReductive.TwistedWeylCanonical
import Langlands.Representation.RealReductive.TwistedWeylIntegrationStatement

/-! # The Weyl integration formula for a Hermitian involution -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set _root_.Topology
open TwistedWeyl
open scoped Matrix.Norms.L2Operator

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

namespace TwistedWeyl

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "κ" => compactInvolution n
local notation "Reg" => ClozelRealPlace.IsRegular

private theorem isMulRightInvariant_of_lift {P : Subgroup G}
    {hP : ∀ g ∈ P, (κ).inverseUnits g ∈ P} {W : Submodule ℝ A}
    (hW : IsExpLieAlgebra P W) (hstar : ∀ X ∈ W, star X ∈ W)
    [MeasurableSpace ↥P] [BorelSpace ↥P] (μ : Measure P) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  let E := liftToExtension P hP
  let h := isExpLieAlgebra_liftToExtension (hP := hP) hW
  let : LocallyCompactSpace P := hW.locallyCompactSpace
  let : SecondCountableTopology P := secondCountableTopology_subgroup P
  let : LocallyCompactSpace E := h.locallyCompactSpace
  let : SecondCountableTopology E := secondCountableTopology_subgroup (liftToExtension P hP)
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μE : Measure E := haar
  let : μE.IsMulRightInvariant := isMulRightInvariant_extension h μE hstar
  let e := evenIn P hP
  let he := isOpenEmbedding_evenIn P hP
  let μP := μE.comap e
  let : μP.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) μE he
  let : μP.IsMulRightInvariant := IsMulRightInvariant.comap μE he.measurableEmbedding
  rw [isMulLeftInvariant_eq_smul μ μP]
  infer_instance

private theorem translate_conjugacy_iff (P : Subgroup G) (σ : AlgebraInvolution ℝ A)
    {J : M} (hσ : ∀ X : A, σ X () = J * star (X ()) * J)
    {j : G} (hj : matrixOf j = J) (hjj : j * j = 1) (u v : G) :
    IsTwistedConjugate P σ.inverseUnits u v ↔
      IsTwistedConjugate P (κ).inverseUnits (u * j) (v * j) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [compactInverseUnits_apply, twistedConj_mul_hermitian_twist_unit σ hσ hj hjj]
  · rintro ⟨x, hx, he⟩
    refine ⟨x, hx, mul_right_cancel (b := j) ?_⟩
    rwa [twistedConj_mul_hermitian_twist_unit σ hσ hj hjj, ← compactInverseUnits_apply]

set_option maxHeartbeats 600000 in
private theorem hermitianTwistedWeylFormula
    {P : Subgroup G} (hP : ∀ g ∈ P, (κ).inverseUnits g ∈ P) (hKP : K ≤ P)
    {W : Submodule ℝ A} (hW : IsExpLieAlgebra P W) (hstar : ∀ X ∈ W, star X ∈ W)
    (σ : AlgebraInvolution ℝ A) {J : M} (hσ : ∀ X : A, σ X () = J * star (X ()) * J)
    {j : G} (hj : matrixOf j = J) (hjK : j ∈ K) (hjs : star j = j) (hjj : j * j = 1)
    {δ a : G} (haδ : δ * j = a) (ha : a ∈ K) (hr : Reg (a * a))
    (hWT : squareTorusLie a ≤ W)
    [MeasurableSpace ↥P] [BorelSpace ↥P] (μ : Measure P) [μ.IsHaarMeasure]
    [MeasurableSpace ↥(squareTorus a)] [BorelSpace ↥(squareTorus a)]
    (dt : Measure (squareTorus a)) [dt.IsHaarMeasure]
    (B : squareTorus a → W →ₗ[ℝ] W)
    (hB : ∀ (t : squareTorus a) (X : W), (B t X : A) = (X : A) + σ.twistLinear (t.val * δ) X)
    (f : G → ℂ) (hf : Continuous (fun x : P => f x.val))
    (hfc : HasCompactSupport (fun x : P => f x.val))
    (hs : ∀ g : P, f g.val ≠ 0 → ∃ t : squareTorus a, Reg (σ.twistedNorm (t.val * δ)) ∧
      IsTwistedConjugate P σ.inverseUnits (t.val * δ) g.val) :
    (dt univ).toReal • (∫ g : P, f g.val ∂μ) =
      ∫ t : squareTorus a, (|(B t).charpoly.coeff (Module.finrank ℝ (squareTorusLie a))| /
        (Nat.card {s : squareTorus a // IsTwistedConjugate P σ.inverseUnits (s.val * δ) (t.val * δ)} : ℝ)) •
        (∫ x : P, f (x.val⁻¹ * (t.val * δ) * σ.inverseUnits x.val) ∂μ) ∂dt := by
  let T := squareTorus a
  let hTP : T ≤ P := fun _ h => hKP (mem_squareTorus.mp h).1
  let h := isExpLieAlgebra_liftToExtension (hP := hP) hW
  let ta : T := ⟨a, self_mem_squareTorus ha⟩
  let jp : P := ⟨j, hKP hjK⟩
  let e := Homeomorph.mulRight jp⁻¹
  let F : P → ℂ := (fun x : P => f x.val) ∘ e
  let : μ.IsMulRightInvariant := isMulRightInvariant_of_lift (hP := hP) hW hstar μ
  let : dt.IsMulRightInvariant := isMulRightInvariant_abelian dt fun s t =>
    Subtype.ext (squareTorus_commute hr s.2 t.2).eq
  have hParam (t : T) : (t.val * δ) * j = (t * ta).val := by
    rw [mul_assoc, haδ]
    rfl
  have hReg (t : T) (ht : Reg (σ.twistedNorm (t.val * δ))) : Reg ((t * ta).val * (t * ta).val) := by
    rwa [twistedNorm_eq_compact σ hσ hj hjs hjj, hParam,
      compactTwistedNorm_eq_sq (mem_squareTorus.mp (t * ta).2).1] at ht
  have hConj (t : T) (v : G) : IsTwistedConjugate P σ.inverseUnits (t.val * δ) v ↔
      IsTwistedConjugate P (κ).inverseUnits (t * ta).val (v * j) := by
    rw [← hParam]
    exact translate_conjugacy_iff P σ hσ hj hjj _ _
  have hS (g : P) (hg : F g ≠ 0) : ∃ t : T, Reg (t.val * t.val) ∧
      IsTwistedConjugate P (κ).inverseUnits t.val g.val := by
    obtain ⟨t, ht, hc⟩ := hs (e g) hg
    have he := (hConj t (e g).val).mp hc
    change IsTwistedConjugate P (κ).inverseUnits (t * ta).val ((g.val * j⁻¹) * j) at he
    rw [inv_mul_cancel_right] at he
    exact ⟨t * ta, hReg t ht, he⟩
  have hCard (t : T) :
      Nat.card {s : T // IsTwistedConjugate P σ.inverseUnits (s.val * δ) (t.val * δ)} =
      Nat.card {s : T // IsTwistedConjugate P (κ).inverseUnits s.val (t * ta).val} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulRight ta) fun s => ?_)
    change IsTwistedConjugate P σ.inverseUnits (s.val * δ) (t.val * δ) ↔
      IsTwistedConjugate P (κ).inverseUnits (s * ta).val (t * ta).val
    simpa only [hParam] using hConj s (t.val * δ)
  have hOp (t : T) : translatedOperator h (⟨(t * ta).val, hTP (t * ta).2⟩ : P) = B t := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    rw [translatedOperator_apply, hB, twistLinear_eq_compact σ hσ hj hjj, hParam]
  have hF (t : T) (x : P) : F (orbitP (hP := hP) hTP (t * ta) x) =
      f (x.val⁻¹ * (t.val * δ) * σ.inverseUnits x.val) := by
    change f ((x.val⁻¹ * (t * ta).val * (κ).inverseUnits x.val) * j⁻¹) = _
    rw [← hParam, compactInverseUnits_apply, ← twistedConj_mul_hermitian_twist_unit σ hσ hj hjj,
      mul_inv_cancel_right]
  let I : T → ℂ := fun t =>
    (|(translatedOperator h (⟨t.val, hTP t.2⟩ : P)).charpoly.coeff (Module.finrank ℝ (squareTorusLie a))| /
      (Nat.card {s : T // IsTwistedConjugate P (κ).inverseUnits s.val t.val} : ℝ)) •
      (∫ x, F (orbitP (hP := hP) hTP t x) ∂μ)
  have hi : (dt univ).toReal • (∫ g, F g ∂μ) = ∫ t, I t ∂dt :=
    canonicalTwistedWeylFormula (hP := hP) hTP hKP ha hr hW hWT hstar μ dt F
      (hf.comp e.continuous) (hfc.comp_homeomorph e) hS
  have hi' : (∫ g, F g ∂μ) = ∫ g : P, f g.val ∂μ :=
    integral_mul_right_eq_self (fun g : P => f g.val) jp⁻¹
  rw [← hi', hi, ← integral_mul_right_eq_self (μ := dt) I ta]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    simp only [I, hOp t, ← hCard t, hF t]
    rfl

end TwistedWeyl

set_option maxHeartbeats 600000 in
/-- The twisted Weyl formula on the complex general linear group and its compact unitary
subgroup, in the coordinates of the original Hermitian involution. -/
theorem twistedWeylIntegration (n : ℕ) : TwistedWeylIntegrationStatement n := by
  intro σ J hJ hσ δ hδ hδreg
  let G := ComplexGroup n
  let A := MatrixAlgebra n
  let K := (compactInvolution n).unitary
  obtain ⟨j, hj, hjs, hjj⟩ := exists_hermitian_twist_unit σ J hJ hσ
  have hjK : j ∈ K := (mem_compactUnitary_iff_star j).mpr
    (hjs.trans (eq_inv_of_mul_eq_one_left hjj))
  let a := δ * j
  have ha : a ∈ K := K.mul_mem hδ hjK
  have hr : ClozelRealPlace.IsRegular (a * a) := by
    rw [twistedNorm_eq_compact σ hσ hj hjs hjj, compactTwistedNorm_eq_sq ha] at hδreg
    exact hδreg
  have hT : twistedCentralizer σ.inverseUnits δ = squareTorus a :=
    (twistedCentralizer_eq_compact σ hσ hj hjj δ).trans (compactTwistedCentralizer_eq ha hr)
  have hLie : twistedCentralizerLie σ δ = squareTorusLie a := by
    unfold twistedCentralizerLie squareTorusLie
    rw [twistLinear_eq_compact σ hσ hj hjj]
    rfl
  rw [hT, hLie]
  intro dt hdt
  let : dt.IsHaarMeasure := hdt
  constructor
  · intro μ hμ f hf hfc hs
    let : μ.IsHaarMeasure := hμ
    let P : Subgroup G := ⊤
    let W : Submodule ℝ A := ⊤
    let e : P ≃ₜ* G :=
      { Subgroup.topEquiv with
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    let μP : Measure P := μ.map e.symm.toHomeomorph
    let : μP.IsHaarMeasure := e.symm.isHaarMeasure_map μ
    have hMap (g : G → ℂ) : (∫ x : P, g x.val ∂μP) = ∫ x, g x ∂μ := by
      exact e.symm.toHomeomorph.measurableEmbedding.integral_map (fun x : P => g x.val)
    let eW : W ≃ₗ[ℝ] A := Submodule.topEquiv
    let B (t : squareTorus a) : W →ₗ[ℝ] W :=
      eW.symm.conj (LinearMap.id + σ.twistLinear (t.val * δ))
    have hB (t : squareTorus a) (X : W) :
        (B t X : A) = (X : A) + σ.twistLinear (t.val * δ) X := rfl
    have hChar (t : squareTorus a) : (B t).charpoly =
        (LinearMap.id + σ.twistLinear (t.val * δ)).charpoly := eW.symm.charpoly_conj _
    have hS (g : P) (hg : f g.val ≠ 0) : ∃ t : squareTorus a,
        ClozelRealPlace.IsRegular (σ.twistedNorm (t.val * δ)) ∧
        IsTwistedConjugate P σ.inverseUnits (t.val * δ) g.val :=
      hs (subset_tsupport f hg)
    have hi := hermitianTwistedWeylFormula (P := P) (W := W) (fun _ _ => Subgroup.mem_top _)
      le_top isExpLieAlgebra_top (fun _ _ => Submodule.mem_top) σ hσ hj hjK hjs hjj
      (a := a) (δ := δ) rfl ha hr le_top μP dt B hB f (hf.comp e.continuous)
      (hfc.comp_homeomorph e.toHomeomorph) hS
    have hOrb (t : squareTorus a) : (∫ x : P, f (x.val⁻¹ * (t.val * δ) * σ.inverseUnits x.val) ∂μP) =
        ∫ x : G, f (x⁻¹ * (t.val * δ) * σ.inverseUnits x) ∂μ :=
      hMap (fun x => f (x⁻¹ * (t.val * δ) * σ.inverseUnits x))
    rw [hMap f] at hi
    simp only [Complex.real_smul] at hi
    refine hi.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    dsimp only
    rw [hChar t, hOrb t]
  · intro μ hμ B hB f hf hs
    let : μ.IsHaarMeasure := hμ
    let : CompactSpace K := isCompact_iff_compactSpace.mp compactUnitary_isCompact
    have hStar (X : A) (hX : X ∈ compactLie n) : star X ∈ compactLie n := by
      rw [mem_compactLie] at hX ⊢
      rw [star_star, hX, neg_neg]
    have hWT : squareTorusLie a ≤ compactLie n := fun X hX =>
      (mem_compactLie X).mpr ((mem_compactTwistedCentralizerLie_iff ha hr X).mp hX).1
    have hStable (g : G) (hg : g ∈ K) : (compactInvolution n).inverseUnits g ∈ K := by
      rwa [compactInverseUnits_eq_self_of_mem_compact hg]
    have hi := hermitianTwistedWeylFormula hStable le_rfl (isExpLieAlgebra_compact n)
      hStar σ hσ hj hjK hjs hjj (a := a) (δ := δ) rfl ha hr hWT μ dt B hB f hf
      (HasCompactSupport.of_compactSpace _) (fun g hg => hs (subset_tsupport _ hg))
    simpa only [Complex.real_smul] using hi

end Langlands.RealReductive
