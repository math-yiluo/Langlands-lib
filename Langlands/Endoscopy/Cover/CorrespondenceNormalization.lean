import Langlands.Endoscopy.Cover.ParameterTorsor
import Langlands.Endoscopy.Cover.TitsSystemProof
import Langlands.Endoscopy.Cover.AdmissibleCharacterProof

/-! # Normalizations of the genuine character correspondence -/

noncomputable section
namespace Langlands.Endoscopy.Cover.CoverDatum

open _root_.AlgebraicGeometry Langlands.GroupScheme LocalDuality ParameterTorsor
open TransferFactor.ChiCochainCoboundary
open scoped Classical CategoryTheory.MonObj

universe u v w

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  {D : CoverDatum F K T R} {W : Type w} [Group W] [TopologicalSpace W]
  {q : W →ₜ* (K ≃ₐ[F] K)} {art : Subgroup W → W → Kˣ}
  {χ : R → Kˣ → ℂˣ}

private theorem square_isZeta (h : D.IsChi χ) : D.IsZeta (χ * χ) := by
  refine ⟨⟨fun a x hx y hy => ?_, fun s a x hx => ?_, fun a x hx => ?_⟩,
    fun a ha x hx => ?_⟩
  · simp only [Pi.mul_apply, h.map_mul a x hx y hy]
    ac_rfl
  · simp only [Pi.mul_apply, h.galois s a x hx]
  · simp only [Pi.mul_apply, h.neg a x hx, mul_inv]
  · simp only [Pi.mul_apply, h.quadratic a ha x hx]
    split <;> simp

private theorem square_parameter (A : D.WeilChoice q) (p : D.Gauge) (w : W) :
    A.product art (χ * χ) w = A.chiParameter art p χ w * A.chiParameter art p χ w := by
  have hs : D.gaugeChange p A.gauge (q w) * D.gaugeChange p A.gauge (q w) = 1 := by
    rw [D.gaugeChange_eq]
    exact (inv_eq_iff_mul_eq_one).mp (D.signProduct_inv _)
  rw [WeilChoice.chiParameter, mul_mul_mul_comm, hs, one_mul]
  simp only [WeilChoice.product, Pi.mul_apply, tensorPoint_mul_left, Finset.prod_mul_distrib, map_mul]

variable [TopologicalSpace F] [TopologicalSpace K]
  {L : ordinaryCocycles (torusAction F K T) q →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ)}
  {P : D.TitsSystem} {θ₀ : GenuineCharacter D.inl}
  {A : D.WeilChoice q} {p : D.Gauge} {b : ParameterLift (P.cocycle p) q}

private theorem square_base (hz : D.ZetaCompatibility q art L) (h : D.IsChi χ)
    (hc : D.IsContinuous χ) (hθ : D.HasChiCharacter χ θ₀)
    (hb : ∀ w, (b.val w).left = A.chiParameter art p χ w) :
    ∃ z : ordinaryCocycles (torusAction F K T) q,
      (∀ w, z.val w = (b.val w).left * (b.val w).left) ∧
      ∀ y, L z (D.projection y) = θ₀.val y * θ₀.val y := by
  obtain ⟨z, he, hξ⟩ := hz _ (square_isZeta h) (fun a => (hc a).mul (hc a)) A
  refine ⟨z, fun w => by rw [he, hb, square_parameter], fun y => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D.relations y
  change L z (D.forgetLift x.2) = θ₀.val (D.toCover x) * θ₀.val (D.toCover x)
  have hs : (x.1 : ℂˣ) * (x.1 : ℂˣ) = 1 := (pow_two _).symm.trans x.1.property
  rw [hξ x.2, orbitProduct_mul, hθ, mul_mul_mul_comm, hs, one_mul]

private theorem normalized (hL : IsOrdinaryTorusLLC (torusAction F K T) q L)
    (hz : D.ZetaCompatibility q art L) (hf : D.ParameterFormulas q art)
    (h : D.IsChi χ) (hc : D.IsContinuous χ) (hθ : D.HasChiCharacter χ θ₀)
    (hb : ∀ w, (b.val w).left = A.chiParameter art p χ w)
    {E : GenuineCharacter D.inl ≃ ParameterClasses (P.cocycle p) q}
    (hg : Graph L D.projection θ₀ b E)
    (χ' : R → Kˣ → ℂˣ) (h' : D.IsChi χ') (hc' : D.IsContinuous χ')
    (θ : GenuineCharacter D.inl) (ht : D.HasChiCharacter χ' θ) (B : D.WeilChoice q) :
    ∃ φ : ParameterLift (P.cocycle p) q,
      (∀ w, (φ.val w).left = B.chiParameter art p χ' w) ∧ E θ = Quot.mk _ φ := by
  let ζ := χ' / χ
  have hζ : D.IsZeta ζ := h'.div h
  have hcζ : D.IsContinuous ζ := fun a => (hc' a).div' (hc a)
  obtain ⟨z, he, hξ⟩ := hz ζ hζ hcζ A
  have hm : χ * ζ = χ' := mul_div_cancel _ _
  have ht' : D.HasChiCharacter (χ * ζ) θ := hm.symm ▸ ht
  obtain ⟨φ, hφ⟩ := (hf.2.2 χ' h' hc').1 P p B
  obtain ⟨a, ha⟩ := (hf.2.2 χ' h' hc').2.1 p p A B
  have hl : L z = L (ratio b φ) := by
    rw [hL.2.1]
    refine ⟨a, fun w => ?_⟩
    rw [ratio_apply, hφ, ha, D.gaugeChange_self, mul_one, hb, he]
    have hh := (hf.2.2 χ h hc).2.2 ζ hζ hcζ p A w
    rw [hm] at hh
    rw [hh, div_eq_iff_eq_mul]
    ac_rfl
  refine ⟨φ, hφ, (hg _ _).mpr fun y => ?_⟩
  rw [← hl]
  exact character_twist hθ ht' hξ y

private theorem change_gauge (hact : IsLocallyConstant D.act)
    (hL : IsOrdinaryTorusLLC (torusAction F K T) q L)
    (hf : D.ParameterFormulas q art) (h : D.IsChi χ) (hc : D.IsContinuous χ)
    (hb : ∀ w, (b.val w).left = A.chiParameter art p χ w)
    {r : D.Gauge} {c : ParameterLift (P.cocycle r) q}
    (hc' : ∀ w, (c.val w).left = A.chiParameter art r χ w)
    {E : GenuineCharacter D.inl ≃ ParameterClasses (P.cocycle p) q}
    {E' : GenuineCharacter D.inl ≃ ParameterClasses (P.cocycle r) q}
    (hg : Graph L D.projection θ₀ b E) (hg' : Graph L D.projection θ₀ c E')
    (θ : GenuineCharacter D.inl) (φ : ParameterLift (P.cocycle p) q)
    (he : E θ = Quot.mk _ φ) : ∃ ψ : ParameterLift (P.cocycle r) q,
      (∀ w, ψ.val w = P.transition p r (φ.val w)) ∧ E' θ = Quot.mk _ ψ := by
  let e := P.transitionEquiv hact p r
  let ψ : ParameterLift (P.cocycle r) q :=
    ⟨⟨e.toMulEquiv.toMonoidHom.comp φ.val.toMonoidHom, e.continuous.comp φ.val.continuous⟩,
      fun w => φ.property w⟩
  obtain ⟨a, ha⟩ := (hf.2.2 χ h hc).2.1 p r A A
  have hl : L (ratio c ψ) = L (ratio b φ) := by
    apply (hL.2.1 _ _).mpr
    refine ⟨a, fun w => ?_⟩
    have hu : (ψ.val w).left = (φ.val w).left * D.gaugeChange p r (q w) := by
      have hr : (φ.val w).right = q w := φ.property w
      change (φ.val w).left * D.gaugeChange p r (φ.val w).right = _
      rw [hr]
    rw [ratio_apply, ratio_apply, hu, hb, hc', ha, ← mul_div_assoc, div_mul_eq_mul_div,
      div_eq_div_iff_mul_eq_mul]
    ac_rfl
  refine ⟨ψ, fun _ => rfl, (hg' _ _).mpr ?_⟩
  rw [hl]
  exact (hg _ _).mp he

private theorem value_at_base {E : ∀ p, GenuineCharacter D.inl ≃ ParameterClasses (P.cocycle p) q}
    (hE : P.IsCorrespondence q art L E) (h : D.IsChi χ) (hc : D.IsContinuous χ)
    (hθ : D.HasChiCharacter χ θ₀) (hb : ∀ w, (b.val w).left = A.chiParameter art p χ w) :
    E p θ₀ = Quot.mk _ b := by
  obtain ⟨φ, hφ, he⟩ := hE.1 p χ h hc θ₀ hθ A
  have heq : φ = b := ParameterTorsor.ext fun w => (hφ w).trans (hb w).symm
  rwa [heq] at he

/-- From a choice of χ-data and the parameter formulas, the ζ normalization
identifies the two torsors in every gauge, independently of the choice. -/
theorem existsUnique_correspondence (hact : IsLocallyConstant D.act)
    (hp : TopologicalGroup.IsSES D.inl D.projection)
    (hL : IsOrdinaryTorusLLC (torusAction F K T) q L)
    (hz : D.ZetaCompatibility q art L) (hf : D.ParameterFormulas q art)
    (hχ : ∃ χ, D.IsChi χ ∧ D.IsContinuous χ) (P : D.TitsSystem) :
    ∃! E, P.IsCorrespondence q art L E := by
  obtain ⟨χ, h, hc⟩ := hχ
  obtain ⟨θ₀, hθ, _⟩ := h.existsUnique_character hc
  obtain ⟨A⟩ := hf.1
  choose b hb using fun p => (hf.2.2 χ h hc).1 P p A
  choose E hg using fun p => exists_graph hp hL θ₀ (b p)
  have hE : P.IsCorrespondence q art L E := by
    refine ⟨fun p => normalized hL hz hf h hc hθ (hb p) (hg p),
      fun p => (hg p).twist_eq, fun p => ?_, fun p r => ?_⟩
    · obtain ⟨z, he, hξ⟩ := square_base hz h hc hθ (hb p)
      exact (hg p).product z he hξ
    · exact change_gauge hact hL hf h hc (hb p) (hb r) (hg p) (hg r)
  refine ⟨E, hE, fun E' hE' => funext fun p => ?_⟩
  exact unique_of_twist hp hL θ₀ (b p) (E' p) (E p)
    (value_at_base hE' h hc hθ (hb p)) (value_at_base hE h hc hθ (hb p))
    (hE'.2.1 p) (hE.2.1 p)

end Langlands.Endoscopy.Cover.CoverDatum
