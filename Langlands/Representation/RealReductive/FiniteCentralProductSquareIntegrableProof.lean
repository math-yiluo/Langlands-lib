import Langlands.Representation.RealReductive.FiniteCentralProductSquareIntegrableStatement
import Langlands.Representation.Archimedean.UnitaryCommutant
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Transferring square-integrable representations under a finite central product -/

noncomputable section

open MeasureTheory Topology
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w s

private theorem HilbertRepresentation.exists_circle_scalar {H : Type u} [Group H]
    [TopologicalSpace H] (π : HilbertRepresentation.{u, s} H) (hirr : π.IsIrreducible)
    (hu : π.IsUnitary) (a : H) (ha : ∀ b : H, Commute a b) :
    ∃ c : Circle, ∀ x, π.action a x = (c : ℂ) • x := by
  obtain ⟨c, hc⟩ := Archimedean.exists_eq_scalar_of_unitary_commute π.action hu hirr
    (π.action a) (fun b => (ha b).map π.action)
  let : Nontrivial π.Space := hirr.1
  obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
  have heq : ‖π.action a x‖ = ‖x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (π.action a x),
      norm_eq_sqrt_re_inner (𝕜 := ℂ) x, hu a x x]
  have heval (y : π.Space) : π.action a y = c • y := by
    rw [hc, smul_apply, ContinuousLinearMap.id_apply]
  rw [heval, norm_smul] at heq
  have hnorm : ‖c‖ = 1 :=
    mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (by rwa [one_mul])
  exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr hnorm⟩, heval⟩

/-- A homomorphism with central image acts through a circle-valued character on an
irreducible unitary representation. -/
theorem HilbertRepresentation.exists_circle_character {H : Type u} [Group H]
    [TopologicalSpace H] (π : HilbertRepresentation.{u, s} H) (hirr : π.IsIrreducible)
    (hu : π.IsUnitary) {F : Type v} [Group F] (i : F →* H) (hi : ∀ a b, Commute (i a) b) :
    ∃ χ : F →* Circle, ∀ a x, π.action (i a) x = (χ a : ℂ) • x := by
  choose c hc using fun a => π.exists_circle_scalar hirr hu (i a) (hi a)
  let : Nontrivial π.Space := hirr.1
  obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
  let χ : F →* Circle :=
    { toFun := c
      map_one' := by
        apply Circle.ext
        apply smul_left_injective ℂ hx
        change (c 1 : ℂ) • x = (1 : ℂ) • x
        rw [← hc, map_one, map_one, one_apply_eq_self, one_smul]
      map_mul' := fun a b => by
        apply Circle.ext
        apply smul_left_injective ℂ hx
        change (c (a * b) : ℂ) • x = ((c a : ℂ) * (c b : ℂ)) • x
        rw [← hc, map_mul, map_mul, mul_apply_eq_comp, hc b, map_smul,
          hc a, smul_smul, mul_comm] }
  exact ⟨χ, hc⟩

variable {D : Type u} [Group D] [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
  {T : Type v} [CommGroup T] [TopologicalSpace T] [MeasurableSpace T]
  {G : Type w} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {p : D × T →* G}

omit [TopologicalSpace T] in
private theorem memLp_iff_of_comp_norm_eq (hp : Measurable p)
    (ν : Measure D) (τ : Measure T) (μ : Measure G) [IsProbabilityMeasure τ]
    (hμ : (ν.prod τ).map p = μ) {f : G → ℂ} {g : D → ℂ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ a : D × T, ‖f (p a)‖ = ‖g a.1‖) :
    MemLp f 2 μ ↔ MemLp g 2 ν := by
  have hfp : Measurable (f ∘ p) := hf.measurable.comp hp
  have hgp : Measurable (g ∘ Prod.fst : D × T → ℂ) := hg.measurable.comp measurable_fst
  calc
    MemLp f 2 μ ↔ MemLp (f ∘ p) 2 (ν.prod τ) := by
      rw [← hμ]
      exact memLp_map_measure_iff hf.aestronglyMeasurable hp.aemeasurable
    _ ↔ MemLp (g ∘ Prod.fst) 2 (ν.prod τ) := by
      rw [← memLp_norm_iff hfp.aestronglyMeasurable, ← memLp_norm_iff hgp.aestronglyMeasurable]
      exact Iff.of_eq (congrArg (fun c => MemLp c 2 (ν.prod τ)) (funext h))
    _ ↔ MemLp g 2 ν := by
      have hproj : MeasurePreserving Prod.fst (ν.prod τ) ν := measurePreserving_fst
      simpa only [hproj.map_eq] using
        (memLp_map_measure_iff (p := 2) hg.aestronglyMeasurable hproj.aemeasurable).symm

omit [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
  [TopologicalSpace T] [MeasurableSpace T]
  [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem apply_prod (d : D) (t : T) : p (d, t) = p (1, t) * p (d, 1) := by
  rw [← map_mul]
  simp

private theorem continuous_coefficient {H : Type u} [Group H] [TopologicalSpace H]
    (π : HilbertRepresentation.{u, s} H) (x y : π.Space) :
    Continuous fun h => ⟪x, π.action h y⟫_ℂ :=
  continuous_const.inner (π.continuous_action.comp (continuous_id.prodMk continuous_const))

omit [MeasurableSpace D] [BorelSpace D] [MeasurableSpace T]
  [MeasurableSpace G] [BorelSpace G] in
/-- A derived action and a continuous scalar character whose product is trivial on the
covering kernel descend to a continuous action on the same Hilbert space. -/
theorem finiteCentralProductAction (hp : IsFiniteCentralCover p)
    (σ : HilbertRepresentation.{u, s} D) (χ : T →* ℂ) (hχ : Continuous χ)
    (htrivial : ∀ a ∈ p.ker, ∀ x : σ.Space, χ a.2 • σ.action a.1 x = x) :
    ∃ action : G →* (σ.Space →L[ℂ] σ.Space), Archimedean.IsContinuousRepresentation action ∧
      ∀ (a : D × T) (x : σ.Space), action (p a) x = χ a.2 • σ.action a.1 x := by
  let scalar := (algebraMap ℂ (σ.Space →L[ℂ] σ.Space)).toMonoidHom.comp χ
  have hscalar (d : D) (t : T) : Commute (σ.action d) (scalar t) :=
    Algebra.commute_algebraMap_right (χ t) (σ.action d)
  let action := σ.action.noncommCoprod scalar hscalar
  have haction (a : D × T) (x : σ.Space) : action a x = χ a.2 • σ.action a.1 x := by
    change (σ.action.noncommCoprod scalar hscalar a) x = _
    rw [MonoidHom.noncommCoprod_apply', mul_apply_eq_comp]
    change (algebraMap ℂ (σ.Space →L[ℂ] σ.Space) (χ a.2)) (σ.action a.1 x) = _
    rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  have hker : p.ker ≤ action.ker := by
    intro a ha
    rw [MonoidHom.mem_ker]
    apply ContinuousLinearMap.ext
    intro x
    rw [haction, htrivial a ha x, one_apply_eq_self]
  let quotientEquiv := QuotientGroup.liftEquiv p.ker hp.surjective rfl
  let actG := (QuotientGroup.lift p.ker action hker).comp quotientEquiv.symm.toMonoidHom
  have hactG (a : D × T) (x : σ.Space) :
      actG (p a) x = χ a.2 • σ.action a.1 x := by
    change QuotientGroup.lift p.ker action hker
      (quotientEquiv.symm (quotientEquiv (QuotientGroup.mk a))) x = _
    rw [quotientEquiv.symm_apply_apply, QuotientGroup.lift_mk, haction]
  refine ⟨actG, ?_, hactG⟩
  have hQ : IsQuotientMap (Prod.map p (id : σ.Space → σ.Space)) :=
    (hp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id).isQuotientMap
      (hp.isLocalHomeomorph.continuous.prodMap continuous_id)
      (hp.surjective.prodMap Function.surjective_id)
  apply hQ.continuous_iff.mpr
  have hformula : (fun a : G × σ.Space => actG a.1 a.2) ∘ Prod.map p id =
      fun a : (D × T) × σ.Space => χ a.1.2 • σ.action a.1.1 a.2 :=
    funext fun a => hactG a.1 a.2
  rw [hformula]
  exact (hχ.comp (continuous_snd.comp continuous_fst)).smul
    (σ.continuous_action.comp (continuous_fst.fst.prodMk continuous_snd))

private theorem restrict_squareIntegrable (hp : IsFiniteCentralCover p) (hmp : Measurable p)
    (ν : Measure D) (τ : Measure T) (μ : Measure G) [IsProbabilityMeasure τ]
    (hμ : (ν.prod τ).map p = μ)
    (π : HilbertRepresentation.{w, s} G) (hirr : π.IsIrreducible) (hu : π.IsUnitary)
    (hL : ∀ x y, MemLp (fun g => ⟪x, π.action g y⟫_ℂ) 2 μ) :
    ∃ σ : HilbertRepresentation.{u, s} D, σ.IsIrreducible ∧ σ.IsUnitary ∧
      ∀ x y, MemLp (fun d => ⟪x, σ.action d y⟫_ℂ) 2 ν := by
  let σ : HilbertRepresentation.{u, s} D :=
    { Space := π.Space
      action := π.action.comp (p.comp (MonoidHom.inl D T))
      continuous_action := π.continuous_action.comp
        ((hp.isLocalHomeomorph.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk
          continuous_snd) }
  have hσ (d : D) (x : π.Space) : σ.action d x = π.action (p (d, 1)) x := rfl
  have hcentral (t : T) (g : G) : Commute (p (1, t)) g := by
    obtain ⟨⟨d, z⟩, rfl⟩ := hp.surjective g
    exact (show Commute ((1 : D), t) (d, z) by
      rw [Commute, SemiconjBy]
      simp [mul_comm t z]).map p
  choose c hc using fun t => π.exists_circle_scalar hirr hu (p (1, t)) (hcentral t)
  have hact (d : D) (t : T) (x : π.Space) :
      π.action (p (d, t)) x = (c t : ℂ) • σ.action d x := by
    rw [apply_prod, map_mul, mul_apply_eq_comp, hc, hσ]
  refine ⟨σ, ⟨hirr.1, fun W hclosed hstable => hirr.2 W hclosed ?_⟩, fun d => hu (p (d, 1)), ?_⟩
  · intro g x hx
    obtain ⟨⟨d, t⟩, rfl⟩ := hp.surjective g
    rw [hact]
    exact W.smul_mem _ (hstable d x hx)
  · intro x y
    apply (memLp_iff_of_comp_norm_eq hmp ν τ μ hμ
      (continuous_coefficient π x y) (continuous_coefficient σ x y) ?_).mp (hL x y)
    rintro ⟨d, t⟩
    simp only [hact, inner_smul_right, norm_mul, Circle.norm_coe, one_mul]

private theorem extend_squareIntegrable (hp : IsFiniteCentralCover p)
    (hinj : Function.Injective (fun d => p (d, 1))) (hmp : Measurable p)
    (hExtend : let F := ((MonoidHom.snd D T).comp p.ker.subtype).range
               ∀ χ : F →* Circle, ∃ ψ : T →ₜ* Circle, ψ.toMonoidHom.comp F.subtype = χ)
    (ν : Measure D) (τ : Measure T) (μ : Measure G) [IsProbabilityMeasure τ]
    (hμ : (ν.prod τ).map p = μ)
    (σ : HilbertRepresentation.{u, s} D) (hirr : σ.IsIrreducible) (hu : σ.IsUnitary)
    (hL : ∀ x y, MemLp (fun d => ⟪x, σ.action d y⟫_ℂ) 2 ν) :
    ∃ π : HilbertRepresentation.{w, s} G, π.IsIrreducible ∧ π.IsUnitary ∧
      ∀ x y, MemLp (fun g => ⟪x, π.action g y⟫_ℂ) 2 μ := by
  let i := (MonoidHom.fst D T).comp p.ker.subtype
  have hi (k : p.ker) (d : D) : Commute (i k) d := by
    exact (congrArg Prod.fst ((Subgroup.mem_center_iff.mp
      (hp.ker_le_center k.property)) (d, (1 : T)))).symm
  obtain ⟨ω, hω⟩ := σ.exists_circle_character hirr hu i hi
  let proj := (MonoidHom.snd D T).comp p.ker.subtype
  have hproj : Function.Injective proj := by
    intro a b hab
    have hsnd : (a : D × T).2 = (b : D × T).2 := hab
    have ha := apply_prod (p := p) (a : D × T).1 (a : D × T).2
    have hb := apply_prod (p := p) (b : D × T).1 (b : D × T).2
    rw [Prod.mk.eta, MonoidHom.mem_ker.mp a.property, hsnd] at ha
    rw [Prod.mk.eta, MonoidHom.mem_ker.mp b.property] at hb
    exact Subtype.ext (Prod.ext (hinj (mul_left_cancel (ha.symm.trans hb))) hsnd)
  let e : p.ker ≃* proj.range :=
    MulEquiv.ofBijective proj.rangeRestrict
      ⟨fun _ _ h => hproj (congrArg Subtype.val h), proj.rangeRestrict_surjective⟩
  obtain ⟨χ, hχ⟩ := hExtend ((ω.comp e.symm.toMonoidHom)⁻¹)
  have hmatch (k : p.ker) : χ (proj k) = (ω k)⁻¹ := by
    have h := DFunLike.congr_fun hχ (e k)
    change χ (proj k) = (ω (e.symm (e k)))⁻¹ at h
    simpa only [e.symm_apply_apply] using h
  have htrivial (a : D × T) (ha : a ∈ p.ker) (x : σ.Space) :
      (χ a.2 : ℂ) • σ.action a.1 x = x := by
    let k : p.ker := ⟨a, ha⟩
    have hs : χ a.2 = (ω k)⁻¹ := hmatch k
    rw [hs, show a.1 = i k from rfl, hω, smul_smul, ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one, one_smul]
  obtain ⟨actG, hcont, hactG⟩ :=
    finiteCentralProductAction hp σ (Circle.coeHom.comp χ.toMonoidHom)
      (continuous_subtype_val.comp χ.continuous) htrivial
  let π : HilbertRepresentation.{w, s} G :=
    { Space := σ.Space, action := actG, continuous_action := hcont }
  have hπ (d : D) (t : T) (x : σ.Space) :
      π.action (p (d, t)) x = (χ t : ℂ) • σ.action d x := hactG (d, t) x
  refine ⟨π, ⟨hirr.1, fun W hclosed hstable => hirr.2 W hclosed ?_⟩, ?_, ?_⟩
  · intro d x hx
    simpa only [hπ, map_one, Circle.coe_one, one_smul] using hstable (p (d, 1)) x hx
  · intro g x y
    obtain ⟨⟨d, t⟩, rfl⟩ := hp.surjective g
    rw [hπ, hπ, inner_smul_left, inner_smul_right, ← mul_assoc, ← Circle.coe_inv_eq_conj,
      ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul, hu]
  · intro x y
    apply (memLp_iff_of_comp_norm_eq hmp ν τ μ hμ
      (continuous_coefficient π x y) (continuous_coefficient σ x y) ?_).mpr (hL x y)
    rintro ⟨d, t⟩
    simp only [hπ, inner_smul_right, norm_mul, Circle.norm_coe, one_mul]

/-- Square-integrable irreducible unitary representations pass both ways
under the finite central product with compatible characters and measures. -/
theorem finiteCentralProductSquareIntegrable :
    FiniteCentralProductSquareIntegrableStatement.{u, v, w, s} := by
  intro D _ _ _ _ T _ _ _ G _ _ _ _ p hp hinj hmp hext ν τ μ hτ hμ
  let : IsProbabilityMeasure τ := hτ
  constructor
  · rintro ⟨π, hi, hu, hL⟩
    exact restrict_squareIntegrable hp hmp ν τ μ hμ π hi hu hL
  · rintro ⟨σ, hi, hu, hL⟩
    exact extend_squareIntegrable hp hinj hmp hext ν τ μ hμ σ hi hu hL

end Langlands.RealReductive
