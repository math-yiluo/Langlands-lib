import Langlands.BaseChange.Unitary.UnramifiedSimpleOperator

/-! # Factorization of the cleared integrals on arbitrary sections -/

noncomputable section

open MeasureTheory TopologicalSpace AlgebraicGeometry Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open BorelData LaurentRows
attribute [local instance] subgroupMeasurableSpace

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} {D : RationalRootModel M R}

variable [NonarchimedeanGroup G] [LocallyCompactSpace G]

namespace SimpleStep

variable {i : Fin R.count} {n s v : B.WeylRepresentative} (H : SimpleStep M D i s)

include H in
/-- The simple projection on the positive radical gives the product coordinates and
splits the integral subgroup. -/
theorem coordinates (hn : n.element = s.element * v.element) (hi : i ∉ R.inversions v.classOf⁻¹) :
    ∃ e : B.intertwiningRadical v × B.intertwiningRadical s ≃ₜ B.intertwiningRadical n,
      (∀ p, (e p : G) = (s.element : G) * p.1 * (s.element : G)⁻¹ * p.2) ∧
      ∀ p, (e p : G) ∈ B.level.subgroup ↔
        ((p.1 : G) ∈ B.level.subgroup ∧ (p.2 : G) ∈ B.level.subgroup) := by
  obtain ⟨⟨ρ, hcont, hid, hker, hK⟩, hsub⟩ := H.decomp.2 i H.simple s H.rep
  obtain ⟨hs, hv⟩ := hsub v hi
  have hng : (n.element : G) = s.element * v.element := congrArg Subtype.val hn
  rw [← hng] at hs
  let pU (x : B.intertwiningRadical n) : B.borel.U := ⟨x, x.property.1⟩
  let C (x : B.intertwiningRadical n) := ρ (pU x)
  let A (y : B.intertwiningRadical v) : B.borel.U :=
    ⟨(s.element : G) * y * (s.element : G)⁻¹, hv y y.property⟩
  let I (c : B.intertwiningRadical s) : B.borel.U := ⟨c, c.property.1⟩
  have hI (c) : ρ (I c) = c := Subtype.ext (hid c)
  have hA (y) : ρ (A y) = 1 := by
    apply (hker _).mpr
    dsimp [A]
    rw [mul_assoc (s.element : G), inv_mul_cancel_left, inv_mul_cancel_right]
    exact y.property.1
  have hf (y : B.intertwiningRadical v) (c : B.intertwiningRadical s) :
      ((A y * I c : B.borel.U) : G) ∈ B.intertwiningRadical n := by
    rw [radical_mem]
    refine ⟨(A y * I c).property, ?_⟩
    have he : (n.element : G)⁻¹ * ((A y * I c : B.borel.U) : G) * n.element =
        ((v.element : G)⁻¹ * y * v.element) * ((n.element : G)⁻¹ * c * n.element) := by
      simp only [A, I, Subgroup.coe_mul, hng]; group
    rw [he]
    exact B.opposite.mul_mem ((radical_mem v _).mp y.property).2 (hs c c.property)
  let E (p : B.intertwiningRadical v × B.intertwiningRadical s) : B.intertwiningRadical n :=
    ⟨_, hf p.1 p.2⟩
  have hCE (p) : C (E p) = p.2 := by
    change ρ (A p.1 * I p.2) = _
    rw [map_mul, hA, hI, one_mul]
  have hb (x : B.intertwiningRadical n) :
      (s.element : G)⁻¹ * ((x : G) * (C x : G)⁻¹) * s.element ∈ B.intertwiningRadical v := by
    rw [radical_mem]
    constructor
    · apply (hker (pU x * (I (C x))⁻¹)).mp
      rw [map_mul, map_inv, hI]; exact mul_inv_cancel _
    · have h1 := ((radical_mem n _).mp x.property).2
      have h2 := hs _ ((B.intertwiningRadical s).inv_mem (C x).property)
      convert B.opposite.mul_mem h1 h2 using 1
      rw [hng]; group
  have hc : Continuous C := hcont.comp (continuous_subtype_val.subtype_mk _)
  let e : B.intertwiningRadical v × B.intertwiningRadical s ≃ₜ B.intertwiningRadical n :=
    { toFun := E
      invFun := fun x => (⟨_, hb x⟩, C x)
      left_inv := by
        intro p
        refine Prod.ext (Subtype.ext ?_) (hCE p)
        dsimp only
        rw [hCE]
        simp only [E, A, I, Subgroup.coe_mul]; group
      right_inv := by
        intro x
        apply Subtype.ext
        simp only [E, A, I, Subgroup.coe_mul]; group
      continuous_toFun := by
        apply Continuous.subtype_mk
        simp only [A, I, Subgroup.coe_mul]; fun_prop
      continuous_invFun := by
        exact Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) hc }
  refine ⟨e, fun _ => rfl, fun p => ?_⟩
  change ((A p.1 : G) * p.2) ∈ B.level.subgroup ↔ _
  have hk := s.mem_level
  have hk' := B.level.subgroup.inv_mem hk
  constructor
  · intro hx
    have hc' : (C (E p) : G) ∈ B.level.subgroup := hK (pU (E p)) hx
    rw [hCE] at hc'
    have ha := B.level.subgroup.mul_mem hx (B.level.subgroup.inv_mem hc')
    rw [mul_inv_cancel_right] at ha
    refine ⟨?_, hc'⟩
    have hy := B.level.subgroup.mul_mem (B.level.subgroup.mul_mem hk' ha) hk
    simpa [A, mul_assoc] using hy
  · rintro ⟨hy, hc'⟩
    exact B.level.subgroup.mul_mem (B.level.subgroup.mul_mem
      (B.level.subgroup.mul_mem hk hy) hk') hc'

/-- The pointwise norm is itself an induced section for the absolute character. -/
theorem norm_section (χ : B.UnramifiedCharacter) (f : B.principalSeries χ) :
    ∃ a : B.principalSeries χ.abs, ∀ g, B.eval χ.abs a g = (‖B.eval χ f g‖ : ℂ) := by
  obtain ⟨J, hJ⟩ := B.trivialRadical.normalizedInductionFunctor_exists_openSubgroup
    χ.smoothCharacter.toSmoothRep f
  refine ⟨B.trivialRadical.smoothFunctionOf B.borel.halfModulus
    χ.abs.smoothCharacter.toSmoothRep.representation (fun g => (‖B.eval χ f g‖ : ℂ)) ?_ J
    (fun x g => congrArg (fun z : ℂ => (‖z‖ : ℂ)) (hJ x g)), fun _ => rfl⟩
  intro u m g
  have he := eval_left χ f (B.borel.combine u m) g
  rw [B.borel.combine_val, B.borel.projection_combine] at he
  have hh := DFunLike.congr_fun (sphericalCharacter_abs χ) m
  change (‖B.eval χ f ((u : G) * m * g)‖ : ℂ) = (1 * (B.borel.halfModulus m : ℂ)) *
    ((χ.abs.toMonoidHom m : ℂ) * (‖B.eval χ f g‖ : ℂ))
  rw [he, norm_mul, Complex.ofReal_mul, one_mul, ← mul_assoc]
  exact congrArg (fun z : ℂˣ => (z : ℂ) * (‖B.eval χ f g‖ : ℂ)) hh.symm

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem cone_abs {χ : B.UnramifiedCharacter} {w : B.W} (hc : R.InConvergenceCone χ w) :
    R.InConvergenceCone χ.abs w := by
  intro j hj
  change ‖(‖R.z χ j‖ : ℂ)‖ < 1
  simpa using hc j hj

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem cDen_ne {χ : B.UnramifiedCharacter} {w : B.W} (hc : R.InConvergenceCone χ w) :
    R.cDen χ w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj => den_ne (hc j hj)

/-- Continuity of arbitrary principal series sections. -/
theorem continuous_section (χ : B.UnramifiedCharacter) (f : B.principalSeries χ) :
    Continuous (B.eval χ f) := by
  obtain ⟨J, hJ⟩ := B.trivialRadical.normalizedInductionFunctor_exists_openSubgroup
    χ.smoothCharacter.toSmoothRep f
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have ho : IsOpen {y : G | x⁻¹ * y ∈ J} := J.isOpen.preimage (continuous_const.mul continuous_id)
  apply (continuousAt_const (y := B.eval χ f x)).congr
  filter_upwards [ho.mem_nhds (show x⁻¹ * x ∈ J by simp)] with y hy
  have he := hJ ⟨x⁻¹ * y, hy⟩ x
  change B.eval χ f (x * (x⁻¹ * y)) = _ at he
  rw [mul_inv_cancel_left] at he
  exact he.symm

/-- Composition along a length increase. Absolute convergence follows by applying the
shorter formula to the section of pointwise norms. -/
theorem integral_product (hn : n.element = s.element * v.element) (hi : i ∉ R.inversions v.classOf⁻¹)
    {w : B.W} (hv : v.classOf = w)
    {A : ∀ χ ψ : B.UnramifiedCharacter, ψ.toMonoidHom = χ.weylCharacter w → WeylIntertwiner χ ψ}
    (hA : IsPolynomialIntertwiningFamily R w A)
    (χ τ ψ : B.UnramifiedCharacter) (hτ : τ.toMonoidHom = χ.weylCharacter w)
    (hψ : ψ.toMonoidHom = τ.weylCharacter (R.reflection i))
    (hc : R.InConvergenceCone χ w) (hz : ‖R.z τ i‖ < 1)
    (f : B.principalSeries χ) (g : G) :
    Integrable (fun x : B.intertwiningRadical n => B.eval χ f ((n.element : G)⁻¹ * x * g))
      (radicalHaar n) ∧
    B.eval ψ (H.operator τ ψ hψ (A χ τ hτ f)) g =
      R.factorDen i (R.z τ i) * R.cDen χ w *
        ∫ x, B.eval χ f ((n.element : G)⁻¹ * x * g) ∂(radicalHaar n) := by
  obtain ⟨e, he, hK⟩ := H.coordinates hn hi
  have := M.secondCountable
  have hHn := B.isClosed_intertwiningRadical n
  have hHv := B.isClosed_intertwiningRadical v
  have hHs := B.isClosed_intertwiningRadical s
  have := locallyCompactSpace_of_isClosed hHn
  have := locallyCompactSpace_of_isClosed hHv
  have := locallyCompactSpace_of_isClosed hHs
  have : SecondCountableTopology (B.intertwiningRadical v) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology (B.intertwiningRadical s) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hmap := map_prod_levelHaarOn B.level hHn hHv hHs (H.moduli.1 n) (H.moduli.1 s)
    (s.element : G) e he hK
  let F : B.intertwiningRadical v × B.intertwiningRadical s → ℂ := fun p =>
    B.eval χ f ((v.element : G)⁻¹ * p.1 * ((s.element : G)⁻¹ * p.2 * g))
  have hF : ∀ p, B.eval χ f ((n.element : G)⁻¹ * (e p) * g) = F p := by
    intro p
    simp only [F]
    rw [he, show (n.element : G) = s.element * v.element from congrArg Subtype.val hn]
    congr 1
    group
  have hFc : Continuous F := (continuous_section χ f).comp (by fun_prop)
  have hemb : MeasurableEmbedding e := e.measurableEmbedding
  have hint_iff : Integrable (fun x : B.intertwiningRadical n => B.eval χ f ((n.element : G)⁻¹ * x * g))
      (radicalHaar n) ↔ Integrable F ((radicalHaar v).prod (radicalHaar s)) := by
    rw [radicalHaar, ← hmap, hemb.integrable_map_iff]
    simp only [Function.comp_def, hF]
  have hint_eq : ∫ x, B.eval χ f ((n.element : G)⁻¹ * x * g) ∂(radicalHaar n) =
      ∫ p, F p ∂((radicalHaar v).prod (radicalHaar s)) := by
    rw [radicalHaar, ← hmap, hemb.integral_map]
    simp only [hF]
  have h' := hA.2.2 v hv χ τ hτ f hc
  have hFint : Integrable F ((radicalHaar v).prod (radicalHaar s)) := by
    rw [integrable_prod_iff' hFc.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun c => (h' ((s.element : G)⁻¹ * c * g)).1, ?_⟩
    obtain ⟨a, ha⟩ := norm_section χ f
    have ht : τ.abs.toMonoidHom = χ.abs.weylCharacter w := by
      change absHom τ.toMonoidHom = _
      rw [hτ]
      rfl
    have hz' : ‖R.z τ.abs i‖ < 1 := by
      change ‖(‖R.z τ i‖ : ℂ)‖ < 1
      simpa using hz
    have hc' := cone_abs hc
    let b := (B.principalSeries τ.abs).representation g (A χ.abs τ.abs ht a)
    have hnorm : ∀ c : B.intertwiningRadical s,
        ((∫ y, ‖F (y, c)‖ ∂(radicalHaar v) : ℝ) : ℂ) =
          (R.cDen χ.abs w)⁻¹ * raw s τ.abs b c := by
      intro c
      rw [← integral_complex_ofReal]
      have hpt : ∀ y : B.intertwiningRadical v, ((‖F (y, c)‖ : ℝ) : ℂ) =
          B.eval χ.abs a ((v.element : G)⁻¹ * y * ((s.element : G)⁻¹ * c * g)) :=
        fun _ => (ha _).symm
      simp_rw [hpt]
      change _ = _ * B.eval τ.abs (A χ.abs τ.abs ht a) ((s.element : G)⁻¹ * c * g)
      rw [(hA.2.2 v hv χ.abs τ.abs ht a hc' _).2, inv_mul_cancel_left₀ (cDen_ne hc')]
      rfl
    have hint := ((H.integral τ.abs hz' b).1.const_mul (R.cDen χ.abs w)⁻¹).re
    refine hint.congr (Filter.Eventually.of_forall fun c => ?_)
    change RCLike.re ((R.cDen χ.abs w)⁻¹ * raw s τ.abs b c) = _
    rw [← hnorm c]
    exact Complex.ofReal_re _
  refine ⟨hint_iff.mpr hFint, ?_⟩
  rw [hint_eq, integral_prod_symm F hFint, eval_operator, (H.integral τ hz _).2, mul_assoc,
    ← integral_const_mul (R.cDen χ w)]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun c => (h' ((s.element : G)⁻¹ * c * g)).2

end SimpleStep

end Langlands.BaseChange.Unitary.PrincipalSeries
