import Langlands.Global.AdelicImaginaryInducedIntertwining
import Langlands.Global.AdelicRelativeSpectralEquivariance

/-! # The unitary right action on relative symmetric families -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1400000

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace RelativeSpectralData

section Lift

variable {H : Type} [Group H] [TopologicalSpace H]

/-- Componentwise action on an invariant subspace of a finite Hilbert sum. -/
private theorem pi_action {I : Type} [Fintype I] {V : I → Type}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)]
    (B : Submodule ℂ (PiLp 2 V)) (T : ∀ i, Representation ℂ H (V i))
    (hn : ∀ i y v, ‖T i y v‖ = ‖v‖)
    (hc : ∀ i v, Continuous fun y => T i y v)
    (hm : ∀ y (v : B), WithLp.toLp 2 (fun i => T i y (v.val i)) ∈ B) :
    ∃ A : Representation ℂ H B, (∀ y v, ‖A y v‖ = ‖v‖) ∧
      (∀ v, Continuous fun y => A y v) ∧ ∀ y v i, (A y v).val i = T i y (v.val i) := by
  let L (y : H) : B →ₗ[ℂ] B := {
    toFun := fun v => ⟨_, hm y v⟩
    map_add' := fun v u => Subtype.ext (PiLp.ext fun i => map_add (T i y) (v.val i) (u.val i))
    map_smul' := fun a v => Subtype.ext (PiLp.ext fun i => map_smul (T i y) a (v.val i)) }
  have hv (y : H) (v : B) (i : I) : (L y v).val i = T i y (v.val i) := rfl
  let A : Representation ℂ H B := {
    toFun := L
    map_one' := by
      refine LinearMap.ext fun v => Subtype.ext (PiLp.ext fun i => ?_)
      rw [hv, map_one]; rfl
    map_mul' := by
      intro y z
      refine LinearMap.ext fun v => Subtype.ext (PiLp.ext fun i => ?_)
      rw [hv, map_mul]; rfl }
  refine ⟨A, ?_, ?_, hv⟩
  · intro y v
    change ‖(L y v).val‖ = ‖v.val‖
    simp only [PiLp.norm_eq_of_L2, hv, hn]
  · intro v
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact (PiLp.continuous_toLp 2 V).comp (continuous_pi fun i => hc i (v.val i))

private theorem l2_action [FirstCountableTopology H] {m : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ν : Measure (Fin m → ℝ)) (ρ : (Fin m → ℝ) → Representation ℂ H E)
    (hn : ∀ x y v, ‖ρ x y v‖ = ‖v‖)
    (hc : ∀ v, Continuous fun z : H × (Fin m → ℝ) => ρ z.2 z.1 v) :
    ∃ T : Representation ℂ H (Lp E 2 ν), (∀ y v, ‖T y v‖ = ‖v‖) ∧
      (∀ v, Continuous fun y => T y v) ∧
      ∀ y v, ⇑(T y v) =ᵐ[ν] fun x => ρ x y (v x) := by
  let U (y : H) (x : Fin m → ℝ) : E →ₗᵢ[ℂ] E := ⟨ρ x y, hn x y⟩
  obtain ⟨L, hl, hcl⟩ := exists_continuous_pointwiseL2 (μ₀ := ν)
    (b := id) continuous_id.aestronglyMeasurable U hc
  have h (y : H) (v : Lp E 2 ν) : ⇑(L y v) =ᵐ[ν] fun x => ρ x y (v x) := hl y v
  let T : Representation ℂ H (Lp E 2 ν) := {
    toFun := fun y => (L y).toLinearMap
    map_one' := by
      refine LinearMap.ext fun v => Lp.ext ?_
      change ⇑(L 1 v) =ᵐ[ν] ⇑v
      simpa only [map_one, Module.End.one_apply] using h 1 v
    map_mul' := by
      intro y z
      refine LinearMap.ext fun v => Lp.ext ?_
      change ⇑(L (y * z) v) =ᵐ[ν] ⇑(L y (L z v))
      filter_upwards [h (y * z) v, h y (L z v), h z v] with x h1 h2 h3
      rw [h1, h2, h3, map_mul, Module.End.mul_apply] }
  exact ⟨T, fun y => (L y).norm_map, fun v => hcl.comp (continuous_id.prodMk continuous_const), h⟩

end Lift

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {I : Type} [Fintype I]
  {M : I → GroupScheme (Spec (CommRingCat.of F))}
  [∀ i, IsAffine (M i).X.left] [∀ i, LocallyOfFiniteType (M i).X.hom]
  {X : ∀ i, InducingParabolic D (M i)} (S : RelativeSpectralData X)
  {ρ : ∀ i, RealCharacterParameter F (X i).P → Representation ℂ (AdelicGroupPoints F G) (X i).Space}

local notation "H" => AdelicGroupPoints F G

abbrev weight (i : I) := ((S.nP i : ℝ≥0∞)⁻¹ * (S.κ : ℝ≥0∞))

abbrev measure (i : I) := S.weight i • spectralMeasure (S.m i)

theorem weight_ne_zero (i : I) : S.weight i ≠ 0 :=
  mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) (ENNReal.coe_ne_zero.2 S.hκ)

private theorem component_action (hr : ∀ i, IsImaginaryInducedAction (X i) (ρ i)) (i : I) :
    ∃ T : Representation ℂ H (Lp (X i).Space 2 (S.measure i)),
      (∀ y v, ‖T y v‖ = ‖v‖) ∧ (∀ v, Continuous fun y => T y v) ∧
      ∀ y v, ⇑(T y v) =ᵐ[S.measure i] fun x => ρ i (S.er i x) y (v x) := by
  refine l2_action (S.measure i) (fun x => ρ i (S.er i x)) (fun x => (hr i).norm _) ?_
  intro v
  let e := (X i).e.symm.toLinearMap.comp
    ((relativeParameterSpace (F := F) (X i).p).subtype.comp (S.er i).toLinearMap)
  have he : Continuous e := e.continuous_of_finiteDimensional
  have h := ((hr i).continuous v).comp ((he.comp continuous_snd).prodMk continuous_fst)
  simpa only [Function.comp_def, e, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.subtype_apply, LinearEquiv.apply_symm_apply] using h

omit [Fintype I] in
private theorem fibre_intertwine (hr : ∀ i, IsImaginaryInducedAction (X i) (ρ i))
    (i j : I) (t : S.T i j) (x : Fin (S.m i) → ℝ) (y : H) (v : (X i).Space) :
    ρ j (S.er j (S.τ i j t x)) y (S.Mop i j t ((X i).e.symm (S.er i x)) v) =
      S.Mop i j t ((X i).e.symm (S.er i x)) (ρ i (S.er i x) y v) := by
  have h := ImaginaryAction.intertwine (S.weyl i j t) (hr i) (hr j) (S.hMop i j t)
    ((X i).e.symm (S.er i x)) y v
  simpa only [S.coord, LinearEquiv.apply_symm_apply] using h.symm

set_option maxHeartbeats 5000000 in
private theorem family_mem (hr : ∀ i, IsImaginaryInducedAction (X i) (ρ i))
    (T : ∀ i, Representation ℂ H (Lp (X i).Space 2 (S.measure i)))
    (ht : ∀ i y v, ⇑(T i y v) =ᵐ[S.measure i] fun x => ρ i (S.er i x) y (v x))
    (y : H) (Φ : S.Families) : WithLp.toLp 2 (fun i => T i y (Φ.val i)) ∈ S.Families := by
  intro i j t
  have he := (S.hτ i j t)
  have hj := (tendsto_ae_smul_spectralMeasure he (S.weight_ne_zero j)).eventually
    (ht j y (Φ.val j))
  have hi := (ht i y (Φ.val i)).filter_mono
    (ae_spectralMeasure_le_smul (S.m i) (S.weight_ne_zero i))
  filter_upwards [Φ.property i j t, hj, hi] with x hΦ hj' hi'
  exact hj'.trans ((congrArg (ρ j (S.er j (S.τ i j t x)) y) hΦ).trans
    ((S.fibre_intertwine hr i j t x y (Φ.val i x)).trans
      (congrArg (S.Mop i j t ((X i).e.symm (S.er i x))) hi'.symm)))

set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 2000000

private theorem family_action_aux (hr : ∀ i, IsImaginaryInducedAction (X i) (ρ i))
    (T : ∀ i, Representation ℂ H (Lp (X i).Space 2 (S.measure i)))
    (hn : ∀ i y v, ‖T i y v‖ = ‖v‖) (hc : ∀ i v, Continuous fun y => T i y v)
    (ht : ∀ i y v, ⇑(T i y v) =ᵐ[S.measure i] fun x => ρ i (S.er i x) y (v x)) :
    ∃ A : Representation ℂ H S.Families, (∀ y Φ, ‖A y Φ‖ = ‖Φ‖) ∧
      (∀ Φ, Continuous fun y => A y Φ) ∧ ∀ y Φ i, (A y Φ).val i = T i y (Φ.val i) := by
  exact pi_action (I := I) (V := fun i => Lp (X i).Space 2 (S.measure i)) S.Families T hn hc
    (S.family_mem (ρ := ρ) hr T ht)

private theorem family_action_spec
    (T : ∀ i, Representation ℂ H (Lp (X i).Space 2 (S.measure i)))
    (ht : ∀ i y v, ⇑(T i y v) =ᵐ[S.measure i] fun x => ρ i (S.er i x) y (v x))
    (A : Representation ℂ H S.Families)
    (ha : (∀ y Φ, ‖A y Φ‖ = ‖Φ‖) ∧ (∀ Φ, Continuous fun y => A y Φ) ∧
      ∀ y Φ i, (A y Φ).val i = T i y (Φ.val i)) :
    (∀ y Φ, ‖A y Φ‖ = ‖Φ‖) ∧ (∀ Φ, Continuous fun y => A y Φ) ∧
      ∀ y Φ i, ∀ᵐ x ∂spectralMeasure (S.m i), (A y Φ).val i x = ρ i (S.er i x) y (Φ.val i x) := by
  refine ⟨ha.1, ha.2.1, ?_⟩
  intro y Φ i
  rw [ha.2.2 y Φ i]
  exact (ht i y (Φ.val i)).filter_mono (ae_spectralMeasure_le_smul (S.m i) (S.weight_ne_zero i))

/-- The continued Weyl operators make the symmetric subspace invariant. -/
theorem family_action (hr : ∀ i, IsImaginaryInducedAction (X i) (ρ i)) :
    ∃ A : Representation ℂ H S.Families,
      (∀ y Φ, ‖A y Φ‖ = ‖Φ‖) ∧ (∀ Φ, Continuous fun y => A y Φ) ∧
      ∀ y Φ i, ∀ᵐ x ∂spectralMeasure (S.m i), (A y Φ).val i x = ρ i (S.er i x) y (Φ.val i x) := by
  choose T hn hc ht using S.component_action (ρ := ρ) hr
  exact Exists.imp (S.family_action_spec (ρ := ρ) T ht)
    (S.family_action_aux (ρ := ρ) hr T hn hc ht)

end RelativeSpectralData
end Langlands.Global
