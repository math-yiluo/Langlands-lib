import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.Representation.Plancherel.CompactIntertwiningComposition

/-! # Polynomial translation on compact charts -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Plancherel Plancherel.UnramifiedOperatorFamily

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {T : F.TopologicalData} {N : ℕ} {B : BlockShape N} {ι : Type}

private def cosetParabolic (c : GeneralLinear N F.Carrier ⧸ maximalCompact T N) :
    B.parabolic F.Carrier :=
  ⟨(exists_parabolic_mul_maximalCompact T B c.out).choose,
    (exists_parabolic_mul_maximalCompact T B c.out).choose_spec.1⟩

private def cosetCompactFactor (x : GeneralLinear N F.Carrier) : maximalCompact T N := by
  let c : GeneralLinear N F.Carrier ⧸ maximalCompact T N := QuotientGroup.mk x
  let q : B.parabolic F.Carrier := cosetParabolic (B := B) c
  refine ⟨(q : GeneralLinear N F.Carrier)⁻¹ * x, ?_⟩
  obtain ⟨_, k, hk, h⟩ := (exists_parabolic_mul_maximalCompact T B c.out).choose_spec
  change c.out = (q : GeneralLinear N F.Carrier) * k at h
  have hx : c.out⁻¹ * x ∈ maximalCompact T N :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' c)
  have hq : (q : GeneralLinear N F.Carrier)⁻¹ * c.out = k := by
    rw [h, inv_mul_cancel_left]
  rw [show (q : GeneralLinear N F.Carrier)⁻¹ * x =
      ((q : GeneralLinear N F.Carrier)⁻¹ * c.out) * (c.out⁻¹ * x) by group, hq]
  exact mul_mem hk hx

private theorem cosetParabolic_mul_compactFactor (x : GeneralLinear N F.Carrier) :
    (cosetParabolic (B := B) (QuotientGroup.mk x : GeneralLinear N F.Carrier ⧸ maximalCompact T N) :
      GeneralLinear N F.Carrier) * (cosetCompactFactor (B := B) (T := T) x : GeneralLinear N F.Carrier) =
        x := mul_inv_cancel_left _ _

private def cosetDeterminants (e : Fin B.length ≃ ι)
    (c : GeneralLinear N F.Carrier ⧸ maximalCompact T N) : ι → F.Carrierˣ :=
  fun i => determinant (B.leviProjection F.Carrier (cosetParabolic c) (e.symm i))

variable (π : Blocks.{uF, uV} T B)

/-- Right translation by `g` on the compact chart, using one parabolic factor
per coset modulo the maximal compact subgroup. It is defined on all chart
functions and agrees with right translation on the restrictions of sections. -/
def compactChartTranslation (e : Fin B.length ≃ ι) (g : GeneralLinear N F.Carrier)
    (χ : ParameterCharacter T ι) : CompactChart T B π →ₗ[ℂ] CompactChart T B π := by
  let := T.topology
  let x (k : maximalCompact T N) := (k : GeneralLinear N F.Carrier) * g
  let c (k : maximalCompact T N) : GeneralLinear N F.Carrier ⧸ maximalCompact T N :=
    QuotientGroup.mk (x k)
  exact
    { toFun := fun v k => (χ.val (cosetDeterminants e (c k)) : ℂ) •
        inducingAction π 0 (cosetParabolic (c k)) (v (cosetCompactFactor (B := B) (x k)))
      map_add' := fun v w => by
        funext k
        simp only [Pi.add_apply, map_add, smul_add]
      map_smul' := fun a v => by
        funext k
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
        exact smul_comm _ _ _ }

/-- At a complex parameter, the compact chart translation intertwines restriction
with the action on the corresponding induced representation. -/
theorem compactChartTranslation_parameterPoint [Fintype ι] (e : Fin B.length ≃ ι)
    (g : GeneralLinear N F.Carrier) (s : ι → ℂ)
    (f : induced T B π (fun k => s (e k))) :
    letI := T.topology
    compactChartTranslation π e g (parameterPoint T s) (compactRestriction f) =
      compactRestriction ((induced T B π (fun k => s (e k))).representation g f) := by
  let := T.topology
  funext k
  let x := (k : GeneralLinear N F.Carrier) * g
  let c : GeneralLinear N F.Carrier ⧸ maximalCompact T N := QuotientGroup.mk x
  let q : B.parabolic F.Carrier := cosetParabolic c
  let k₀ : maximalCompact T N := cosetCompactFactor (B := B) x
  have hx : (q : GeneralLinear N F.Carrier) * (k₀ : GeneralLinear N F.Carrier) = x :=
    cosetParabolic_mul_compactFactor x
  change ((parameterCharacter T s (cosetDeterminants e c) : ℂˣ) : ℂ) •
      inducingAction π 0 q (inducedEval f k₀) = inducedEval f x
  rw [← hx, inducedEval_parabolic_mul,
    inducingAction_eq (π := π) 0 (fun k => s (e k)) q, LinearMap.smul_apply]
  have hχ :
      parameterCharacter T s (cosetDeterminants e c) =
        parabolicTwist T B (fun k => s (e k) - (0 : Fin B.length → ℂ) k) q := by
    change (∏ i : ι, T.unramifiedCharacter
        (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos (s i))
        (determinant (B.leviProjection F.Carrier q (e.symm i)))) =
      ∏ k, T.determinantComplexPower (B.size k) (s (e k) - 0)
        (B.leviProjection F.Carrier q k)
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Equiv.symm_apply_apply, sub_zero]
    rfl
  rw [hχ]

/-- For each group element, the compact chart translation is vectorwise polynomial
in the unramified character. The compact set `K g` meets finitely many cosets
of the open subgroup `K`. Each coset contributes one character evaluation. -/
theorem compactChartTranslation_polynomial (e : Fin B.length ≃ ι) (g : GeneralLinear N F.Carrier) :
    letI := T.topology
    IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T ι))
      (fun χ => compactChartTranslation π e g χ.val) := by
  classical
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearTopologicalGroup N
  let : CompactSpace (maximalCompact T N) :=
    isCompact_iff_compactSpace.mp (GeneralLinearGroup.isCompact_integralSubgroup _ _ T.isCompact_integers)
  let : DiscreteTopology (GeneralLinear N F.Carrier ⧸ maximalCompact T N) :=
    QuotientGroup.discreteTopology (maximalCompactOpen T (N := N)).isOpen
  intro v
  let x (k : maximalCompact T N) := (k : GeneralLinear N F.Carrier) * g
  let c (k : maximalCompact T N) : GeneralLinear N F.Carrier ⧸ maximalCompact T N :=
    QuotientGroup.mk (x k)
  have hc : Continuous c := QuotientGroup.continuous_mk.comp (continuous_subtype_val.mul_const g)
  let R := Set.range c
  let : Fintype R := ((isCompact_range hc).finite_of_discrete).fintype
  let b (a : R) := unramifiedEvaluationRegular (parameterNorms T ι) (cosetDeterminants e a.val)
  let w (a : R) : CompactChart T B π := fun k =>
    if c k = a.val then
      inducingAction π 0 (cosetParabolic (c k)) (v (cosetCompactFactor (B := B) (x k)))
    else 0
  have hsum := IsPolynomialOn.sum Finset.univ
    (f := fun a (χ : (Set.univ : Set (ParameterCharacter T ι))) => (b a).val χ.val • w a)
    (fun a _ => (isPolynomialOn_const (w a)).regular_smul (b a))
  convert hsum using 1
  funext χ k
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single_of_mem (⟨c k, Set.mem_range_self k⟩ : R) (Finset.mem_univ _)]
  · simp only [w, ↓reduceIte]
    rfl
  · intro a _ ha
    have ha' : c k ≠ a.val := fun h => ha (Subtype.ext h.symm)
    simp [w, ha']

end Langlands.NormalizedIntertwining
