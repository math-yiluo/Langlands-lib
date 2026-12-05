import Langlands.BaseChange.SubfieldOrbitalDescent
import Langlands.BaseChange.SubfieldCommutantParahoric
import Langlands.BaseChange.SubfieldCommutantTopology
import Langlands.BaseChange.WeightedOrbitalEquiv

/-! # Waldspurger VI 4 on `GL_{n'}(E)`

Let `F` be a finite extension of `ℚ_p`, `E/F` a finite extension acting `F`-linearly on `F^n`
with `E^×` normalizing the composition chain of `(f, …, f)`, and `G'` the group of `E`-linear
elements of `GL_n(F)` (`subfieldCommutant`). In the situation of Waldspurger's lemma VI 4 with
`f` dividing every block size of `α`, this module identifies `G'` with `GL_{n'}(E)` as a
topological group by an isomorphism `θ` given by matrices in an `E`-basis adapted to the chain of
`α^e`, and writes the weighted orbital integral on `GL_n(F)` of the characteristic function of
`ζ^{ν s} I_{α^e}` at `θ⁻¹ γ_E` as `mes(I_{α^e}) / mes(J0 E (blkOf α'))` times the weighted
orbital integral at `γ_E` on `GL_{n'}(E)` of the characteristic function of `δ J0 E (blkOf α')`.
It combines `SubfieldOrbitalDescent` (the descent to `G'`), `SubfieldCommutantParahoric`
(the coordinates `θ` and the shape `α'`), `SubfieldCommutantTopology` (continuity of `θ`) and
`WeightedOrbitalEquiv` (the change of variables along `θ`). See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open ValuativeRel IsLocalRing Langlands.BushnellKutzko Langlands.Unramified Langlands.GeneralLinear
open Langlands.BushnellKutzko.SplitTypeJacquet
open MeasureTheory _root_.Topology Langlands.QuotientIntegration Langlands.TraceFormula
open SubfieldCommutantGroup SubfieldOrbitalDescent

universe u v

namespace SubfieldOrbitalReduction

section Scalar

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {n : ℕ}
  [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]

/-- Multiplication by `δ ∈ E^×`, as an element of `subfieldCommutant F E n`. -/
def subfieldScalar (δ : Eˣ) : subfieldCommutant F E n :=
  ⟨Matrix.GeneralLinearGroup.toLin.symm (subfieldUnits F E (Fin n → F) δ), by
    rw [mem_subfieldCommutant_iff, MulEquiv.apply_symm_apply]
    intro x
    exact (Commute.all x δ).map (subfieldUnits F E (Fin n → F))⟩

theorem coe_subfieldScalar (δ : Eˣ) :
    ((subfieldScalar (F := F) (n := n) δ : subfieldCommutant F E n) : GL (Fin n) F) =
      Matrix.GeneralLinearGroup.toLin.symm (subfieldUnits F E (Fin n → F) δ) := rfl

/-- `δ ∈ E^×` is central in `subfieldCommutant F E n`. -/
theorem subfieldScalar_commute (δ : Eˣ) (g : subfieldCommutant F E n) :
    Commute (subfieldScalar δ) g := by
  have h := ((mem_subfieldCommutant_iff (g : GL (Fin n) F)).1 g.2 δ).eq
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.toLin.injective
  change Matrix.GeneralLinearGroup.toLin
      (Matrix.GeneralLinearGroup.toLin.symm (subfieldUnits F E (Fin n → F) δ) *
        (g : GL (Fin n) F)) =
    Matrix.GeneralLinearGroup.toLin ((g : GL (Fin n) F) *
      Matrix.GeneralLinearGroup.toLin.symm (subfieldUnits F E (Fin n → F) δ))
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply, h]

/-- The image of `δ ∈ E^×` under an isomorphism of `subfieldCommutant F E n` with a group `H`
is central in `H`. -/
theorem commute_map_subfieldScalar {H : Type*} [Group H] (θ : subfieldCommutant F E n ≃* H)
    (δ : Eˣ) (y : H) : Commute (θ (subfieldScalar δ)) y := by
  rw [← θ.apply_symm_apply y]
  exact (subfieldScalar_commute δ (θ.symm y)).map θ

/-- `δ ∈ E^×`, as an `E`-linear map, is multiplication by `δ`. -/
theorem subfieldLinearMap_subfieldScalar (δ : Eˣ) (v : Fin n → F) :
    subfieldLinearMap (subfieldScalar (F := F) (n := n) δ) v = (δ : E) • v := by
  show ((Matrix.GeneralLinearGroup.toLin
      ((subfieldScalar (F := F) (n := n) δ : subfieldCommutant F E n) : GL (Fin n) F) :
        LinearMap.GeneralLinearGroup F (Fin n → F)) : (Fin n → F) →ₗ[F] (Fin n → F)) v = _
  rw [coe_subfieldScalar, MulEquiv.apply_symm_apply]
  rfl

/-- If `θ` sends every `g ∈ subfieldCommutant F E n` to its matrix in an `E`-basis `B`, then `θ`
sends `δ ∈ E^×` to the scalar matrix `δ`. -/
theorem matrix_subfieldScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι E (Fin n → F)) (θ : subfieldCommutant F E n →* GL ι E)
    (hθ : ∀ g, Matrix.toLin B B (θ g : Matrix ι ι E) = subfieldLinearMap g) (δ : Eˣ) :
    ((θ (subfieldScalar δ) : GL ι E) : Matrix ι ι E) = Matrix.scalar ι (δ : E) := by
  apply (Matrix.toLin B B).injective
  rw [hθ, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, map_smul, Matrix.toLin_one]
  refine LinearMap.ext fun v => ?_
  rw [subfieldLinearMap_subfieldScalar]
  rfl

/-- A character of `GL_n(F)` trivial on the centralizer of `γ ∈ subfieldCommutant F E n` is
trivial, restricted to `subfieldCommutant F E n`, on the centralizer of `γ` there. -/
theorem comp_subtype_eq_one_of_mem_centralizer (γ : subfieldCommutant F E n)
    (ω : GL (Fin n) F →* Circle)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin n) F))
      ((subfieldCommutant F E n).subtype γ), ω c = 1)
    (c : subfieldCommutant F E n)
    (hc : c ∈ twistedCentralizer (MonoidHom.id (subfieldCommutant F E n)) γ) :
    (ω.comp (subfieldCommutant F E n).subtype) c = 1 := by
  apply hω
  rw [mem_twistedCentralizer, MonoidHom.id_apply]
  have h : c⁻¹ * γ * c = γ := hc
  calc ((subfieldCommutant F E n).subtype c)⁻¹ * (subfieldCommutant F E n).subtype γ *
        (subfieldCommutant F E n).subtype c =
      (subfieldCommutant F E n).subtype (c⁻¹ * γ * c) := by
        simp only [map_mul, map_inv]
    _ = (subfieldCommutant F E n).subtype γ := by rw [h]

/-- A character of `GL_n(F)` trivial on the centralizer of `θ⁻¹ γ_E`, pulled back along an
isomorphism `θ : subfieldCommutant F E n ≃ₜ* H`, is trivial on the centralizer of `γ_E` in
`H`. -/
theorem comp_symm_eq_one_of_mem_centralizer [TopologicalSpace F]
    {H : Type*} [Group H] [TopologicalSpace H] (θ : subfieldCommutant F E n ≃ₜ* H) (γE : H)
    (ω : GL (Fin n) F →* Circle)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin n) F))
      ((subfieldCommutant F E n).subtype (θ.symm γE)), ω c = 1) :
    ∀ c ∈ twistedCentralizer (MonoidHom.id H) γE,
      ((ω.comp (subfieldCommutant F E n).subtype).comp (θ.symm : H →* subfieldCommutant F E n))
        c = 1 :=
  WeightedOrbitalEquiv.comp_eq_one_of_mem_centralizer θ.symm γE _
    (comp_subtype_eq_one_of_mem_centralizer (θ.symm γE) ω hω)

end Scalar

section Padic

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {r : ℕ}
  (E : Type v) [Field E] [Algebra F.Carrier E] [FiniteDimensional F.Carrier E]
  [Module E (Fin (r + 1) → F.Carrier)] [IsScalarTower F.Carrier E (Fin (r + 1) → F.Carrier)]

local notation "K" => F.Carrier
local notation "O" => F.canonicalTopologicalData.Integers
local notation "S" => subfieldIntegers F.Carrier E
local notation "V" => (Fin (r + 1) → F.Carrier)
local notation "M" => subfieldUnits K E V
local notation "G'" => subfieldCommutant K E (r + 1)

open Classical in
/-- **Waldspurger VI 4 on `GL_{n'}(E)`.** Let `θ : G' ≃ₜ* GL_{n'}(E)` be an isomorphism of
topological groups under which `J0 F (blkOf α^e) ∩ G'` corresponds to `J0 E (blkOf α')`, and let
`f` divide every block size of `α`. In the situation of
`SubfieldOrbitalDescent.weightedOrbitalIntegral_rotationCosetIndicator` at `γ = θ⁻¹ γ_E`, with a
left invariant measure `μ'` on `GL_{n'}(E)` (finite on compact sets, positive on open sets), a
right invariant measure `μT'` on the centralizer of `γ_E` corresponding to `μS` under `θ⁻¹`, and
a compatible quotient measure `νT'`, the weighted orbital integral of the characteristic function
of `ζ^{ν s} J0 F (blkOf α^e)` at `γ` is `μG(J0 F (blkOf α^e)) / μ'(J0 E (blkOf α'))` times the
`ω ∘ θ⁻¹`-weighted orbital integral at `γ_E` of the characteristic function of
`θ(δ) J0 E (blkOf α')`. -/
theorem weightedOrbitalIntegral_rotationCosetIndicator_eq
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [MeasurableSpace (GL (Fin (r + 1)) K)] [BorelSpace (GL (Fin (r + 1)) K)]
    {μG : Measure (GL (Fin (r + 1)) K)} [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
    {n' : ℕ} [MeasurableSpace (GL (Fin n') E)] [BorelSpace (GL (Fin n') E)]
    {μ' : Measure (GL (Fin n') E)} [μ'.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ'] [μ'.IsOpenPosMeasure]
    {π : O} (hπ : Irreducible π) {ϖ : S} (hϖ : Irreducible ϖ)
    (δ : Eˣ) (ν : ℤ) (b a : Sˣ)
    (hδ : δ = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν)
    (ha : δ ^ (subfieldRamificationIndex K E : ℤ) * baseIntegerUnit E hπ.ne_zero ^ (-ν) =
      subfieldIntegerUnits E a)
    (haRes : Algebra.adjoin O {residue S (a : S)} = ⊤)
    (hCop : Int.gcd ν (subfieldRamificationIndex K E : ℤ) = 1)
    (hTame : Nat.Coprime p (subfieldRamificationIndex K E))
    (γ' : GeneralLinear (r + 1) O)
    (hLower : ∀ i j : Fin (r + 1), j < i → γ'.val i j ∈ maximalIdeal O)
    (hDiagonal : ∀ i, γ'.val i i - 1 ∈ maximalIdeal O)
    (hγ'E : Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ' ∈ G')
    (D : BlockShape (r + 1)) (hD : ∀ j, D.size j = subfieldResidueDegree K E)
    (hDE : ∀ x : Eˣ, M x ∈ (compositionChain hπ D).stabilizer)
    {s : ℕ} (α : BlockShape s) (hN : subfieldRamificationIndex K E * s = r + 1)
    (hdiv : ∀ i, subfieldResidueDegree K E ∣ α.size i)
    (θ : G' ≃ₜ* GL (Fin n') E) (α' : BlockShape n')
    (hθJ : ∀ g : G', (g : GL (Fin (r + 1)) K) ∈
        J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)) ↔
      θ g ∈ J0 E (blkOf α'))
    (γE : GL (Fin n') E)
    (hγ : ((θ.symm γE : G') : GL (Fin (r + 1)) K) = Matrix.GeneralLinearGroup.toLin.symm (M δ *
      Matrix.GeneralLinearGroup.toLin
        (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')))
    (hreg : (((θ.symm γE : G') : GL (Fin (r + 1)) K) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) K).charpoly.Separable)
    [MeasurableSpace (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype (θ.symm γE)))]
    [BorelSpace (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype (θ.symm γE)))]
    {μS : Measure (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype (θ.symm γE)))}
    [μS.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μS] [μS.IsOpenPosMeasure]
    {μT' : Measure (twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γE)}
    [μT'.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT'] [μT'.IsOpenPosMeasure]
    (hmap : μS.map Subtype.val = μT'.map
      fun t : twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γE =>
        ((θ.symm t.1 : G') : GL (Fin (r + 1)) K))
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype (θ.symm γE))))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype (θ.symm γE))))]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γE))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γE))]
    {νS : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype (θ.symm γE))))}
    (hνS : IsCompatible (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype (θ.symm γE))) μG μS νS)
    {νT' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γE))}
    (hνT' : IsCompatible (twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γE) μ' μT' νT')
    (ω : GL (Fin (r + 1)) K →* Circle) (hωc : Continuous ω)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype (θ.symm γE)), ω c = 1)
    (hωK : ∀ κ ∈ J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)),
      ω κ = 1)
    (hint : Integrable (weightedOrbitFunction ω ((subfieldCommutant K E (r + 1)).subtype (θ.symm γE)) hω
      (rotationCosetIndicator hπ (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)
        (ν * s))) νS) :
    weightedOrbitalIntegral ω ((subfieldCommutant K E (r + 1)).subtype (θ.symm γE)) hω νS
        (rotationCosetIndicator hπ (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)
          (ν * s)) =
      ((μG (J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)))).toReal /
          (μ' (J0 E (blkOf α'))).toReal : ℝ) •
        weightedOrbitalIntegral ((ω.comp (subfieldCommutant K E (r + 1)).subtype).comp (θ.symm : GL (Fin n') E →* G')) γE
          (comp_symm_eq_one_of_mem_centralizer θ γE ω hω) νT'
          (fun y => if (θ (subfieldScalar δ))⁻¹ * y ∈ J0 E (blkOf α') then 1 else 0) := by
  set C := repeatShape α (subfieldRamificationIndex K E) (r + 1) hN with hC
  have hωH := comp_subtype_eq_one_of_mem_centralizer (θ.symm γE) ω hω
  let _ : MeasurableSpace G' := borel _
  have : BorelSpace G' := ⟨rfl⟩
  let _ : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G') (θ.symm γE))) :=
    borel _
  have : BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G') (θ.symm γE))) := ⟨rfl⟩
  -- the measures on `G'`
  set μH : Measure G' := μ'.map θ.symm with hμH
  have : μH.IsMulLeftInvariant :=
    isMulLeftInvariant_map ((θ.symm : GL (Fin n') E →* G') : GL (Fin n') E →ₙ* G')
      θ.symm.continuous.measurable θ.symm.surjective
  have : IsFiniteMeasureOnCompacts μH := Measure.IsFiniteMeasureOnCompacts.map μ' θ.symm.toHomeomorph
  have : μH.IsOpenPosMeasure := θ.symm.continuous.isOpenPosMeasure_map θ.symm.surjective
  set c := WeightedOrbitalEquiv.centralizerEquiv θ.symm γE with hc
  set μT := μT'.map c with hμT
  have : μT.IsMulRightInvariant := isMulRightInvariant_map c μT'
  have : IsFiniteMeasureOnCompacts μT := Measure.IsFiniteMeasureOnCompacts.map μT' c.toHomeomorph
  have : μT.IsOpenPosMeasure := c.continuous.isOpenPosMeasure_map c.surjective
  have hνT : IsCompatible (twistedCentralizer (MonoidHom.id G') (θ.symm γE)) μH μT
      (νT'.map (WeightedOrbitalEquiv.quotientEquiv θ.symm γE)) :=
    WeightedOrbitalEquiv.isCompatible_map θ.symm γE μ' μT' νT' hνT'
  have hmapT : μS.map Subtype.val = μT.map fun t :
      twistedCentralizer (MonoidHom.id G') (θ.symm γE) => (subfieldCommutant K E (r + 1)).subtype t := by
    have hg : Measurable fun t : twistedCentralizer (MonoidHom.id G') (θ.symm γE) =>
        (subfieldCommutant K E (r + 1)).subtype t :=
      (continuous_subtype_val.comp continuous_subtype_val).measurable
    have hcm : Measurable (c : twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γE →
        twistedCentralizer (MonoidHom.id G') (θ.symm γE)) := c.continuous.measurable
    rw [hmap, hμT, Measure.map_map hg hcm]
    rfl
  have hSOD := weightedOrbitalIntegral_rotationCosetIndicator F E hπ hϖ δ ν b a hδ ha haRes
    hCop hTame γ' hLower hDiagonal hγ'E D hD hDE α hN (θ.symm γE) hγ hreg hmapT hνS hνT ω hωc
    hω hωH hωK hint
  rw [hSOD, ite_eq_left_of_eq_true _ _ (eq_true hdiv), ← hC]
  obtain ⟨_, hWOE⟩ := WeightedOrbitalEquiv.integrable_and_weightedOrbitalIntegral_map θ.symm γE
    (ω.comp (subfieldCommutant K E (r + 1)).subtype) hωH νT' (fun x : G' => rotationCosetIndicator hπ C (ν * s) x)
  rw [hWOE]
  congr 1
  · -- the volume factor
    have hmeas : MeasurableSet ((J0 K (blkOf C)).comap (subfieldCommutant K E (r + 1)).subtype : Set G') :=
      ((isOpen_J0 hπ C).preimage continuous_subtype_val).measurableSet
    have hθm : Measurable (θ.symm : GL (Fin n') E → G') := θ.symm.continuous.measurable
    have hset : (θ.symm : GL (Fin n') E → G') ⁻¹'
        ((J0 K (blkOf C)).comap (subfieldCommutant K E (r + 1)).subtype : Set G') =
        J0 E (blkOf α') := by
      ext y
      simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_comap, Subgroup.coe_subtype]
      rw [hθJ, ContinuousMulEquiv.apply_symm_apply]
    rw [hμH, Measure.map_apply hθm hmeas, hset]
  · -- the integrand
    unfold weightedOrbitalIntegral
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      simp only [weightedOrbitFunction_mk, Function.comp_apply]
      congr 1
      set γ'G : G' := ⟨_, hγ'E⟩ with hγ'G
      have hγG : θ.symm γE = subfieldScalar δ * γ'G := by
        apply Subtype.ext
        rw [hγ, Subgroup.coe_mul, coe_subfieldScalar, map_mul, MulEquiv.symm_apply_apply]
      have hconj : θ.symm (x⁻¹ * γE * x) = (θ.symm x)⁻¹ * θ.symm γE * θ.symm x := by
        rw [map_mul, map_mul, map_inv]
      rw [hconj, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hγ,
        rotationCosetIndicator_conj_eq_of_dvd F E hπ hϖ δ ν b hδ D hD hDE α hN hdiv _
          (θ.symm x).2]
      have hiff : (θ.symm x : GL (Fin (r + 1)) K)⁻¹ *
            Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ' *
            (θ.symm x : GL (Fin (r + 1)) K) ∈ J0 K (blkOf C) ↔
          (θ (subfieldScalar δ))⁻¹ * (x⁻¹ * γE * x) ∈ J0 E (blkOf α') := by
        have h1 := hθJ ((θ.symm x)⁻¹ * γ'G * θ.symm x)
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv] at h1
        rw [h1, map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
        have hγE : γE = θ (subfieldScalar δ) * θ γ'G := by
          rw [← map_mul, ← hγG, ContinuousMulEquiv.apply_symm_apply]
        rw [hγE]
        have hcomm : Commute (θ (subfieldScalar δ)) x⁻¹ :=
          commute_map_subfieldScalar θ.toMulEquiv δ x⁻¹
        have hcomm' : (θ (subfieldScalar δ))⁻¹ * (x⁻¹ * (θ (subfieldScalar δ) * θ γ'G) * x) =
            x⁻¹ * θ γ'G * x := by
          rw [← mul_assoc x⁻¹, ← hcomm.eq]
          group
        rw [hcomm']
      exact if_congr hiff rfl rfl

end Padic

end SubfieldOrbitalReduction

open SubfieldOrbitalReduction

section Summary

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

open Classical in
/-- **Waldspurger VI 4 on `GL_{n'}(E)`.** Let `F` be a finite extension of `ℚ_p` with uniformizer
`π`, and `E/F` a finite extension with ramification index `e` and residue degree `f`, carrying
its `F`-module topology and a structure of non-archimedean local field whose integer ring is
identified by `φ` with the integral closure of `𝒪_F` in `E`. Let `E` act `F`-linearly on `F^n`
(`n = r + 1`) so that `E^×` normalizes the composition chain of the shape `(f, …, f)`, and let `α`
be a block shape of `s` with `e s = n` all of whose block sizes are divisible by `f`. Then there
are an isomorphism of topological groups `θ : G' → GL_{n'}(E)` (`G'` the `E`-linear elements of
`GL_n(F)`, `n' = dim_E F^n`) and a block shape `α'` of `n'` such that:

* `α'` has as many blocks as `α` and `f α'_i = α_i`;
* `g ∈ G'` lies in `I_{α^e} = J0 F (blkOf α^e)` exactly when `θ g ∈ J0 E (blkOf α')`;
* `det_F g = N_{E/F}(det_E (θ g))` for `g ∈ G'`;
* `θ` sends `δ ∈ E^×` to the scalar matrix `δ`;
* in the situation of Waldspurger VI 3 (`ϖ` a uniformizer of `E`, `δ = b ϖ^ν` with `b` a unit,
  `δ^e π^{-ν}` a unit `a` whose residue generates the residue field of `E` over that of `F`,
  `gcd(ν, e) = 1`, `p ∤ e`, and `γ'` integral with entries below the diagonal in the maximal
  ideal and diagonal entries `≡ 1`), with `γ'` `E`-linear, for every `γ_E ∈ GL_{n'}(E)` with
  `θ⁻¹ γ_E = δ γ'` of separable characteristic polynomial, all left invariant measures `μG` on
  `GL_n(F)` and `μ'` on `GL_{n'}(E)` (finite on compact sets, `μ'` positive on open sets), right
  invariant measures `μS` on the centralizer of `θ⁻¹ γ_E` in `GL_n(F)` and `μT'` on the
  centralizer of `γ_E` in `GL_{n'}(E)` that correspond under `θ⁻¹`, compatible quotient measures
  `νS`, `νT'`, and every continuous character `ω` of `GL_n(F)` trivial on the centralizer and on
  `I_{α^e}`: if the orbit integrand on `GL_n(F)` is integrable, the `ω`-weighted orbital integral
  at `θ⁻¹ γ_E` of the characteristic function of `ζ^{ν s} I_{α^e}` equals
  `μG(I_{α^e}) / μ'(J0 E (blkOf α'))` times the `ω ∘ θ⁻¹`-weighted orbital integral at `γ_E` of
  the characteristic function of `δ J0 E (blkOf α')`. -/
def SubfieldOrbitalReductionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)
    (E : Type v) [Field E] [Algebra F.Carrier E] [FiniteDimensional F.Carrier E]
    [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F.Carrier E]
    [ValuativeRel E] [IsNonarchimedeanLocalField E]
    (φ : subfieldIntegers F.Carrier E ≃+* 𝒪[E]),
    (∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a) →
    ∀ [Module E (Fin (r + 1) → F.Carrier)] [IsScalarTower F.Carrier E (Fin (r + 1) → F.Carrier)]
      (π : F.canonicalTopologicalData.Integers) (hπ : Irreducible π)
      (D : BlockShape (r + 1)), (∀ j, D.size j = subfieldResidueDegree F.Carrier E) →
      (∀ x : Eˣ, subfieldUnits F.Carrier E (Fin (r + 1) → F.Carrier) x ∈
        (compositionChain hπ D).stabilizer) →
      ∀ (s : ℕ) (α : BlockShape s) (hN : subfieldRamificationIndex F.Carrier E * s = r + 1),
      (∀ i, subfieldResidueDegree F.Carrier E ∣ α.size i) →
      ∃ (θ : subfieldCommutant F.Carrier E (r + 1) ≃ₜ*
          GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)
        (α' : BlockShape (Module.finrank E (Fin (r + 1) → F.Carrier))),
        α'.length = α.length ∧
        (∀ (i : Fin α'.length) (j : Fin α.length), (i : ℕ) = j →
          subfieldResidueDegree F.Carrier E * α'.size i = α.size j) ∧
        (∀ g : subfieldCommutant F.Carrier E (r + 1),
          (g : GL (Fin (r + 1)) F.Carrier) ∈
              J0 F.Carrier (blkOf (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN)) ↔
            θ g ∈ J0 E (blkOf α')) ∧
        (∀ g : subfieldCommutant F.Carrier E (r + 1),
          Matrix.GeneralLinearGroup.det (g : GL (Fin (r + 1)) F.Carrier) =
            Units.map (Algebra.norm F.Carrier : E →* F.Carrier)
              (Matrix.GeneralLinearGroup.det (θ g))) ∧
        (∀ δ : Eˣ, ((θ (subfieldScalar δ) : GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E) :
            Matrix (Fin (Module.finrank E (Fin (r + 1) → F.Carrier)))
              (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E) =
          Matrix.scalar (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) (δ : E)) ∧
        ∀ (ϖ : subfieldIntegers F.Carrier E) (hϖ : Irreducible ϖ)
          (δ : Eˣ) (ν : ℤ) (b a : (subfieldIntegers F.Carrier E)ˣ),
        δ = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν →
        δ ^ (subfieldRamificationIndex F.Carrier E : ℤ) * baseIntegerUnit E hπ.ne_zero ^ (-ν) =
          subfieldIntegerUnits E a →
        Algebra.adjoin F.canonicalTopologicalData.Integers
          {residue (subfieldIntegers F.Carrier E) (a : subfieldIntegers F.Carrier E)} = ⊤ →
        Int.gcd ν (subfieldRamificationIndex F.Carrier E : ℤ) = 1 →
        Nat.Coprime p (subfieldRamificationIndex F.Carrier E) →
        ∀ (γ' : GeneralLinear (r + 1) F.canonicalTopologicalData.Integers),
        (∀ i j : Fin (r + 1), j < i →
          γ'.val i j ∈ maximalIdeal F.canonicalTopologicalData.Integers) →
        (∀ i, γ'.val i i - 1 ∈ maximalIdeal F.canonicalTopologicalData.Integers) →
        Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ' ∈
          subfieldCommutant F.Carrier E (r + 1) →
        ∀ γE : GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E,
        ((θ.symm γE : subfieldCommutant F.Carrier E (r + 1)) : GL (Fin (r + 1)) F.Carrier) =
          Matrix.GeneralLinearGroup.toLin.symm
            (subfieldUnits F.Carrier E (Fin (r + 1) → F.Carrier) δ *
              Matrix.GeneralLinearGroup.toLin
                (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')) →
        (((θ.symm γE : subfieldCommutant F.Carrier E (r + 1)) : GL (Fin (r + 1)) F.Carrier) :
          Matrix (Fin (r + 1)) (Fin (r + 1)) F.Carrier).charpoly.Separable →
        ∀ [MeasurableSpace (GL (Fin (r + 1)) F.Carrier)] [BorelSpace (GL (Fin (r + 1)) F.Carrier)]
          [MeasurableSpace (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)]
          [BorelSpace (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)]
          (μG : Measure (GL (Fin (r + 1)) F.Carrier)) [μG.IsMulLeftInvariant]
          [IsFiniteMeasureOnCompacts μG]
          (μ' : Measure (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E))
          [μ'.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ'] [μ'.IsOpenPosMeasure]
          [MeasurableSpace (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
            ((subfieldCommutant F.Carrier E (r + 1)).subtype (θ.symm γE)))]
          [BorelSpace (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
            ((subfieldCommutant F.Carrier E (r + 1)).subtype (θ.symm γE)))]
          (μS : Measure (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
            ((subfieldCommutant F.Carrier E (r + 1)).subtype (θ.symm γE))))
          [μS.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μS] [μS.IsOpenPosMeasure]
          (μT' : Measure (twistedCentralizer
            (MonoidHom.id (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)) γE))
          [μT'.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT'] [μT'.IsOpenPosMeasure],
        μS.map Subtype.val = μT'.map (fun t : twistedCentralizer
            (MonoidHom.id (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)) γE =>
          ((θ.symm t.1 : subfieldCommutant F.Carrier E (r + 1)) : GL (Fin (r + 1)) F.Carrier)) →
        ∀ [MeasurableSpace (LeftQuotient
            (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
              ((subfieldCommutant F.Carrier E (r + 1)).subtype (θ.symm γE))))]
          [BorelSpace (LeftQuotient
            (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
              ((subfieldCommutant F.Carrier E (r + 1)).subtype (θ.symm γE))))]
          [MeasurableSpace (LeftQuotient (twistedCentralizer
            (MonoidHom.id (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)) γE))]
          [BorelSpace (LeftQuotient (twistedCentralizer
            (MonoidHom.id (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)) γE))]
          (νS : Measure (LeftQuotient
            (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
              ((subfieldCommutant F.Carrier E (r + 1)).subtype (θ.symm γE)))))
          (νT' : Measure (LeftQuotient (twistedCentralizer
            (MonoidHom.id (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)) γE))),
        IsCompatible (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
          ((subfieldCommutant F.Carrier E (r + 1)).subtype (θ.symm γE))) μG μS νS →
        IsCompatible (twistedCentralizer
          (MonoidHom.id (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)) γE)
          μ' μT' νT' →
        ∀ (ω : GL (Fin (r + 1)) F.Carrier →* Circle), Continuous ω →
        ∀ (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
            ((subfieldCommutant F.Carrier E (r + 1)).subtype (θ.symm γE)), ω c = 1),
        (∀ κ ∈ J0 F.Carrier
            (blkOf (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN)),
          ω κ = 1) →
        Integrable (weightedOrbitFunction ω
          ((subfieldCommutant F.Carrier E (r + 1)).subtype (θ.symm γE)) hω
          (rotationCosetIndicator hπ
            (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN) (ν * s))) νS →
        weightedOrbitalIntegral ω ((subfieldCommutant F.Carrier E (r + 1)).subtype (θ.symm γE))
            hω νS (rotationCosetIndicator hπ
              (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN) (ν * s)) =
          ((μG (J0 F.Carrier (blkOf
              (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN)))).toReal /
            (μ' (J0 E (blkOf α'))).toReal : ℝ) •
            weightedOrbitalIntegral
              ((ω.comp (subfieldCommutant F.Carrier E (r + 1)).subtype).comp
                (θ.symm : GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E →*
                  subfieldCommutant F.Carrier E (r + 1)))
              γE (comp_symm_eq_one_of_mem_centralizer θ γE ω hω) νT'
              (fun y => if (θ (subfieldScalar δ))⁻¹ * y ∈ J0 E (blkOf α') then 1 else 0)

theorem subfieldOrbitalReduction : SubfieldOrbitalReductionStatement.{u, v} := by
  intro p _ F r E _ _ _ _ _ _ _ _ φ hφ _ _ π hπ D hD hDE s α hN hdiv
  have hE := SubfieldParahoricFactorization.subfieldUnits_mem_stabilizer_repeatShape hπ D hD hDE
    α hN hdiv
  obtain ⟨θ0, α', hlen, hsize, hJ, hdet, B, hB⟩ :=
    subfieldCommutantParahoric.2 F.Carrier E φ hφ π hπ r s α hN hE
  refine ⟨SubfieldCommutantTopology.continuousMulEquivOfToLin F.Carrier B θ0 hB, α', hlen, hsize,
    hJ, hdet, fun δ => matrix_subfieldScalar B θ0.toMonoidHom hB δ, ?_⟩
  intro ϖ hϖ δ ν b a hδ ha haRes hCop hTame γ' hLower hDiagonal hγ'E γE hγ hreg _ _ _ _ μG _ _
    μ' _ _ _ _ _ μS _ _ _ μT' _ _ _ hmap _ _ _ _ νS νT' hνS hνT' ω hωc hω hωK hint
  exact weightedOrbitalIntegral_rotationCosetIndicator_eq F E hπ hϖ δ ν b a hδ ha haRes hCop
    hTame γ' hLower hDiagonal hγ'E D hD hDE α hN hdiv _ α' hJ γE hγ hreg hmap hνS hνT' ω hωc hω
    hωK hint

end Summary

end Langlands.BaseChange
