import Langlands.BaseChange.ParahoricRotationCoset
import Langlands.BaseChange.SubfieldCommutantGroup
import Langlands.Analysis.Local.WeightedOrbitalSubgroupDescent
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.BushnellKutzko.SimpleTypeTopology
import Langlands.Group.GL.LocalFieldTopology

/-! # The lemma of Waldspurger VI 4: orbital integrals of `1_{ζ^{ν s} I_{α^e}}` on `E`-linear groups

Let `F` be a finite extension of `ℚ_p` and `E/F` a finite extension acting `F`-linearly on
`F^n`, `n = e s` with `e` the ramification index of `E/F`, and let `G'` be the closed subgroup
of `E`-linear elements of `GL_n(F)` (`subfieldCommutant`, from `SubfieldCommutantGroup`). In the
situation of Waldspurger's lemma VI 3 (`δ ∈ E^×` cuspidal, `γ'` in the positive Iwahori
subgroup), with `γ'` `E`-linear and `γ = δ γ'` regular semisimple in `GL_n(F)`, the weighted
orbital integral at `γ` of the characteristic function of `ζ^{ν s} I_{α^e}` on `GL_n(F)` is `0`
unless the residue degree `f` of `E/F` divides every block size of `α`, and is then
`mes(I_{α^e}) / mes(I_{α^e} ∩ G')` times the weighted orbital integral at `γ` on `G'` of the
same function; on `G'` that function takes at `h⁻¹ γ h` the value `1_{I_{α^e}}(h⁻¹ γ' h)`. See
the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open ValuativeRel IsLocalRing Langlands.BushnellKutzko Langlands.Unramified Langlands.GeneralLinear
open Langlands.BushnellKutzko.SplitTypeJacquet
open MeasureTheory Topology Langlands.QuotientIntegration Langlands.TraceFormula
open SubfieldCommutantGroup

universe u v

namespace SubfieldOrbitalDescent

section Coset

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m : ℕ}
  (B : BlockShape (m + 1))

open Classical in
/-- The characteristic function of the coset `ζ^k J0 F (blkOf B)` in `GL_{m+1}(F)`, where `ζ` is
the Iwahori rotation of the uniformizer `ϖ`. -/
def rotationCosetIndicator (k : ℤ) (x : GL (Fin (m + 1)) F) : ℂ :=
  if (iwahoriRotation hϖ m ^ k)⁻¹ * x ∈ J0 F (blkOf B) then 1 else 0

include hϖ in
/-- The parahoric subgroup `J0 F (blkOf B)` is open. -/
theorem isOpen_J0 : IsOpen (J0 F (blkOf B) : Set (GL (Fin (m + 1)) F)) := by
  let _ : TopologicalSpace (Module.End F (Fin (m + 1) → F)) := moduleTopology F _
  have h := (isOpen_unitFiltration (compositionChain hϖ B) 0).preimage
    generalLinearToLinContinuous.continuous
  convert h using 1
  ext g
  exact (toLin_mem_unitFiltration_zero_compositionChain_iff hϖ B g).symm

include hϖ in
/-- The parahoric subgroup `J0 F (blkOf B)` is compact. -/
theorem isCompact_J0 : IsCompact (J0 F (blkOf B) : Set (GL (Fin (m + 1)) F)) := by
  let _ : TopologicalSpace (Module.End F (Fin (m + 1) → F)) := moduleTopology F _
  have h := generalLinearToLinContinuous.toHomeomorph.isCompact_preimage.mpr
    (isCompact_unitFiltration_zero (compositionChain hϖ B))
  convert h using 1
  ext g
  exact (toLin_mem_unitFiltration_zero_compositionChain_iff hϖ B g).symm

/-- The characteristic function of `ζ^k J0 F (blkOf B)` is measurable. -/
theorem measurable_rotationCosetIndicator [MeasurableSpace (GL (Fin (m + 1)) F)]
    [BorelSpace (GL (Fin (m + 1)) F)] (k : ℤ) :
    Measurable (rotationCosetIndicator hϖ B k) := by
  classical
  have hset : MeasurableSet {x : GL (Fin (m + 1)) F |
      (iwahoriRotation hϖ m ^ k)⁻¹ * x ∈ J0 F (blkOf B)} :=
    ((isOpen_J0 hϖ B).preimage (continuous_const.mul continuous_id)).measurableSet
  unfold rotationCosetIndicator
  exact Measurable.ite hset measurable_const measurable_const

variable {B} {s t : ℕ} (hs : s ≤ m + 1) (hper : IsShiftPeriodic B s t)

include hs hper in
/-- The characteristic function of `ζ^{ν s} J0 F (blkOf B)` is invariant under conjugation by
`J0 F (blkOf B)` (`B` shift-periodic with translation `s`). -/
theorem rotationCosetIndicator_conj (ν : ℤ) {u : GL (Fin (m + 1)) F}
    (hu : u ∈ J0 F (blkOf B)) (x : GL (Fin (m + 1)) F) :
    rotationCosetIndicator hϖ B (ν * s) (u⁻¹ * x * u) = rotationCosetIndicator hϖ B (ν * s) x := by
  unfold rotationCosetIndicator
  rw [ParahoricRotationCoset.conj_mem_coset_iff hϖ B hs hper ν hu x]

section Field

variable {E : Type*} [Field E] [Algebra F E] [Module E (Fin (m + 1) → F)]
  [IsScalarTower F E (Fin (m + 1) → F)]

open Classical in
include hs hper in
/-- If `δ ∈ E^×` shifts the composition chain of `B` by `ν t`, then `ζ^{ν s} J0 F (blkOf B)` is
`δ J0 F (blkOf B)`: the characteristic function takes at `δ z` the value `1_{J0}(z)`. -/
theorem rotationCosetIndicator_scalar_mul (ν : ℤ) (δ : Eˣ)
    (hδ : CriticalDerived.Shifts (compositionChain hϖ B) (ν * t)
      (subfieldUnits F E (Fin (m + 1) → F) δ))
    (z : GL (Fin (m + 1)) F) :
    rotationCosetIndicator hϖ B (ν * s) (Matrix.GeneralLinearGroup.toLin.symm
        (subfieldUnits F E (Fin (m + 1) → F) δ * Matrix.GeneralLinearGroup.toLin z)) =
      if z ∈ J0 F (blkOf B) then 1 else 0 := by
  unfold rotationCosetIndicator
  rw [ParahoricRotationCoset.scalar_mul_mem_coset_iff hϖ B hs hper ν δ hδ z]

open Classical in
include hs hper in
/-- Waldspurger VI 4, value of the integrand on `G'`: if `δ ∈ E^×` shifts the composition chain
of `B` by `ν t` and `h` is `E`-linear, then the characteristic function of `ζ^{ν s} J0` takes at
`h⁻¹ (δ γ') h` the value `1_{J0}(h⁻¹ γ' h)`. -/
theorem rotationCosetIndicator_conj_of_mem_subfieldCommutant (ν : ℤ) (δ : Eˣ)
    (hδ : CriticalDerived.Shifts (compositionChain hϖ B) (ν * t)
      (subfieldUnits F E (Fin (m + 1) → F) δ))
    (γ' : GL (Fin (m + 1)) F) {h : GL (Fin (m + 1)) F}
    (hh : h ∈ subfieldCommutant F E (m + 1)) :
    rotationCosetIndicator hϖ B (ν * s) (h⁻¹ * Matrix.GeneralLinearGroup.toLin.symm
        (subfieldUnits F E (Fin (m + 1) → F) δ * Matrix.GeneralLinearGroup.toLin γ') * h) =
      if h⁻¹ * γ' * h ∈ J0 F (blkOf B) then 1 else 0 := by
  have e : h⁻¹ * Matrix.GeneralLinearGroup.toLin.symm
        (subfieldUnits F E (Fin (m + 1) → F) δ * Matrix.GeneralLinearGroup.toLin γ') * h =
      Matrix.GeneralLinearGroup.toLin.symm (subfieldUnits F E (Fin (m + 1) → F) δ *
        Matrix.GeneralLinearGroup.toLin (h⁻¹ * γ' * h)) := by
    apply Matrix.GeneralLinearGroup.toLin.injective
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
    have hc' : (Matrix.GeneralLinearGroup.toLin h)⁻¹ * subfieldUnits F E (Fin (m + 1) → F) δ =
        subfieldUnits F E (Fin (m + 1) → F) δ * (Matrix.GeneralLinearGroup.toLin h)⁻¹ :=
      ((Commute.inv_right ((mem_subfieldCommutant_iff h).1 hh δ)).eq).symm
    simp only [mul_assoc]
    rw [← mul_assoc (Matrix.GeneralLinearGroup.toLin h)⁻¹, hc', mul_assoc]
  rw [e, rotationCosetIndicator_scalar_mul hϖ hs hper ν δ hδ]

end Field

end Coset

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

/-- Waldspurger VI 3 in the form used in VI 4: in the situation of
`CyclicInductionParahoricSupport.dvd_and_exists_linearEquiv_mul_mem_J0_of_conj_mem`, with
`γ'` `E`-linear, if the characteristic function of `ζ^{ν s} J0 F (blkOf α^e)` does not vanish at
`g⁻¹ (δ γ') g`, then `f` divides every block size of `α` and `g = h u` with `h` `E`-linear and
`u ∈ J0 F (blkOf α^e)`. -/
theorem dvd_and_mem_mul_J0_of_rotationCosetIndicator_ne_zero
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
    (hγ'E : Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ' ∈
      subfieldCommutant K E (r + 1))
    (D : BlockShape (r + 1)) (hD : ∀ j, D.size j = subfieldResidueDegree K E)
    (hDE : ∀ x : Eˣ, M x ∈ (compositionChain hπ D).stabilizer)
    {s : ℕ} (α : BlockShape s) (hN : subfieldRamificationIndex K E * s = r + 1)
    (g : GL (Fin (r + 1)) K)
    (hg : rotationCosetIndicator hπ (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)
        (ν * s) (g⁻¹ * Matrix.GeneralLinearGroup.toLin.symm (M δ *
          Matrix.GeneralLinearGroup.toLin
            (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')) * g) ≠
        0) :
    (∀ i, subfieldResidueDegree K E ∣ α.size i) ∧
      ∃ h ∈ subfieldCommutant K E (r + 1),
        ∃ u ∈ J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)),
          g = h * u := by
  classical
  have hmem : (iwahoriRotation hπ r ^ (ν * s))⁻¹ * (g⁻¹ * Matrix.GeneralLinearGroup.toLin.symm
      (M δ * Matrix.GeneralLinearGroup.toLin
        (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')) * g) ∈
      J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)) := by
    by_contra hn
    apply hg
    unfold rotationCosetIndicator
    exact ite_eq_right_of_eq_false _ _ (eq_false hn)
  have hComm := (mem_subfieldCommutant_iff _).1 hγ'E δ
  obtain ⟨hdiv, g', u, hu, heq⟩ :=
    CyclicInductionParahoricSupport.dvd_and_exists_linearEquiv_mul_mem_J0_of_conj_mem F E hπ hϖ
      δ ν b a hδ ha haRes hCop hTame γ' hLower hDiagonal hComm D hD hDE α hN g hmem
  refine ⟨hdiv, _, ofLinearEquiv_mem_subfieldCommutant g', u, hu, ?_⟩
  apply Matrix.GeneralLinearGroup.toLin.injective
  rw [map_mul, MulEquiv.apply_symm_apply, heq]

open Classical in
/-- Waldspurger VI 4, the integrand on `G'`: if `f` divides every block size of `α` (so that
`E^×` normalizes `J0 F (blkOf α^e)`), `δ = b ϖ_E^ν` and `h` is `E`-linear, then the characteristic
function of `ζ^{ν s} J0 F (blkOf α^e)` takes at `h⁻¹ (δ γ') h` the value
`1_{J0 F (blkOf α^e)}(h⁻¹ γ' h)`. -/
theorem rotationCosetIndicator_conj_eq_of_dvd
    {π : O} (hπ : Irreducible π) {ϖ : S} (hϖ : Irreducible ϖ)
    (δ : Eˣ) (ν : ℤ) (b : Sˣ)
    (hδ : δ = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν)
    (D : BlockShape (r + 1)) (hD : ∀ j, D.size j = subfieldResidueDegree K E)
    (hDE : ∀ x : Eˣ, M x ∈ (compositionChain hπ D).stabilizer)
    {s : ℕ} (α : BlockShape s) (hN : subfieldRamificationIndex K E * s = r + 1)
    (hdiv : ∀ i, subfieldResidueDegree K E ∣ α.size i)
    (γ' : GL (Fin (r + 1)) K) {h : GL (Fin (r + 1)) K}
    (hh : h ∈ subfieldCommutant K E (r + 1)) :
    rotationCosetIndicator hπ (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN) (ν * s)
        (h⁻¹ * Matrix.GeneralLinearGroup.toLin.symm (M δ * Matrix.GeneralLinearGroup.toLin γ') *
          h) =
      if h⁻¹ * γ' * h ∈ J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN))
      then 1 else 0 := by
  have he0 : 0 < subfieldRamificationIndex K E :=
    Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN
  have hs : s ≤ r + 1 := by
    rw [← hN]
    exact Nat.le_mul_of_pos_left s he0
  have hDE' := SubfieldParahoricFactorization.subfieldUnits_mem_stabilizer_repeatShape hπ D hD
    hDE α hN hdiv
  have hsh := ParahoricRotationCoset.shifts_subfieldUnits_repeatShape hπ α hN hDE' hϖ b ν δ hδ
  exact rotationCosetIndicator_conj_of_mem_subfieldCommutant hπ hs
    (isShiftPeriodic_repeatShape α (subfieldRamificationIndex K E) hN) ν δ hsh γ' hh

open Classical in
/-- **Waldspurger VI 4.** In the situation of Waldspurger VI 3 with `γ'` `E`-linear, let
`γ = δ γ'`, viewed in the closed subgroup `G'` of `E`-linear elements, be regular semisimple
in `GL_n(F)`. For left Haar measures `μG` on `GL_n(F)` and `μH` on `G'`, corresponding right
Haar measures on the centralizers of `γ`, compatible quotient measures, and a continuous
character `ω` of `GL_n(F)` trivial on the centralizer and on `J0 F (blkOf α^e)`, the weighted
orbital integral at `γ` of the characteristic function of `ζ^{ν s} J0 F (blkOf α^e)` (assumed
integrable) is `0` unless `f` divides every block size of `α`, and then equals
`μG(J0) / μH(J0 ∩ G')` times the weighted orbital integral at `γ` on `G'` of the same function. -/
theorem weightedOrbitalIntegral_rotationCosetIndicator
    [MeasurableSpace (GL (Fin (r + 1)) K)] [BorelSpace (GL (Fin (r + 1)) K)]
    [MeasurableSpace (subfieldCommutant K E (r + 1))]
    [BorelSpace (subfieldCommutant K E (r + 1))]
    {μG : Measure (GL (Fin (r + 1)) K)} [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
    {μH : Measure (subfieldCommutant K E (r + 1))} [μH.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μH] [μH.IsOpenPosMeasure]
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
    (hγ'E : Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ' ∈
      subfieldCommutant K E (r + 1))
    (D : BlockShape (r + 1)) (hD : ∀ j, D.size j = subfieldResidueDegree K E)
    (hDE : ∀ x : Eˣ, M x ∈ (compositionChain hπ D).stabilizer)
    {s : ℕ} (α : BlockShape s) (hN : subfieldRamificationIndex K E * s = r + 1)
    (γ : subfieldCommutant K E (r + 1))
    (hγ : (γ : GL (Fin (r + 1)) K) = Matrix.GeneralLinearGroup.toLin.symm (M δ *
      Matrix.GeneralLinearGroup.toLin
        (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')))
    (hreg : ((γ : GL (Fin (r + 1)) K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K).charpoly.Separable)
    [MeasurableSpace (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype γ))]
    [BorelSpace (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype γ))]
    [MeasurableSpace (twistedCentralizer (MonoidHom.id (subfieldCommutant K E (r + 1))) γ)]
    [BorelSpace (twistedCentralizer (MonoidHom.id (subfieldCommutant K E (r + 1))) γ)]
    {μS : Measure (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype γ))}
    [μS.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μS] [μS.IsOpenPosMeasure]
    {μT : Measure (twistedCentralizer (MonoidHom.id (subfieldCommutant K E (r + 1))) γ)}
    [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT] [μT.IsOpenPosMeasure]
    (hmap : μS.map Subtype.val = μT.map fun t :
      twistedCentralizer (MonoidHom.id (subfieldCommutant K E (r + 1))) γ =>
        (subfieldCommutant K E (r + 1)).subtype t)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype γ)))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype γ)))]
    [MeasurableSpace (LeftQuotient
      (twistedCentralizer (MonoidHom.id (subfieldCommutant K E (r + 1))) γ))]
    [BorelSpace (LeftQuotient
      (twistedCentralizer (MonoidHom.id (subfieldCommutant K E (r + 1))) γ))]
    {νS : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype γ)))}
    (hνS : IsCompatible (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype γ)) μG μS νS)
    {νT : Measure (LeftQuotient
      (twistedCentralizer (MonoidHom.id (subfieldCommutant K E (r + 1))) γ))}
    (hνT : IsCompatible (twistedCentralizer (MonoidHom.id (subfieldCommutant K E (r + 1))) γ)
      μH μT νT)
    (ω : GL (Fin (r + 1)) K →* Circle) (hωc : Continuous ω)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K))
      ((subfieldCommutant K E (r + 1)).subtype γ), ω c = 1)
    (hωH : ∀ c ∈ twistedCentralizer (MonoidHom.id (subfieldCommutant K E (r + 1))) γ,
      (ω.comp (subfieldCommutant K E (r + 1)).subtype) c = 1)
    (hωK : ∀ κ ∈ J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)),
      ω κ = 1)
    (hint : Integrable (weightedOrbitFunction ω ((subfieldCommutant K E (r + 1)).subtype γ) hω
      (rotationCosetIndicator hπ (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)
        (ν * s))) νS) :
    weightedOrbitalIntegral ω ((subfieldCommutant K E (r + 1)).subtype γ) hω νS
        (rotationCosetIndicator hπ (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)
          (ν * s)) =
      if ∀ i, subfieldResidueDegree K E ∣ α.size i then
        ((μG (J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)))).toReal /
          (μH ((J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN))).comap
            (subfieldCommutant K E (r + 1)).subtype)).toReal : ℝ) •
          weightedOrbitalIntegral (ω.comp (subfieldCommutant K E (r + 1)).subtype) γ hωH νT
            (fun x => rotationCosetIndicator hπ
              (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN) (ν * s) x)
      else 0 := by
  set C := repeatShape α (subfieldRamificationIndex K E) (r + 1) hN with hC
  have he0 : 0 < subfieldRamificationIndex K E :=
    Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN
  have hs : s ≤ r + 1 := by
    rw [← hN]
    exact Nat.le_mul_of_pos_left s he0
  have hper : IsShiftPeriodic C s α.length :=
    isShiftPeriodic_repeatShape α (subfieldRamificationIndex K E) hN
  have hsupp : ∀ g : GL (Fin (r + 1)) K,
      rotationCosetIndicator hπ C (ν * s) (g⁻¹ * (γ : GL (Fin (r + 1)) K) * g) ≠ 0 →
      (∀ i, subfieldResidueDegree K E ∣ α.size i) ∧
        ∃ h ∈ subfieldCommutant K E (r + 1), ∃ u ∈ J0 K (blkOf C), g = h * u := by
    intro g hg
    rw [hγ] at hg
    exact dvd_and_mem_mul_J0_of_rotationCosetIndicator_ne_zero F E hπ hϖ δ ν b a hδ ha haRes
      hCop hTame γ' hLower hDiagonal hγ'E D hD hDE α hN g hg
  split_ifs with hdiv
  · have : LocallyCompactSpace (GL (Fin (r + 1)) K) :=
      Langlands.LocalFieldTopology.generalLinear_locallyCompactSpace K (r + 1)
    have : SecondCountableTopology (GL (Fin (r + 1)) K) :=
      Langlands.LocalFieldTopology.generalLinear_secondCountableTopology K (r + 1)
    have : T2Space K := Langlands.LocalFieldTopology.t2Space K
    have hHc : IsClosed ((subfieldCommutant K E (r + 1) : Subgroup (GL (Fin (r + 1)) K)) :
        Set (GL (Fin (r + 1)) K)) := isClosed_subfieldCommutant
    have : LocallyCompactSpace (subfieldCommutant K E (r + 1)) := hHc.locallyCompactSpace
    have : SecondCountableTopology (subfieldCommutant K E (r + 1)) :=
      TopologicalSpace.Subtype.secondCountableTopology _
    exact weightedOrbitalIntegral_eq_of_compactOpen (subfieldCommutant K E (r + 1)).subtype
      hHc.isClosedEmbedding_subtypeVal (J0 K (blkOf C)) (isOpen_J0 hπ C) (isCompact_J0 hπ C) γ
      (fun c hc => ⟨⟨c, mem_subfieldCommutant_of_mem_twistedCentralizer γ.property hreg hc⟩, rfl⟩)
      hmap hνS hνT ω hωc hω hωH hωK _ (measurable_rotationCosetIndicator hπ C _)
      (fun κ hκ x => rotationCosetIndicator_conj hπ hs hper ν hκ x)
      (fun g hg => by
        obtain ⟨_, h, hh, u, hu, rfl⟩ := hsupp g hg
        exact ⟨⟨h, hh⟩, u, hu, rfl⟩) hint
  · have h0 : weightedOrbitFunction ω ((subfieldCommutant K E (r + 1)).subtype γ) hω
        (rotationCosetIndicator hπ C (ν * s)) = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h x =>
        rw [weightedOrbitFunction_mk, Pi.zero_apply]
        by_cases hx : rotationCosetIndicator hπ C (ν * s)
            (x⁻¹ * (subfieldCommutant K E (r + 1)).subtype γ * x) = 0
        · rw [hx, mul_zero]
        · exact absurd (hsupp x hx).1 hdiv
    unfold weightedOrbitalIntegral
    rw [h0]
    exact integral_zero _ _

end Padic

end SubfieldOrbitalDescent


open SubfieldOrbitalDescent

section Summary

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

open Classical in
/-- The lemma of Waldspurger VI 4 and its input on the group `G'` of `E`-linear elements of
`GL_n(F)` (`subfieldCommutant`).

1. Let `F` be a finite extension of `ℚ_p` with uniformizer `π`, `E/F` a finite extension with
   ramification index `e` and residue degree `f` acting `F`-linearly on `F^n` (`n = r + 1`) so
   that `E^×` normalizes the composition chain of the shape `(f, …, f)`, and `α` a block shape of
   `s` with `e s = n` all of whose block sizes are divisible by `f`. For `δ = b ϖ_E^ν ∈ E^×`
   (`b` a unit, `ϖ_E` a uniformizer of `E`) and `h ∈ G'`, the characteristic function of
   `ζ^{ν s} J0 F (blkOf α^e)` takes at `h⁻¹ (δ γ') h` the value `1_{J0 F (blkOf α^e)}(h⁻¹ γ' h)`.
2. In the situation of Waldspurger VI 3 (`CyclicInductionParahoricSupportStatement`, with
   `p ∤ e`, `gcd(ν, e) = 1`, `δ^e π^{-ν}` a unit whose residue generates the residue field of
   `E`, and `γ'` integral with entries below the diagonal in the maximal ideal and diagonal
   entries `≡ 1`), let `γ'` be `E`-linear and let `γ = δ γ' ∈ G'` have separable characteristic
   polynomial. For left Haar measures `μG` on `GL_n(F)` and `μH` on `G'` (finite on compact sets,
   `μH` positive on open sets), right invariant measures `μS`, `μT` on the centralizers of `γ` in
   `GL_n(F)` and in `G'` that correspond (`μS.map val = μT.map val`), quotient measures `νS`,
   `νT` compatible with them, and a continuous character `ω` of `GL_n(F)` trivial on the
   centralizer of `γ` and on `J0 F (blkOf α^e)`: if the orbit integrand on `GL_n(F)` is
   integrable, the `ω`-weighted orbital integral at `γ` of the characteristic function of
   `ζ^{ν s} J0 F (blkOf α^e)` is `0` unless `f` divides every block size of `α`, and is then
   `μG(J0) / μH(J0 ∩ G')` times the `ω`-weighted orbital integral at `γ` on `G'` of the same
   function. -/
def SubfieldOrbitalDescentStatement : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)
      (E : Type v) [Field E] [Algebra F.Carrier E] [FiniteDimensional F.Carrier E]
      [Module E (Fin (r + 1) → F.Carrier)] [IsScalarTower F.Carrier E (Fin (r + 1) → F.Carrier)]
      (π : F.canonicalTopologicalData.Integers) (hπ : Irreducible π)
      (ϖ : subfieldIntegers F.Carrier E) (hϖ : Irreducible ϖ)
      (δ : Eˣ) (ν : ℤ) (b : (subfieldIntegers F.Carrier E)ˣ),
      δ = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν →
      ∀ (D : BlockShape (r + 1)), (∀ j, D.size j = subfieldResidueDegree F.Carrier E) →
      (∀ x : Eˣ, subfieldUnits F.Carrier E (Fin (r + 1) → F.Carrier) x ∈
        (compositionChain hπ D).stabilizer) →
      ∀ (s : ℕ) (α : BlockShape s) (hN : subfieldRamificationIndex F.Carrier E * s = r + 1),
      (∀ i, subfieldResidueDegree F.Carrier E ∣ α.size i) →
      ∀ (γ' h : GL (Fin (r + 1)) F.Carrier), h ∈ subfieldCommutant F.Carrier E (r + 1) →
      rotationCosetIndicator hπ (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN)
          (ν * s) (h⁻¹ * Matrix.GeneralLinearGroup.toLin.symm
            (subfieldUnits F.Carrier E (Fin (r + 1) → F.Carrier) δ *
              Matrix.GeneralLinearGroup.toLin γ') * h) =
        if h⁻¹ * γ' * h ∈
            J0 F.Carrier (blkOf (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN))
        then 1 else 0) ∧
  (∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)
      (E : Type v) [Field E] [Algebra F.Carrier E] [FiniteDimensional F.Carrier E]
      [Module E (Fin (r + 1) → F.Carrier)] [IsScalarTower F.Carrier E (Fin (r + 1) → F.Carrier)]
      [MeasurableSpace (GL (Fin (r + 1)) F.Carrier)] [BorelSpace (GL (Fin (r + 1)) F.Carrier)]
      [MeasurableSpace (subfieldCommutant F.Carrier E (r + 1))]
      [BorelSpace (subfieldCommutant F.Carrier E (r + 1))]
      (μG : Measure (GL (Fin (r + 1)) F.Carrier)) [μG.IsMulLeftInvariant]
      [IsFiniteMeasureOnCompacts μG]
      (μH : Measure (subfieldCommutant F.Carrier E (r + 1))) [μH.IsMulLeftInvariant]
      [IsFiniteMeasureOnCompacts μH] [μH.IsOpenPosMeasure]
      (π : F.canonicalTopologicalData.Integers) (hπ : Irreducible π)
      (ϖ : subfieldIntegers F.Carrier E) (hϖ : Irreducible ϖ)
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
      ∀ (D : BlockShape (r + 1)), (∀ j, D.size j = subfieldResidueDegree F.Carrier E) →
      (∀ x : Eˣ, subfieldUnits F.Carrier E (Fin (r + 1) → F.Carrier) x ∈
        (compositionChain hπ D).stabilizer) →
      ∀ (s : ℕ) (α : BlockShape s) (hN : subfieldRamificationIndex F.Carrier E * s = r + 1)
        (γ : subfieldCommutant F.Carrier E (r + 1)),
      (γ : GL (Fin (r + 1)) F.Carrier) = Matrix.GeneralLinearGroup.toLin.symm
        (subfieldUnits F.Carrier E (Fin (r + 1) → F.Carrier) δ *
          Matrix.GeneralLinearGroup.toLin
            (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')) →
      ((γ : GL (Fin (r + 1)) F.Carrier) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) F.Carrier).charpoly.Separable →
      ∀ [MeasurableSpace (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
          ((subfieldCommutant F.Carrier E (r + 1)).subtype γ))]
        [BorelSpace (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
          ((subfieldCommutant F.Carrier E (r + 1)).subtype γ))]
        [MeasurableSpace
          (twistedCentralizer (MonoidHom.id (subfieldCommutant F.Carrier E (r + 1))) γ)]
        [BorelSpace
          (twistedCentralizer (MonoidHom.id (subfieldCommutant F.Carrier E (r + 1))) γ)]
        (μS : Measure (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
          ((subfieldCommutant F.Carrier E (r + 1)).subtype γ)))
        [μS.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μS] [μS.IsOpenPosMeasure]
        (μT : Measure
          (twistedCentralizer (MonoidHom.id (subfieldCommutant F.Carrier E (r + 1))) γ))
        [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT] [μT.IsOpenPosMeasure],
      μS.map Subtype.val = μT.map (fun t :
        twistedCentralizer (MonoidHom.id (subfieldCommutant F.Carrier E (r + 1))) γ =>
          (subfieldCommutant F.Carrier E (r + 1)).subtype t) →
      ∀ [MeasurableSpace (LeftQuotient
          (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
            ((subfieldCommutant F.Carrier E (r + 1)).subtype γ)))]
        [BorelSpace (LeftQuotient
          (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
            ((subfieldCommutant F.Carrier E (r + 1)).subtype γ)))]
        [MeasurableSpace (LeftQuotient
          (twistedCentralizer (MonoidHom.id (subfieldCommutant F.Carrier E (r + 1))) γ))]
        [BorelSpace (LeftQuotient
          (twistedCentralizer (MonoidHom.id (subfieldCommutant F.Carrier E (r + 1))) γ))]
        (νS : Measure (LeftQuotient
          (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
            ((subfieldCommutant F.Carrier E (r + 1)).subtype γ))))
        (νT : Measure (LeftQuotient
          (twistedCentralizer (MonoidHom.id (subfieldCommutant F.Carrier E (r + 1))) γ))),
      IsCompatible (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
        ((subfieldCommutant F.Carrier E (r + 1)).subtype γ)) μG μS νS →
      IsCompatible (twistedCentralizer (MonoidHom.id (subfieldCommutant F.Carrier E (r + 1))) γ)
        μH μT νT →
      ∀ (ω : GL (Fin (r + 1)) F.Carrier →* Circle), Continuous ω →
      ∀ (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier))
          ((subfieldCommutant F.Carrier E (r + 1)).subtype γ), ω c = 1)
        (hωH : ∀ c ∈ twistedCentralizer (MonoidHom.id (subfieldCommutant F.Carrier E (r + 1))) γ,
          (ω.comp (subfieldCommutant F.Carrier E (r + 1)).subtype) c = 1),
      (∀ κ ∈ J0 F.Carrier
          (blkOf (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN)),
        ω κ = 1) →
      Integrable (weightedOrbitFunction ω ((subfieldCommutant F.Carrier E (r + 1)).subtype γ) hω
        (rotationCosetIndicator hπ
          (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN) (ν * s))) νS →
      weightedOrbitalIntegral ω ((subfieldCommutant F.Carrier E (r + 1)).subtype γ) hω νS
          (rotationCosetIndicator hπ
            (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN) (ν * s)) =
        if ∀ i, subfieldResidueDegree F.Carrier E ∣ α.size i then
          ((μG (J0 F.Carrier (blkOf
              (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN)))).toReal /
            (μH ((J0 F.Carrier (blkOf
              (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN))).comap
                (subfieldCommutant F.Carrier E (r + 1)).subtype)).toReal : ℝ) •
            weightedOrbitalIntegral (ω.comp (subfieldCommutant F.Carrier E (r + 1)).subtype) γ hωH
              νT (fun x => rotationCosetIndicator hπ
                (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN) (ν * s) x)
        else 0)

theorem subfieldOrbitalDescent : SubfieldOrbitalDescentStatement.{u, v} := by
  refine ⟨?_, ?_⟩
  · intro p _ F r E _ _ _ _ _ π hπ ϖ hϖ δ ν b hδ D hD hDE s α hN hdiv γ' h hh
    exact rotationCosetIndicator_conj_eq_of_dvd F E hπ hϖ δ ν b hδ D hD hDE α hN hdiv γ' hh
  · intro p _ F r E _ _ _ _ _ _ _ _ _ μG _ _ μH _ _ _ π hπ ϖ hϖ δ ν b a hδ ha haRes hCop hTame γ'
      hLower hDiagonal hγ'E D hD hDE s α hN γ hγ hreg _ _ _ _ μS _ _ _ μT _ _ _ hmap _ _ _ _ νS νT
      hνS hνT ω hωc hω hωH hωK hint
    exact weightedOrbitalIntegral_rotationCosetIndicator F E hπ hϖ δ ν b a hδ ha haRes hCop hTame
      γ' hLower hDiagonal hγ'E D hD hDE α hN γ hγ hreg hmap hνS hνT ω hωc hω hωH hωK hint

end Summary

end Langlands.BaseChange
