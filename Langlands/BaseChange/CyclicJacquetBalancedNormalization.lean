import Langlands.BaseChange.CyclicJacquetTraceReduction
import Langlands.BaseChange.CyclicJacquetColumnFixed
import Langlands.BaseChange.CyclicSteinbergOrderSliceAtRank
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.BaseChange.TwistedCharacter.TwistRegularity
import Langlands.BushnellKutzko.ConductorUpperBound
import Langlands.BushnellKutzko.LevelZeroRefinement
import Langlands.Representation.Parabolic.FlattenedRefinementModulusCalculation
import Langlands.Representation.Twist.AdmissibilityProof

/-! # The column normalization on the balanced Jacquet summand -/

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory ValuativeRel
open PadicField.TopologicalData Unramified BushnellKutzko BushnellKutzko.SplitTypeJacquet
open CyclicSteinbergColumnTrace CyclicSteinbergRotationTrace CyclicSteinbergRectangularParameters
open CyclicPrincipalSeriesRowFactorization
open MinimalRepresentativeTables
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)
open Parabolic.FlattenedModulusCalculation (determinant_leviEmbedding)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false in
local notation "K" => F.Carrier

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "ϖ" => Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)

set_option hygiene false in
local notation "ζ" => Circle.toUnits (κ ϖ)

private theorem coe_determinantPower (n : ℕ) (s : ℝ) (g : GeneralLinear n K) :
    ((T).determinantPowerCharacter n s g : ℂ) =
      (((((T).residueCardinality : ℝ) ^ (-(T).ord (determinant g : K))) ^ s : ℝ) : ℂ) := by
  change (realPowerCharacter (T).normalizedAbsUnits s (determinant g) : ℂ) = _
  rw [coe_realPowerCharacter, (T).normalizedAbsUnits_coe,
    (T).normalizedAbs_of_ne_zero (determinant g).ne_zero]

private theorem determinantPower_on_column {N r : ℕ} (hN : 0 < N) (s : ℝ)
    {g : GeneralLinear N K} (hg : g ∈ J0 K (fun a : Fin N => a.val / r)) :
    (T).determinantPowerCharacter N s g = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  have ho : (T).ord (determinant g : K) = 0 :=
    (ord_eq_zero_iff_valuation_eq_one (determinant g)).mpr
      (CyclicRotationVanishing.valuation_det_of_mem_Kint (J0_le_Kint _ hg))
  apply Units.ext
  rw [coe_determinantPower F, ho]
  simp

private theorem multiply_orderSlice {N : ℕ} (s : ℝ)
    (B : BlockShape N) (a : Kˣ) :
    characterMultiplyTest ((T).determinantPowerCharacter N s)
        ((T).isOpen_ker_determinantPowerCharacter N s) (parahoricOrderSliceTest B a) =
      (((((T).residueCardinality : ℝ) ^ (-(T).ord (a : K))) ^ s : ℝ) : ℂ) •
        parahoricOrderSliceTest B a := by
  apply Hecke.TestFunction.ext
  intro g
  rw [characterMultiplyTest_apply]
  change _ * parahoricOrderSliceTest B a g = _ * parahoricOrderSliceTest B a g
  by_cases hg : InOrd (blkOf B) g.val ∧ valuation K g.val.det = valuation K (a : K)
  · have ho : (T).ord (determinant g : K) = (T).ord (a : K) :=
      congrArg (fun z => -WithZero.log
        (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K z)) hg.2
    rw [coe_determinantPower F, ho]
  · rw [parahoricOrderSliceTest_apply, ite_eq_right hg, mul_zero, mul_zero]

set_option maxHeartbeats 6000000 in
private theorem shiftedOrderSlice [MeasurableSpace K] [BorelSpace K]
    {π : 𝒪[K]} (hπ : Irreducible π) {N n r q : ℕ}
    (h : N = r * n) (hn : 0 < n) (hr : 0 < r)
    (hϖ : Iwasawa.IsUniformizingElement (valuation K) ϖ)
    (hq : IsResidueCardinality (F := K) q) (κ : Kˣ →* Circle)
    (μF : Measure K) [μF.IsAddHaarMeasure]
    (μ : Measure (GeneralLinear N K)) [μ.IsHaarMeasure]
    (hord : FML.ord K (ϖ : K) = 1) (hμF : μF.real (𝒪[K] : Set K) = 1)
    (hμ : μ (standardMaximalCompact K N) = 1)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) (s : ℝ) :
    let P := twist ((T).determinantPowerCharacter N s)
      (centeredSteinbergProduct.{u, v} F h hn hr ζ)
    let L := J0 K (fun a : Fin N => a.val / r)
    ∃ (hP : IsAdmissible P) (A : Module.End ℂ _),
      IsKappaIntertwiner κ P A ∧
      (∀ x ∈ fixedVectors P L, A x = x) ∧ (∃ x ∈ fixedVectors P L, x ≠ 0) ∧
      ∀ (B : BlockShape N) (a : Kˣ),
        twistedDistribution μ P hP A (parahoricOrderSliceTest B a) =
          if (∀ j, B.size j = r) ∧ 0 ≤ (T).ord (a : K) ∧ (r : ℤ) ∣ (T).ord (a : K) then
            (((((T).residueCardinality : ℝ) ^ (-(T).ord (a : K))) ^ s : ℝ) : ℂ) *
              (Real.sqrt (((T).residueCardinality : ℝ) ^
                (((N : ℤ) - n) * (T).ord (a : K))) : ℂ)
          else 0 := by
  classical
  let P := centeredSteinbergProduct.{u, v} F h hn hr ζ
  let L := J0 K (fun a : Fin N => a.val / r)
  let ψ := (T).determinantPowerCharacter N s
  have hψopen : IsOpen (ψ.ker : Set (GeneralLinear N K)) :=
    (T).isOpen_ker_determinantPowerCharacter N s
  obtain ⟨hP, A, hA, hfix, hvec, htrace⟩ :=
    cyclicSteinbergOrderSliceAtRank.{u, v} F hπ h hn hr hϖ hq κ μF μ hord hμF hμ hker
  have hP' : IsAdmissible (twist ψ P) := (isAdmissible_twist_iff ψ P hψopen).mpr hP
  have hN : 0 < N := h.symm ▸ Nat.mul_pos hr hn
  have hfixed : fixedVectors (twist ψ P) L = fixedVectors P L :=
    fixedVectors_twist_eq_of_le_ker ψ P L (fun _ hg => determinantPower_on_column F hN s hg)
  refine ⟨hP', A, ⟨hA.1, ?_⟩, ?_, ?_, ?_⟩
  · intro g
    apply LinearMap.ext
    intro x
    have hc := LinearMap.congr_fun (hA.2 g) x
    change P g (A x) = (κ (determinant g) : ℂ) • A (P g x) at hc
    change (ψ g : ℂ) • P g (A x) = (κ (determinant g) : ℂ) • A ((ψ g : ℂ) • P g x)
    rw [hc, map_smul, smul_comm]
  · intro x hx
    exact hfix x (hfixed ▸ hx)
  · obtain ⟨x, hx, hnz⟩ := hvec
    exact ⟨x, hfixed.symm ▸ hx, hnz⟩
  · intro B a
    change twistedDistribution μ (twist ψ P) hP' A (parahoricOrderSliceTest B a) = _
    rw [twistedDistribution_twist_eq_comp μ P hP A ψ hψopen hP', LinearMap.comp_apply,
      multiply_orderSlice F, map_smul, htrace B a]
    split <;> simp only [smul_eq_mul, mul_zero]

private theorem columnTensor_covariance {N : ℕ} (C : BlockShape N)
    {V : Fin C.length → Type (max u v)} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (P : ∀ i, Representation ℂ (GeneralLinear (C.size i) K) (V i))
    (A : ∀ i, Module.End ℂ (V i)) (κ : Kˣ →* Circle)
    (hA : ∀ i, IsKappaIntertwiner κ (P i) (A i)) (g : C.Levi K) :
    FiniteTensor.external P g ∘ₗ PiTensorProduct.map A =
      (κ (determinant (C.leviEmbedding K g)) : ℂ) •
        (PiTensorProduct.map A ∘ₗ FiniteTensor.external P g) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    PiTensorProduct.map_tprod, FiniteTensor.external_tprod]
  have hc (i : Fin C.length) : P i (g i) (A i (x i)) =
      (κ (determinant (g i)) : ℂ) • A i (P i (g i) (x i)) :=
    LinearMap.congr_fun ((hA i).2 (g i)) (x i)
  simp_rw [hc]
  rw [MultilinearMap.map_smul_univ, determinant_leviEmbedding, map_prod]
  exact congrArg (· • _) (map_prod Circle.coeHom (fun i => κ (determinant (g i))) _).symm

private theorem conjugate_covariance {G X Y : Type*} [Group G]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {R : Representation ℂ G X} {Q : Representation ℂ G Y} (e : R.Equiv Q)
    (A : Module.End ℂ X) (χ : G → ℂ)
    (hA : ∀ g, R g ∘ₗ A = χ g • (A ∘ₗ R g)) (g : G) :
    Q g ∘ₗ e.toLinearEquiv.conj A = χ g • (e.toLinearEquiv.conj A ∘ₗ Q g) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
  have he (z : X) : Q g (e.toLinearEquiv z) = e.toLinearEquiv (R g z) :=
    (e.toIntertwiningMap.isIntertwining _ _ g z).symm
  change Q g (e.toLinearEquiv.conj A (e.toLinearEquiv y)) =
    χ g • e.toLinearEquiv.conj A (Q g (e.toLinearEquiv y))
  simp only [he y, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  have hc := LinearMap.congr_fun (hA g) y
  change R g (A y) = χ g • A (R g y) at hc
  rw [he (A y), hc, map_smul]

section Jacquet

variable {π : 𝒪[K]} (hπ : Irreducible π) {m r d : ℕ} (h : m + 1 = r * (d + 1))
  (hr : 0 < r) (C : BlockShape (m + 1)) (κ : Kˣ →* Circle)

set_option hygiene false in
local notation "ρ" => inducedSteinberg.{u, v} F h ζ

set_option hygiene false in
local notation "J" => (T).normalizedJacquet C ρ

set_option hygiene false in
local notation "L" => (rotationParahoric hπ (columnShape h hr)).toSubgroup

set_option hygiene false in
local notation "D" => kappaNormalizedJacquetEnd C hA

set_option hygiene false in
local notation "P" => balancedTargetBlock.{u, v} hdiv F (d + 1) hr ζ

set_option maxHeartbeats 6000000 in
/-- On a product of full parahoric order-slice tests, the normalized Jacquet trace
is the product of the shifted column-normalized block traces in divisible rank. -/
def CyclicJacquetBalancedNormalizationStatement [MeasurableSpace K] [BorelSpace K]
    (μF : Measure K) [μF.IsAddHaarMeasure]
    (μ : ∀ i : Fin C.length, Measure (GeneralLinear (C.size i) K))
    [∀ i, (μ i).IsHaarMeasure]
    (A : Module.End ℂ _) (hA : IsKappaIntertwiner κ ρ A) (hJ : IsAdmissible J) : Prop :=
  μF.real (𝒪[K] : Set K) = 1 →
  (∀ i, μ i (standardMaximalCompact K (C.size i)) = 1) →
  (∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) →
  IsFiniteLength (_root_.MonoidAlgebra ℂ (C.Levi K)) (J).asModule →
  IsAdmissible ρ →
  (∀ x ∈ fixedVectors ρ L, A x = x) →
  (∀ i, r ∣ C.size i) →
  ∀ (B : ∀ i, BlockShape (C.size i)) (a : Fin C.length → Kˣ),
    twistedDistribution (Measure.pi μ) J hJ D
        (SchwartzBruhat.piTensor fun i => parahoricOrderSliceTest (B i) (a i)) =
      ∏ i, if (∀ j, (B i).size j = r) ∧
          0 ≤ (T).ord (a i : K) ∧ (r : ℤ) ∣ (T).ord (a i : K) then
        (((((T).residueCardinality : ℝ) ^ (-(T).ord (a i : K))) ^
          (balancedTargetExponent (d + 1) r i) : ℝ) : ℂ) *
          (Real.sqrt (((T).residueCardinality : ℝ) ^
            (((C.size i : ℤ) - (C.size i / r : ℕ)) * (T).ord (a i : K))) : ℂ)
      else 0

set_option maxHeartbeats 15000000 in
theorem cyclicJacquetBalancedNormalization [MeasurableSpace K] [BorelSpace K]
    (μF : Measure K) [μF.IsAddHaarMeasure]
    (μ : ∀ i : Fin C.length, Measure (GeneralLinear (C.size i) K))
    [∀ i, (μ i).IsHaarMeasure]
    (A : Module.End ℂ _) (hA : IsKappaIntertwiner κ ρ A) (hJ : IsAdmissible J) :
    CyclicJacquetBalancedNormalizationStatement.{u, v} F hπ h hr C κ μF μ A hA hJ := by
  classical
  intro hμF hμ hker hfin hρ hfix hdiv B a
  have ho : (T).ord (ϖ : K) = 1 := ord_coe_of_irreducible F hπ
  have hord : FML.ord K (ϖ : K) = 1 := by
    change FML.ord K (π : K) = 1
    rw [FML.ord_of_ne_zero K (coe_uniformizer_ne_zero hπ)]
    exact_mod_cast ho
  have hϖ := PositiveSpherical.isUniformizingElement_of_ord_eq_one (π := ϖ) hord
  have hq : IsResidueCardinality (F := K) (Nat.card (T).ResidueField) := rfl
  have hb (i : Fin C.length) :=
    shiftedOrderSlice.{u, v} F hπ (balancedTargetRank_eq hdiv i)
      (balancedTargetRank_pos hdiv i) hr hϖ hq κ μF (μ i) hord hμF (hμ i) hker
      (balancedTargetExponent (d + 1) r i)
  choose hadm Ablock hblock hfixBlock hvec htrace using hb
  let E := FiniteTensor.external P
  have hE : IsAdmissible E := FiniteTensor.isAdmissible_external P hadm
  let U := PiTensorProduct.map Ablock
  let χ (g : C.Levi K) : ℂ := (κ (determinant (C.leviEmbedding K g)) : ℂ)
  have hU (g : C.Levi K) : E g ∘ₗ U = χ g • (U ∘ₗ E g) :=
    columnTensor_covariance F C P Ablock κ hblock g
  obtain ⟨S, ⟨e⟩, hS, hSadm, htr⟩ :=
    (cyclicJacquetTraceReduction.{u, v} F h C ϖ κ hr (Measure.pi μ) A hA hJ
      ho hker hfin).2 hdiv
  let V := (D).restrict hS
  let W := e.toLinearEquiv.conj V
  have he (g : C.Levi K) (y : S.toSubmodule) :
      E g (e.toLinearEquiv y) = e.toLinearEquiv (S.toRepresentation g y) :=
    (e.toIntertwiningMap.isIntertwining _ _ g y).symm
  have hV (g : C.Levi K) :
      S.toRepresentation g ∘ₗ V = χ g • (V ∘ₗ S.toRepresentation g) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    exact LinearMap.congr_fun
      (kappaNormalizedJacquetEnd_covariance C hA ((T).leviModulus C) g) y.val
  have hW (g : C.Levi K) : E g ∘ₗ W = χ g • (W ∘ₗ E g) :=
    conjugate_covariance e V χ hV g
  choose x hx hxne using hvec
  let z := PiTensorProduct.tprod ℂ x
  have hzne : z ≠ 0 := tprod_ne_zero_of_forall_ne_zero x hxne
  have hUz : U z = z := by
    change PiTensorProduct.map Ablock (PiTensorProduct.tprod ℂ x) = _
    rw [PiTensorProduct.map_tprod]
    exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i => hfixBlock i (x i) (hx i))
  obtain ⟨y, hy⟩ := e.toLinearEquiv.surjective z
  have hyfix : y.val ∈ fixedVectors J ((L).comap (C.leviEmbedding K)) := by
    intro g
    have hg := (leviEmbedding_mem_columnParahoric_iff h hr C hdiv g.val).mp g.property
    have hz : E g.val z = z := by
      change (FiniteTensor.external P) g.val (PiTensorProduct.tprod ℂ x) = _
      rw [FiniteTensor.external_tprod]
      exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i => hx i ⟨g.val i, hg i⟩)
    have hy' : S.toRepresentation g.val y = y := e.toLinearEquiv.injective
      ((he g.val y).symm.trans ((congrArg (E g.val) hy).trans (hz.trans hy.symm)))
    exact congrArg Subtype.val hy'
  have hVz : V y = y :=
    Subtype.ext (cyclicJacquetColumnFixed hπ h hr C hA hdiv hρ hfix y.val hyfix)
  have hWz : W z = z := by
    have happly : W (e.toLinearEquiv y) = e.toLinearEquiv (V y) := by
      change e.toLinearEquiv.conj V (e.toLinearEquiv y) = _
      simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact (congrArg W hy.symm).trans (happly.trans ((congrArg e.toLinearEquiv hVz).trans hy))
  let w := (tablesEquiv (rowShape h) C).symm (cyclicJacquetBalancedTable h C hdiv)
  have hw : tablesEquiv (rowShape h) C w = cyclicJacquetBalancedTable h C hdiv :=
    (tablesEquiv (rowShape h) C).apply_symm_apply _
  have hparam := kappaUniformizerParameter F ϖ ho r hr κ hker
  have hirr := (cyclicJacquetTableFixed.{u, v} F h ζ w
    (IsPrimitiveRoot.coe_units_iff.mp hparam.2.2.2) hparam.2.1).2.1
  have eb := (cyclicJacquetBalancedBlocks.{u, v} F h ζ hdiv (w := w) hw hr).some
  have : E.IsIrreducible := (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv eb).mp hirr
  have hWU : W = U := by
    apply sub_eq_zero.mp
    by_contra hn
    have hwcov (g : C.Levi K) :
        E g ∘ₗ (W - U) = χ g • ((W - U) ∘ₗ E g) := by
      rw [LinearMap.comp_sub, LinearMap.sub_comp, smul_sub, hW, hU]
    have hinj := (bijective_of_character_twisted χ
      (fun g => Circle.coe_ne_zero (κ (determinant (C.leviEmbedding K g))))
      (W - U) hn hwcov).1
    exact hzne (hinj (by rw [LinearMap.sub_apply, hWz, hUz, sub_self, map_zero]))
  have hTransport := twistedDistribution_eq_of_equivalent (Measure.pi μ) hSadm hE e V
  change twistedDistribution (Measure.pi μ) E hE W = _ at hTransport
  rw [htr, ← hTransport, hWU]
  change twistedDistribution (Measure.pi μ) (FiniteTensor.external P) hE
    (PiTensorProduct.map Ablock) (SchwartzBruhat.piTensor _) = _
  rw [twistedDistribution_external_piTensor μ P hadm Ablock]
  exact Finset.prod_congr rfl fun i _ => htrace i (B i) (a i)

end Jacquet

end Langlands.BaseChange.CyclicJacquetTableRefinement
