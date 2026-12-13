import Langlands.Covering.KazhdanPatterson.KPRealQuarterTurnRootLaws
import Langlands.Covering.KazhdanPatterson.KPRealQuarterTurnContinuation
import Langlands.Covering.KazhdanPatterson.KPRealOppositeFlatSlice
import Langlands.Representation.NormalizedIntertwining.Archimedean.KPArchimedeanCorootWeights

/-! # Inverting a real quarter turn on adelic flat sections -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open NumberField Set MeasureTheory Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear.PositiveSpherical
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.Archimedean.RealBlockRotation Langlands.Global.HeckeFunctionalEquation
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open scoped Classical

namespace Langlands.KazhdanPatterson

universe u w

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type w} [CommGroup A]

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  {i j : Fin (m + 1)} {v : NumberField.InfinitePlace K} (hv : v.IsReal) (χ : HeckeCharacter K)
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "V" => (Fin (m + 1) → ℂ)

local notation "dᵥ" => realCompletionCharacterData hv (χ.infiniteComponent v)
open Langlands.Archimedean.RealSwapLandingRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

local notation "r" => (m + 1)
local notation "P" => ArchimedeanPlaceModel.ofIsReal hv
local notation "W" => (P).coveredFactor p
local notation "ι" => (W).subtype
local notation "q" => (Sum.inl ⟨v, hv⟩ : ArchimedeanPlaceIndex K)
open RankinSelbergGlobal.RealIwasawa Langlands.Global.PrimitiveAdelicHeight
open Langlands.Whittaker
local notation "Q" => (P).coveredFactorProjection p
local notation "T" => {g : E | (P).component (p g) ∈ unitaryCompact ℝ r}
local notation "H" => (fun (ν : V) (g : E) => borelIwasawaHeightCharacter ν (p g))
local notation "diag" => GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)

omit [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension] in
private theorem htDiag (ν : V) (z : Fin r → Ideles K) {b : E} (hb : p b = diag z) (g : E) :
    H ν (b * g) = borelHeightCharacter ν z * H ν g := by
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  dsimp only
  rw [map_mul, hb, borelIwasawaHeightCharacter_eq_borelHeightCharacter ν (ht.diagonal_mul z),
    borelIwasawaHeightCharacter_eq_borelHeightCharacter ν ht, borelHeightCharacter_mul]

omit [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension] in
private theorem htCoroot (hne : i ≠ j) (ν : V) (t : ℝ) {b : E}
    (hb : p b = (P).inclusion r (realAnglePositiveCoroot i j t)) (g : E) :
    H ν (b * g) = Complex.exp ((ν i - ν j) * (t : ℂ)) * H ν g := by
  let x : Ioi (0 : ℝ) := ⟨Real.exp t, Real.exp_pos t⟩
  let z := (P).unitIdele (archimedeanPositiveUnit ℝ x)
  have he : kpCorootTuple i j z = kpAdelicCorootCoordinates i j z := by
    funext l
    by_cases hli : l = i <;> by_cases hlj : l = j <;>
      simp [kpAdelicCorootCoordinates, kpCorootTuple_apply, Pi.mulSingle_eq_of_ne,
        hli, hlj, hne, hne.symm]
  rw [inclusion_realAnglePositiveCoroot P hne, kpCorootMatrix, MonoidHom.comp_apply] at hb
  change p b = diag (kpCorootTuple i j z) at hb
  rw [he] at hb
  rw [htDiag D ν _ hb, borelHeightCharacter_unitIdele_coroot P hne ν x,
    show (P).place.mult = 1 from hv.mult_eq_one, Nat.cast_one, one_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr x.property.ne'),
    ← Complex.ofReal_log x.property.le, show Real.log (x : ℝ) = t from Real.log_exp t, mul_comm _ (ν i - ν j)]

variable (hA : ∀ a : A, a ^ n = 1)
local notation "L" => (show upperUnipotent r ℝ →* W from kpArchimedeanUpperSplitting D hA q)

omit [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension] in
private theorem htUnip (ν : V) (u : upperUnipotent r ℝ) (g : E) :
    H ν (ι (L u) * g) = H ν g := by
  have hu : p (ι (L u)) ∈ upperUnipotent r (Adeles K) := by
    rw [show p (ι (L u)) = (P).inclusion r (Q (L u)) from
      ((P).inclusion_coveredFactorProjection p (L u)).symm, show Q (L u) = u.val from
      projection_kpArchimedeanUpperSplitting D hA q u]
    exact ((P).upperUnipotentInclusion u).property
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  have ht' : IsBorelIwasawaDiagonal (p (ι (L u) * g)) t := by
    rw [map_mul]
    simpa only [one_mul] using ht.mul_left (s := 1) hu.1 (fun i => by simpa using hu.2 i)
  exact (borelIwasawaHeightCharacter_eq_borelHeightCharacter ν ht').trans
    (borelIwasawaHeightCharacter_eq_borelHeightCharacter ν ht).symm

omit [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension] in
private theorem flatDecompose (g' : E) : ∃ (g : E) (d : Fin r → ℝˣ) (b : W)
    (u : upperUnipotent r ℝ), g ∈ T ∧ Q b = Iwasawa.diagonalUnits (d ^ n) ∧
      ι (b * L u) * g = g' := by
  let gReal := (P).component (p g')
  let y := alpha gReal
  let d : Fin r → ℝˣ := fun i => Units.mk0 (Real.exp (y i / n)) (Real.exp_pos _).ne'
  let bdiag := Iwasawa.diagonalUnits (d ^ n)
  have hd : bdiag = torus y := by
    apply Units.ext
    rw [show bdiag = Iwasawa.diagonalUnits (d ^ n) from rfl, Iwasawa.diagonalUnits_val, torus_val]
    congr 1
    funext i
    rw [Pi.pow_apply]
    change (Real.exp (y i / n)) ^ n = Real.exp (y i)
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  let z := npart gReal
  let u : upperUnipotent r ℝ := ⟨bdiag⁻¹ * z.val * bdiag, by
    simpa only [map_inv, inv_inv, bdiag] using
      diagonalUnits_conj_mem_upperUnipotent (d ^ n)⁻¹ z.property⟩
  obtain ⟨b, hb⟩ := (P).coveredFactorProjection_surjective p
    (kpNumberFieldAdelicProjection_surjective D) bdiag
  let g := (ι (b * L u))⁻¹ * g'
  refine ⟨g, d, b, u, ?_, hb, mul_inv_cancel_left _ _⟩
  have hIwa : bdiag * u.val * (kpart gReal).val = gReal := by
    calc
      _ = z.val * torus y * (kpart gReal).val := by
        rw [← hd]
        change bdiag * (bdiag⁻¹ * z.val * bdiag) * (kpart gReal).val = _
        group
      _ = _ := npart_mul_torus_mul_kpart gReal
  change ((P).component.comp p) ((ι (b * L u))⁻¹ * g') ∈ unitaryCompact ℝ r
  rw [map_mul, map_inv, show ((P).component.comp p) (ι (b * L u)) = Q (b * L u) from rfl,
    map_mul, hb, show Q (L u) = u.val from projection_kpArchimedeanUpperSplitting D hA q u]
  change (bdiag * u.val)⁻¹ * gReal ∈ _
  rw [← hIwa, inv_mul_cancel_left]
  exact (kpart gReal).property

local notation "gap" => (fun ν : V => (n : ℂ) * (ν i - ν j))
local notation "turn" => (fun (b : E) (x : ℝ → E) (F : V → E → ℂ) (ν : V) (y : E) (t : ℝ) =>
  F ν (b * x t * y))
local notation "R" => (fun (ν' η : V) (g : E) => H η g * (H ν' g)⁻¹)

omit [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension] in
private theorem htDiff (g : E) : Differentiable ℂ (fun ν => H ν g) := by
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  simp only [borelIwasawaHeightCharacter_eq_borelHeightCharacter _ ht]
  exact differentiable_borelHeightCharacter _

omit [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension] in
private theorem htShift (ν' : V) (d : Fin r → ℝˣ) (b : W) (hb : Q b = Iwasawa.diagonalUnits d) :
    ∃ B : V → ℂ, Differentiable ℂ B ∧ B ν' = 1 ∧ ∀ η g, R ν' η (ι b * g) = B η * R ν' η g := by
  let z := fun i => (P).unitIdele.toMonoidHom (d i)
  have he : p (ι b) = diag z := by
    change p (↑b : E) = _
    rw [← (P).inclusion_coveredFactorProjection p, hb, (P).inclusion_diagonalUnits]
  refine ⟨fun η => borelHeightCharacter η z * (borelHeightCharacter ν' z)⁻¹,
    (differentiable_borelHeightCharacter _).mul_const _,
    mul_inv_cancel₀ (borelHeightCharacter_ne_zero _ _), ?_⟩
  intro η g
  dsimp only
  have h (ξ : V) := htDiag D ξ _ he g
  dsimp only at h
  rw [h, h, mul_inv]
  ring

omit [IsTopologicalGroup D.cocycle.Extension] in
private theorem flatDiag (F : V → E → ℂ)
    (hind : ∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν ω) (F ν))
    (d : Fin r → ℝˣ) (b : W) (hb : Q b = Iwasawa.diagonalUnits (d ^ n)) :
    ∃ B : V → ℂ, Differentiable ℂ B ∧ ∀ η g, F η (ι b * g) = B η * F η g := by
  let e : M := ⟨ι b, by
    change p (↑b : E) ∈ kpPowerCenterImage K r n c
    rw [← (P).inclusion_coveredFactorProjection p, hb, (P).inclusion_diagonalUnits]
    convert diagonalMatrixUnits_pow_mem_kpPowerCenterImage (n := n) c
      (fun i => (P).unitIdele.toMonoidHom (d i)) using 2
    funext i
    simp only [Pi.pow_apply, map_pow]⟩
  let J := (borelHalfModulus p ⟨e, kpPowerCenterPreimage_le_borelPreimage D c e.property⟩ : ℂ)
  refine ⟨fun η => (kpEisensteinTwist D c η ω e : ℂ) * J, ?_, fun η g => (hind η).1 e g⟩
  simp only [kpEisensteinTwist_apply]
  exact ((differentiable_borelHeightCharacter _).const_mul _).mul_const _

omit [IsTopologicalGroup D.cocycle.Extension] in
private theorem flatUnip (F : V → E → ℂ)
    (hind : ∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν ω) (F ν)) (η : V) (u : upperUnipotent r ℝ) (g : E) :
    F η (ι (L u) * g) = F η g := by
  let hs := kpNumberFieldAdelicProjection_surjective D
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hk := kpNumberFieldAdelicProjection_ker_pow D hA
  let hn := Nat.pos_of_neZero n
  let l := borelUnipotentSplitting hc hk hn hs
  have hl : IsCompatibleBorelLift U l.val := isCompatibleBorelLift_splitting U hn hc hk hs
  have he : ι (L u) = l.val ((P).upperUnipotentInclusion u) :=
    DFunLike.congr_fun (kpArchimedeanPlaceUpperLift P p n hn hs hc hk) u
  rw [he]
  exact invariant_borelLift_of_block U l.val hl (F η) (hind η).2 _ _

open scoped Real

/-- The normalized real root integral and the opposite quarter turn on its
retwisted output, at all adelic base points. -/
def KPRealQuarterTurnFlatInverseStatement : Prop :=
  have := ‹IsTopologicalGroup D.cocycle.Extension›;
  (primitiveRoots n K).Nonempty → IsCoveringMap p → (∀ a : A, a ^ n = 1) →
  ∀ (hij : j.val = i.val + 1), IsKPRootPowerHeckeCharacter D c ω i j χ →
  ∀ (k x a : ℝ → E), Continuous k → k 0 = 1 → (∀ s t, k (s + t) = k s * k t) →
    (∀ t, p (k t) = (P).inclusion r (blockRotation r i t)) →
    Continuous x → x 0 = 1 →
    (∀ t, p (x t) = (P).inclusion r (Matrix.GeneralLinearGroup.transvection i j (by omega) t)) →
    (∀ t, ∃ (b e : ℕ) (h : b + e = r) (y : AdelicBlockUnipotent K b e), x t = U.lift h y) →
    Continuous a → a 0 = 1 → (∀ s t, a (s + t) = a s * a t) →
    (∀ t, p (a t) = (P).inclusion r (realAnglePositiveCoroot i j t)) →
    (∀ θ ∈ Ioo 0 π, k (π / 2) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k θ)) →
  ∀ (f : E → ℂ), Continuous f → IsArchimedeanSmooth p f →
    (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν ω) (flatBorelFamily p f ν)) →
    (∀ g ∈ T, KPRealAngleAmplitude n (dᵥ).parity.val (fun t => f (k t * g))) →
    let F := flatBorelFamily p f
    ∃ N : V → E → ℂ, IsKPSelectedLocalContinuation volume gap (dᵥ).exponent.re
      (dᵥ).lFactor.denominator N id (turn (k (π / 2)) x F) ∧
    ∀ ν ν' : V, ν' i = ν j → ν' j = ν i →
      -1 < (dᵥ).exponent.re + (gap ν).re → (dᵥ).exponent.re + (gap ν).re < 1 →
      let G := fun η g => R ν' η g * N ν g
      ∃ N' : V → E → ℂ, IsKPSelectedLocalContinuation volume gap (-(dᵥ).exponent.re)
        (dᵥ).inverse.lFactor.denominator N' id (turn (k (π / 2))⁻¹ x G) ∧
        ∀ y, N' ν' y = n * F ν y

set_option maxHeartbeats 2600000 in
theorem kpRealQuarterTurnFlatInverse :
    KPRealQuarterTurnFlatInverseStatement D c hv χ U ω (i := i) (j := j) := by
  intro hζ hp hA hij hχ k x a hk hk₀ hkadd hkproj hx hx₀ hxproj hxU ha ha₀ haadd haproj hchart
    f hfc hfs hind hamp F
  obtain ⟨N, hN⟩ := kpRealQuarterTurnContinuation D c hv χ U ω hζ hp hA hij hχ k x a hk hkproj
    hx hxproj hxU ha₀ haadd haproj hchart f hfc hfs hind
  refine ⟨N, hN, ?_⟩
  intro ν ν' hi hj hν hν₁ G
  have hne : i ≠ j := by omega
  let d := dᵥ
  let l : upperUnipotent r ℝ →* W := kpArchimedeanUpperSplitting D hA q
  have hx' (t : ℝ) : x t = ι (l (kpRealSimpleRoot hij.symm t)) :=
    (kpRealSimpleRootLift_eq_of_block D hv U hA hij hxproj hxU t).trans
      (kpRealSimpleRootLift_eq_selected D hv hA hij.symm t)
  have hU := flatUnip D c hv U ω hA F hind
  have hF : KPRealRootLaws n i j d x a F := by
    refine ⟨fun η t y => ?_, fun η =>
      (kpRealAngleCovariance hv χ D c U hζ hA hij hχ).1 a ha₀ haadd haproj η _ (hind η)⟩
    rw [hx']
    exact hU _ _ _
  let w : W := ⟨k (π / 2), ⟨_, (hkproj _).symm⟩⟩
  let e : Fin r → ℝˣ := fun z => if z = j then -1 else 1
  let e' : Fin r → ℝˣ := fun z => if z = i then -1 else 1
  have hw : Q w = permutation r ℝ (Equiv.swap i j) * Iwasawa.diagonalUnits e := by
    change (P).component (p (k (π / 2))) = _
    rw [hkproj, (P).component_inclusion, blockRotation_quarterTurn hij]
  have hw' : Q w⁻¹ = permutation r ℝ (Equiv.swap i j) * Iwasawa.diagonalUnits e' := by
    have he : (k (π / 2))⁻¹ = k (-(π / 2)) := by
      rw [inv_eq_iff_mul_eq_one, ← hkadd, add_neg_cancel, hk₀]
    change (P).component (p ((k (π / 2))⁻¹)) = _
    rw [he, hkproj, (P).component_inclusion, blockRotation_neg_quarterTurn hij]
  let a' : ℝ → W := fun t => ⟨a t, ⟨_, (haproj t).symm⟩⟩
  have ha' (s t : ℝ) : a' (s + t) = a' s * a' t := Subtype.ext (haadd _ _)
  have hp' (t : ℝ) : Q (a' t) = realAnglePositiveCoroot i j t := by
    change (P).component (p (a t)) = _
    rw [haproj, (P).component_inclusion]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let hq := (P).coveredFactorProjection_surjective p (kpNumberFieldAdelicProjection_surjective D)
  let hc := (P).coveredFactorProjection_ker_le_center p (kpNumberFieldAdelicProjection_ker_le_center D)
  let ht := (P).coveredFactorProjection_ker_pow p (kpNumberFieldAdelicProjection_ker_pow D hA)
  have hN' : IsKPSelectedLocalContinuation volume gap d.exponent.re d.lFactor.denominator N id
      (fun η y t => F η (ι (w * l (kpRealSimpleRoot hij.symm t)) * y)) := by
    simp only [map_mul, ← hx']
    exact hN
  have hR (η : V) (u : upperUnipotent r ℝ) (g : E) : R ν' η (ι (l u) * g) = R ν' η g := by
    exact congrArg₂ (· * ·) (htUnip D hv hA η u g) (congrArg Inv.inv (htUnip D hv hA ν' u g))
  have hA' (η : V) (t : ℝ) (g : E) : R ν' η (ι (a' t) * g) =
      Complex.exp (((η i - η j) - (ν' i - ν' j)) * (t : ℂ)) * R ν' η g := by
    have h (ξ : V) := htCoroot D hv hne ξ t (haproj t) g
    dsimp only at h
    change borelIwasawaHeightCharacter η (p (a t * g)) *
      (borelIwasawaHeightCharacter ν' (p (a t * g)))⁻¹ = _
    rw [h, h, mul_inv, sub_mul (η i - η j), Complex.exp_sub]
    dsimp only
    ring
  have hG : KPRealRootLaws n i j d.inverse x a G := by
    have he : x = fun t => ι (l (kpRealSimpleRoot hij.symm t)) := funext hx'
    rw [he] at hF ⊢
    exact kpRealQuarterTurnRootLaws hn hq hc ht hij.symm ι d e w hw a' ha' hp' F N hU hF hN'
      ν ν' hi hj hν (R ν') hR hA'
  have hneg := kpRealOppositeAngleChart P i j hp hij k x a hk₀ hkadd (hkproj π)
    hx hx₀ hxproj ha ha₀ haproj hchart
  refine kpRealQuarterTurnInverse (n := n) hne d k x a hk₀ hkadd hchart hneg F N hF hN
    ν ν' hi hj hν hν₁ G hG T ?_ ?_
  · intro g hg
    have hh (η : V) (t : ℝ) : borelIwasawaHeightCharacter η (p (k t * g)) =
        borelIwasawaHeightCharacter η (p g) := by
      rw [map_mul, hkproj]
      simp only [borelIwasawaHeightCharacter, iwasawaNorm_inclusion_mul_of_mem_unitaryCompact
        (blockRotation_mem_unitaryCompact r i t) hg]
    refine ⟨fun η => H η g, fun η => R ν' η g, _, htDiff D g, (htDiff D g).mul_const _,
      mul_inv_cancel₀ (Complex.exp_ne_zero _), hamp g hg, ?_, ?_⟩
    · intro η t
      dsimp only [F]
      rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, hh]
    · intro η t
      dsimp only [G]
      rw [hh, hh]
  · intro y
    obtain ⟨g, z, b, u, hg, hb, rfl⟩ := flatDecompose D hv hA y
    obtain ⟨s, α, B, hα, hB, hmove, hval⟩ := kpRealQuarterTurnTransport hn hq hc ht hij.symm ι
      d e e' w hw hw' F N hU hN' ν ν' hν (R ν') hR _ b hb
      (flatDiag D c hv U ω F hind z b hb) (htShift D hv ν' _) u g
    refine ⟨g, s, α, B, hg, hα, hB, ?_, hval⟩
    intro η t
    have hwx (z : ℝ) : (k (π / 2))⁻¹ * x z = ι (w⁻¹ * l (kpRealSimpleRoot hij.symm z)) := by
      rw [hx', map_mul, map_inv]
      rfl
    dsimp only
    rw [hwx, hwx]
    exact hmove η t

end Langlands.KazhdanPatterson
