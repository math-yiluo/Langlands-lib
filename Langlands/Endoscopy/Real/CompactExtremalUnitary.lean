import Langlands.Endoscopy.Real.CompactExtremalLocalization
import Langlands.Endoscopy.Real.CompactTypePhase
import Langlands.Endoscopy.Real.CompactTypeSupport
import Langlands.Endoscopy.Real.MixedUnitaryBinary

/-! # Compact normalization for two positive unitary blocks -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.CompactExtremal

open SimultaneousTransfer Whittaker
open scoped Classical Matrix

universe u v w
variable {n p q : ℕ} {A B : Tests.{u,v}} {rows : Matching A B}

/-- Rank-one Jacquet identity at the highest vector, before identifying any
    operator scalar. The two root measures are both Euclidean area. -/
def JacquetLocalCoefficientStatement : Prop :=
  ∀ a b : ℤ, b < a → ∀ f : Langlands.GeneralLinear 2 ℂ → ℂ,
    IsMinimalTypeVector ![a,b] f →
    jacquetFunctional psiC (rightTranslate (signedJ 2) f) ≠ 0 ∧
    jacquetFunctional psiC f * localFactor (a-b) =
      integralFactor (a-b) * jacquetFunctional psiC (rightTranslate (signedJ 2) f)

theorem rankOne_of_jacquet (hmul : MinimalTypeMultiplicityOneStatement)
    (hj : JacquetLocalCoefficientStatement) : RankOnePhaseStatement := by
  intro a b hb ℓ hℓ T f hvec
  have hm : StrictAnti (![a,b] : Weight 2) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨c, hc⟩ := exists_actsOnMinimalTypeBy hmul hm hvec T
  obtain ⟨hne, hval⟩ := hj a b hb f hvec
  have hd := sub_pos.mpr hb
  have hL : localFactor (a-b) ≠ 0 := by
    intro he
    have hz := ratio hd
    rw [he, div_zero] at hz
    exact zpow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero) hz.symm
  have he : c = (-Complex.I) ^ (a-b) := by
    rw [scalar_eq_jacquetRatio hℓ T hvec hc hne, jacquetRatio, ← ratio hd]
    exact (div_eq_div_iff hne hL).mpr hval
  exact he ▸ hc

/-- Identification of the induced map on the highest multiplicity space.
    The operator on the minimal compact type is `π(J⁻¹)T`. -/
def MinimalAction {W : Type w} [AddCommGroup W] [Module ℂ W]
    (U : W →ₗ[ℂ] W) : {n : ℕ} → Weight n → Prop
  | 0, _ => False
  | r+1, m => ∃ ℓ : glFunctionals psiC r (angularRepresentation (r+1) m),
      IsJacquetFunctional ℓ ∧
      ∃ T : WhittakerTwist (complexTwist (r+1)) (angularRepresentation (r+1) m) ℓ,
      ∃ f : Langlands.GeneralLinear (r+1) ℂ → ℂ, IsMinimalTypeVector m f ∧
      ∀ b : ℂ, ActsOnMinimalTypeBy (T.op : angularPrincipalSeries (r+1) m →ₗ[ℂ] _) f b →
        U = b • 1

/-- Finite multiplicities, the central square and the minimal action, before
    evaluating any scalar or tracing the action. -/
def CompactSpectrum (m : Weight n) (a : Weight n → ℂ) : Prop :=
  ∃ (V : {k : Weight n // Antitone k} → Type w) (_ : ∀ k, AddCommGroup (V k))
    (_ : ∀ k, Module ℂ (V k)) (_ : ∀ k, FiniteDimensional ℂ (V k))
    (U : ∀ k, V k →ₗ[ℂ] V k),
    (∀ k, (Module.finrank ℂ (V k) : ℤ) = kostantMultiplicity k.val m) ∧
    (∀ k, U k * U k = centralValue m • 1) ∧
    (∀ hm : Antitone m, MinimalAction (U ⟨m, hm⟩) m) ∧ a = typeCoefficient U

/-- Phase input in the degree under consideration. -/
def PhaseAt : {n : ℕ} → Weight n → Prop
  | 0, _ => False
  | r+1, m => CompactTypeScalarIs r m (spectralPhase m)

lemma phaseAt_of_factors {m : Weight n} (hn : 0 < n) (hm : StrictAnti m)
    (hf : PhaseFactorizationStatement) (h₁ : RankOnePhaseStatement) : PhaseAt m := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ r => exact compactTypePhase_of_factorization hf h₁ r m hm

lemma phaseAt_two {m : Weight 2} (hm : StrictAnti m) (h₁ : RankOnePhaseStatement) :
    PhaseAt m := by
  have he : phaseExponent m = m 0 - m 1 := by
    rw [phaseExponent_eq, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_one, Nat.cast_zero]
    ring
  change CompactTypeScalarIs 1 m _
  rw [spectralPhase, he]
  have hm' : ![m 0, m 1] = m := by ext i; fin_cases i <;> rfl
  exact hm' ▸ h₁ (m 0) (m 1) (hm (by decide : (0 : Fin 2) < 1))

lemma MinimalAction.scalar {W : Type w} [AddCommGroup W] [Module ℂ W]
    {U : W →ₗ[ℂ] W} {m : Weight n} (h : MinimalAction U m) (hm : StrictAnti m)
    (hφ : PhaseAt m) :
    U = jacquetProduct m • 1 := by
  cases n with
  | zero => exact False.elim h
  | succ r =>
    obtain ⟨ℓ, hℓ, T, f, ht, hu⟩ := h
    have he : spectralPhase m = jacquetProduct m := by
      rw [phase_identity hm, spectralPhase, phaseExponent_eq]
      rfl
    rw [← he]
    exact hu _ (hφ ℓ hℓ T f ht)

theorem CompactSpectrum.coefficients {m : Weight n} {a : Weight n → ℂ}
    (h : CompactSpectrum.{w} m a) (hm : StrictAnti m)
    (hφ : PhaseAt m) :
    Supported m a ∧ Growth a ∧ a m = jacquetProduct m := by
  obtain ⟨V, hV, hM, hF, U, hd, hsq, hmin, rfl⟩ := h
  have hc : ‖centralValue m‖ = 1 := by simp [centralValue, norm_zpow]
  refine ⟨typeCoefficient_supported U hd, typeCoefficient_growth U hd
    (fun k => ⟨_, hc, hsq k⟩), ?_⟩
  have hdim : Module.finrank ℂ (V ⟨m, hm.antitone⟩) = 1 := by
    have he := hd ⟨m, hm.antitone⟩
    rw [kostantMultiplicity_self hm.antitone] at he
    exact_mod_cast he
  rw [typeCoefficient, dite_eq_left hm.antitone, (hmin hm.antitone).scalar hm hφ,
    map_smul, LinearMap.trace_one, hdim, Nat.cast_one, smul_eq_mul, mul_one]

/-- Change of denominator notation and parentheses in the geometric formula. -/
lemma closed_eq (m : Weight n) (z : Point n) :
    MixedUnitary.closed m z = torusPhase m * regularRatio m z := by
  have he : MixedUnitary.twiceR n = 2 • rho n := by
    ext i
    simp [MixedUnitary.twiceR, rho, two_mul]
  rw [MixedUnitary.closed, he, regularRatio, ← mul_div_assoc, ← mul_assoc]
  rfl

abbrev EntriesOn (p q : ℕ) := Point (p+q) → MixedUnitary.Shuffle p q → MixedUnitary.Entries

/-- The two stable sums at the signed squared norm, in the chosen block order. -/
def packetProduct (F : MixedUnitary.Members p) (G : MixedUnitary.Members q)
    (z : Point (p+q)) (i : MixedUnitary.Shuffle p q) : ℂ :=
  let y := MixedUnitary.normTuple (z ∘ i.val)
  MixedUnitary.packet F (MixedUnitary.fstBlock p q y) *
    MixedUnitary.packet G (MixedUnitary.sndBlock p q y)

def density (E : EntriesOn p q) (F : MixedUnitary.Members p) (G : MixedUnitary.Members q) :=
  pullback (fun z i => (E z i).artin) (fun z i => (E z i).jac)
    (fun z i => (E z i).fullRatio) (packetProduct F G)

theorem density_eq (H : MixedUnitary.ReductionStatement) {d : MixedUnitary.Datum p q}
    {m : Weight (p+q)} (hm : d.Ordered m) {E : EntriesOn p q}
    (hE : ∀ z, Regular z → ∀ i, ∃ t, MixedUnitary.Absolute d (z ∘ i.val) t (E z i))
    {F : MixedUnitary.Members p} {G : MixedUnitary.Members q}
    (hF : MixedUnitary.Individual d.l F) (hG : MixedUnitary.Individual d.h G) :
    ∀ z, Regular z → density E F G z = torusPhase m * regularRatio m z := by
  intro z hz
  rw [← closed_eq, ← MixedUnitary.geometric_eq_closed H d m hm z hz (E z) (hE z hz) F G hF hG]
  apply Finset.sum_congr rfl
  intro i _
  exact (mul_assoc _ _ _).symm

/-- Restriction of the spectral expansion at representatives of the signed chart. -/
def Restricts (a : Weight n → ℂ) (X : Langlands.GeneralLinear n ℂ → ℂ) : Prop :=
  ∀ δ : Point n → Langlands.GeneralLinear n ℂ,
    (∀ z, Regular z → MixedUnitary.Represents (δ z) z) → RegularRestriction a (X ∘ δ)

/-- Regular Weyl formulas on the same chart, with individual orbital entries
    and matching stable character values. -/
def RegularPatches {I : Type} [Fintype I] (rows : Matching A B)
    (N : A.Test →ₗ[ℂ] ℂ) (S : B.Q →ₗ[ℂ] ℂ) (X : Langlands.GeneralLinear n ℂ → ℂ)
    (E : Point n → I → MixedUnitary.Entries) (P : Point n → I → ℂ) : Prop :=
  ∃ δ : Point n → Langlands.GeneralLinear n ℂ,
    (∀ z, Regular z → MixedUnitary.Represents (δ z) z) ∧ ContinuousOn (X ∘ δ) {x | Regular x} ∧
    LocalizedTransfer rows N S (X ∘ δ) (fun z i => (E z i).artin) (fun z i => (E z i).jac)
      (fun z i => (E z i).fullRatio) P ∧
    ContinuousOn (pullback (fun z i => (E z i).artin) (fun z i => (E z i).jac)
      (fun z i => (E z i).fullRatio) P) {x | Regular x}

/-- Local scalar comparison for a positive mixed pair of blocks. -/
theorem normalize_unitary (hs : SeriesStatement) (hw : WallExtensionStatement)
    (hp : PolynomialStatement) (hf : PhaseFactorizationStatement) (h₁ : RankOnePhaseStatement)
    (H : MixedUnitary.ReductionStatement) {d : MixedUnitary.Datum p q}
    {m : Weight (p+q)} (hm : d.Ordered m) (hgap : Separated m (clearingPower (p+q)))
    {a : Weight (p+q) → ℂ} (ha : CompactSpectrum.{w} m a)
    {X : Langlands.GeneralLinear (p+q) ℂ → ℂ} (hr : Restricts a X)
    {E : EntriesOn p q} (hE : ∀ z, Regular z → ∀ i,
      ∃ t, MixedUnitary.Absolute d (z ∘ i.val) t (E z i))
    {F : MixedUnitary.Members p} {G : MixedUnitary.Members q}
    (hF : MixedUnitary.Individual d.l F) (hG : MixedUnitary.Individual d.h G)
    {N : A.Test →ₗ[ℂ] ℂ} {S : B.Q →ₗ[ℂ] ℂ} {T : A.Q →ₗ[ℂ] B.Q}
    (ht : RegularPatches rows N S X E (packetProduct F G)) (hT : rows.IsTransfer T)
    {c : ℂ} (hc : N = c • S.comp (T.comp A.classOf)) :
    Normalized (LocalFormPair.ofTransfer N S (T.comp A.classOf)) c := by
  have hφ := phaseAt_of_factors (Nat.add_pos_left d.left.1 q) hm.1 hf h₁
  obtain ⟨hu, hg, hj⟩ := ha.coefficients hm.1 hφ
  obtain ⟨δ, hδ, hχ, hl, hcont⟩ := ht
  exact normalize hs hw hp hgap hu hg hj (hr δ hδ) (chartLimits_of_transfer hl hχ hcont hT)
    (density_eq H hm hE hF hG) hc

section Binary

/-- Larger and smaller of the two embedded angular powers. -/
def pairWeights (d : MixedUnitary.Datum 1 1) : Weight 2 :=
  ![max (d.l 0 + d.e) (d.h 0 + d.f), min (d.l 0 + d.e) (d.h 0 + d.f)]

def pairEntries (d : MixedUnitary.Datum 1 1) (z : Point 2) (i : Fin 2) :=
  MixedUnitary.binaryEntries d.e d.f (z i) (z (1-i))

def pairPacket (d : MixedUnitary.Datum 1 1) (z : Point 2) (i : Fin 2) : ℂ :=
  (-Complex.I * z i) ^ d.l 0 * (Complex.I * z (1-i)) ^ d.h 0

lemma pair_eq (d : MixedUnitary.Datum 1 1) (z : Point 2) (hz : Regular z) :
    pullback (fun x i => (pairEntries d x i).artin) (fun x i => (pairEntries d x i).jac)
      (fun x i => (pairEntries d x i).fullRatio) (pairPacket d) z =
      torusPhase (pairWeights d) * regularRatio (pairWeights d) z := by
  have hne : z 0 ^ 2 ≠ z 1 ^ 2 := fun e => zero_ne_one (hz.2 e)
  have he := (MixedUnitary.binary_calculation d (z 0) (z 1) (hz.1 _) (hz.1 _) hne).2.2
  have hz' : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
  rw [hz'] at he
  rw [← closed_eq, pairWeights, ← he, pullback, Fin.sum_univ_two]
  simp only [pairEntries, pairPacket, sub_zero, sub_self, MixedUnitary.binaryTerm,
    MixedUnitary.Entries.pullback, mul_assoc]

/-- With two singleton blocks both assignments are evaluated directly.
    No higher-rank shuffle or long-element factorization is needed. -/
theorem normalize_singletons (hs : SeriesStatement) (hw : WallExtensionStatement)
    (hp : PolynomialStatement) (h₁ : RankOnePhaseStatement) (d : MixedUnitary.Datum 1 1)
    (k : ℤ) (hk : pairWeights d 0 - pairWeights d 1 = 2*k + 1) (hl : 12 ≤ k)
    {a : Weight 2 → ℂ} (ha : CompactSpectrum.{w} (pairWeights d) a)
    {X : Langlands.GeneralLinear 2 ℂ → ℂ} (hr : Restricts a X)
    {N : A.Test →ₗ[ℂ] ℂ} {S : B.Q →ₗ[ℂ] ℂ} {T : A.Q →ₗ[ℂ] B.Q}
    (ht : RegularPatches rows N S X (pairEntries d) (pairPacket d)) (hT : rows.IsTransfer T)
    {c : ℂ} (hc : N = c • S.comp (T.comp A.classOf)) :
    Normalized (LocalFormPair.ofTransfer N S (T.comp A.classOf)) c ∧
      a (pairWeights d) = (-1 : ℂ) ^ k * (-Complex.I) ∧ torusPhase (pairWeights d) ^ 2 = -1 := by
  have hm : StrictAnti (pairWeights d) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    omega
  obtain ⟨hu, hg, hj⟩ := ha.coefficients hm (phaseAt_two hm h₁)
  obtain ⟨δ, hδ, hχ, hlocal, hcont⟩ := ht
  exact normalize_mixed hs hw hp k hk hl hu hg hj (hr δ hδ)
    (chartLimits_of_transfer hlocal hχ hcont hT) (pair_eq d) hc

end Binary

end Langlands.Endoscopy.Real.CompactExtremal
