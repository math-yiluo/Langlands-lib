import Langlands.Covering.CentralCoverNestedSplitPolynomial
import Langlands.Covering.CentralCoverSplitExponentLocalization

/-! Simultaneous restriction of the real exponents of nested covering constant terms. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Multiplicative
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints

private theorem exists_forall_finset_character_ne {D Idx : Type*} [Group D]
    (hPow : ∀ n : ℕ, n ≠ 0 → Function.Surjective fun d : D => d ^ n)
    (S : Finset Idx) (χ : Idx → D →* ℂˣ) (ψ : D →* ℂˣ)
    (hne : ∀ i ∈ S, χ i ≠ ψ) : ∃ d : D, ∀ i ∈ S, χ i d ≠ ψ d := by
  classical
  let r (i : Idx) : D →* ℂˣ := χ i * ψ⁻¹
  by_contra! h
  have hCover : ⋃ i ∈ S, (1 : D) • ((r i).ker : Set D) = Set.univ := by
    refine Set.eq_univ_of_forall fun d => ?_
    obtain ⟨i, hi, he⟩ := h d
    refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
    rw [one_smul, SetLike.mem_coe, MonoidHom.mem_ker]
    simp [r, he]
  obtain ⟨i, hi, hfin⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hCover
  apply hne i hi
  apply MonoidHom.ext
  intro d
  obtain ⟨c, rfl⟩ := hPow (r i).ker.index hfin.index_ne_zero d
  have hker := (r i).ker.pow_index_mem c
  rw [MonoidHom.mem_ker] at hker
  exact mul_inv_eq_one.mp hker

universe u v w

namespace CoverStandardRadicalLifts

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {E : Type v} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* AdelicGroupPoints F G}
  {σ : rationalSubgroup F G →* E} (j : CoverStandardRadicalLifts fam π σ)
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {R : StandardIndex F G fam.i fam.ν} (sR : CoverPositiveSplitSection fam π R)
  {Idx : Type w} [Fintype Idx] (Q : Idx → StandardIndex F G fam.i fam.ν) (hQ : ∀ i, Q i ≤ R)
  (s : ∀ i, CoverPositiveSplitSection fam π (Q i))
  (S : ∀ i, Finset (ComplexCharacterParameter F (fam.P (Q i))))
  (parts : ∀ i, ComplexCharacterParameter F (fam.P (Q i)) → E → ℂ)
  (k : ∀ i, ComplexCharacterParameter F (fam.P (Q i)) → ℕ)
  (i₀ : Idx) (nu : ComplexCharacterParameter F (fam.P (Q i₀))) (f : E → ℂ)

local notation "Λ" => MonoidHom.range (parabolicRationalLift σ (Standard.parabolicHom fam.i fam.ν ∅))
local notation "D" => Multiplicative (RealCharacterDual F (fam.P R))
local notation "L[" i "]" => ComplexCharacterParameter F (fam.P (Q i))
local notation "logFrom[" i "]" => CoverPositiveSplitSection.nestedLog (s i) sR (hQ i)

/-- Agreement of the absolute values of two parameters on the larger split component. -/
def SameRealRestriction {P Q : StandardIndex F G fam.i fam.ν}
    (hPR : P ≤ R) (hQR : Q ≤ R) (nu : ComplexCharacterParameter F (fam.P P))
    (mu : ComplexCharacterParameter F (fam.P Q)) : Prop :=
  ∀ b : fam.positiveSplitComponent R,
    ‖parameterPower F (fam.P Q) mu (fam.splitLift hQR b)‖ =
      ‖parameterPower F (fam.P P) nu (fam.splitLift hPR b)‖

local notation "agrees" => fun i => SameRealRestriction (hQ i₀) (hQ i) nu

open scoped Classical in
/-- A single split-translation polynomial retains only terms whose absolute-value
characters on the larger split component agree with the selected character. -/
def CoverNestedSplitFilterStatement : Prop :=
  have := ‹Fintype Idx›;
  have := hπ
  have := hσ
  have := ‹IsTopologicalGroup E›
  Continuous f → IsLeftInvariantUnder Λ f →
  (∀ i, j.constantTerm (Q i) f = ∑ mu ∈ S i, parts i mu) →
  (∀ i mu, mu ∈ S i → HasCoverSplitExponentOfDegree (s i).lift mu (k i mu) (parts i mu)) →
  nu ∈ S i₀ → parts i₀ nu ≠ 0 →
  ∃ (a : D) (p : ℂ[X]),
    let g := aeval (leftTranslationEnd (sR.lift a)) p (j.constantTerm R f)
    let filtered (i : Idx) (mu : L[i]) := aeval (leftTranslationEnd (sR.lift a)) p (parts i mu)
    j.constantTerm (Q i₀) g ≠ 0 ∧
      ∀ i, j.constantTerm (Q i) g = ∑ mu ∈ (S i).filter (agrees i), filtered i mu ∧
        ∀ mu, mu ∈ S i → HasCoverSplitExponentOfDegree (s i).lift mu (k i mu) (filtered i mu)

set_option maxHeartbeats 2400000 in
theorem coverNestedSplitFilter : j.CoverNestedSplitFilterStatement hπ hσ sR Q hQ s S parts k i₀ nu f := by
  intro hf hΛ hsum hdeg hnu hnonzero
  classical
  let χ (i : Idx) (mu : L[i]) : D →* ℂˣ :=
    (parameterCharacter F (fam.P (Q i)) mu).comp ((s i).base.toMonoidHom.comp logFrom[i])
  let bad := ((Finset.univ : Finset Idx).sigma S).filter fun z => ¬ agrees z.1 z.2
  have hχ (i : Idx) (mu : L[i]) (a : D) :
      (χ i mu a : ℂ) = parameterPower F (fam.P (Q i)) mu (fam.splitLift (hQ i) ⟨sR.base a, sR.mem a⟩) := by
    change parameterPower F (fam.P (Q i)) mu ((s i).base (logFrom[i] a)) = _
    rw [show (s i).base (logFrom[i] a) = (fam.splitLift (hQ i) ⟨sR.base a, sR.mem a⟩).val from
      (s i).base_nestedArgument sR (hQ i) a]
  have hne (z : Sigma fun i => L[i]) (hz : z ∈ bad) : χ z.1 z.2 ≠ χ i₀ nu := by
    intro he
    apply (Finset.mem_filter.mp hz).2
    intro b
    let a : D := ofAdd (characterLog F (fam.P R) b.val)
    have hb : (⟨sR.base a, sR.mem a⟩ : fam.positiveSplitComponent R) = b :=
      Subtype.ext (sR.inv_log b.val b.property)
    have h := DFunLike.congr_fun he a
    have hv := congrArg (fun c : ℂˣ => ‖(c : ℂ)‖) h
    simpa only [hχ, hb] using hv
  have hPow (n : ℕ) (hn : n ≠ 0) : Function.Surjective fun a : D => a ^ n := by
    intro a
    refine ⟨ofAdd ((n : ℝ)⁻¹ • a.toAdd), toAdd.injective ?_⟩
    change n • ((n : ℝ)⁻¹ • a.toAdd) = a.toAdd
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]
  obtain ⟨a, ha⟩ := exists_forall_finset_character_ne hPow bad (fun z => χ z.1 z.2) (χ i₀ nu) hne
  let T := leftTranslationEnd (sR.lift a)
  let r (i : Idx) (mu : L[i]) : ℂ[X] := (X - C (χ i mu a : ℂ)) ^ (k i mu + 1)
  let p : ℂ[X] := ∏ z ∈ bad, r z.1 z.2
  have hshift (i : Idx) : (s i).lift (logFrom[i] a) = sR.lift a :=
    (s i).lift_nestedLog hπ sR (hQ i) a
  have hroot (i : Idx) (mu : L[i]) (hm : mu ∈ S i) : aeval T (r i mu) (parts i mu) = 0 := by
    have hr : (χ i mu a : ℂ) = Complex.exp (complexParameterPairing F (fam.P (Q i)) mu
        (logFrom[i] a).toAdd) := by
      change parameterPower F (fam.P (Q i)) mu ((s i).base (logFrom[i] a)) = _
      rw [parameterPower, (s i).log]
    have h := coverSplitExponentPolynomial (s i).lift mu (k i mu) (parts i mu)
      (hdeg i mu hm) (logFrom[i] a).toAdd
    change aeval (leftTranslationEnd ((s i).lift (logFrom[i] a)))
      ((X - C (Complex.exp (complexParameterPairing F (fam.P (Q i)) mu (logFrom[i] a).toAdd))) ^
        (k i mu + 1)) (parts i mu) = 0 at h
    rw [hshift, ← hr] at h
    exact h
  have hkill (i : Idx) (mu : L[i]) (hm : mu ∈ S i) (hbad : ¬ agrees i mu) :
      aeval T p (parts i mu) = 0 := by
    have hmem : (⟨i, mu⟩ : Sigma fun i => L[i]) ∈ bad := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hm⟩, hbad⟩
    have hp := bad.prod_erase_mul (fun z => r z.1 z.2) hmem
    change (∏ z ∈ bad.erase ⟨i, mu⟩, r z.1 z.2) * r i mu = p at hp
    rw [← hp, map_mul, Module.End.mul_apply, hroot i mu hm, map_zero]
  have hkeep : aeval T p (parts i₀ nu) ≠ 0 := by
    intro hz
    have hc (z : Sigma fun i => L[i]) (hz : z ∈ bad) : IsCoprime (r z.1 z.2) (r i₀ nu) := by
      have he : (χ z.1 z.2 a : ℂ) ≠ (χ i₀ nu a : ℂ) := fun h => ha z hz (Units.ext h)
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr he).isUnit).pow
    obtain ⟨d, e, he⟩ := IsCoprime.prod_left (t := bad) hc
    change d * p + e * r i₀ nu = 1 at he
    have h := congrArg (fun q : ℂ[X] => aeval T q (parts i₀ nu)) he
    rw [map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply, hz, map_zero,
      map_mul, Module.End.mul_apply, hroot i₀ nu hnu, map_zero, zero_add, map_one, Module.End.one_apply] at h
    exact hnonzero h.symm
  let g := aeval T p (j.constantTerm R f)
  let filtered (i : Idx) (mu : L[i]) := aeval T p (parts i mu)
  have hfiltered (i : Idx) (mu : L[i]) (hm : mu ∈ S i) :
      HasCoverSplitExponentOfDegree (s i).lift mu (k i mu) (filtered i mu) := by
    simpa only [filtered, T, hshift i] using (hdeg i mu hm).aeval (logFrom[i] a) p
  have hCT (i : Idx) : j.constantTerm (Q i) g = ∑ mu ∈ (S i).filter (agrees i), filtered i mu := by
    have ht := j.coverNestedSplitPolynomial hπ hσ sR a p f (hQ i) hf hΛ
    change j.constantTerm (Q i) g = aeval T p (j.constantTerm (Q i) f) at ht
    rw [ht, hsum i, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun mu hm => ?_
    by_cases h : agrees i mu
    · simp [h, filtered]
    · simp [h, hkill i mu hm h]
  refine ⟨a, p, ?_, fun i => ⟨hCT i, hfiltered i⟩⟩
  change j.constantTerm (Q i₀) g ≠ 0
  intro hz
  have hsum₀ := (hCT i₀).symm.trans hz
  let S₀ := (S i₀).filter (agrees i₀)
  have hn₀ : nu ∈ S₀ := Finset.mem_filter.mpr ⟨hnu, fun _ => rfl⟩
  have hLoc := coverSplitExponentLocalization fam (Q i₀) (s i₀).lift (∅ : Finset Unit)
    (fun _ => nu) (fun _ => 0) S₀ (filtered i₀)
    (fun mu hm => ⟨k i₀ mu, hfiltered i₀ mu (Finset.mem_filter.mp hm).1⟩)
    (fun _ => by simp [S₀, hsum₀]) nu hn₀ hkeep
  simp at hLoc

end CoverStandardRadicalLifts

end Langlands.Covering.CentralCover
