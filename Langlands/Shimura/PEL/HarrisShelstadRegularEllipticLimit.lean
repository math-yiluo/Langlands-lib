import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientReduction
import Langlands.Shimura.PEL.HarrisShelstadDiagonalAmbientLimit
import Langlands.Shimura.PEL.HarrisShelstadDiagonalClasses
import Langlands.Shimura.PEL.HarrisShelstadRegularOrbitalIntegral

/-! # The Harris elliptic orbital limit at a regular point -/

noncomputable section

open Algebra Filter MeasureTheory MeasureTheory.Measure NumberField
open scoped Classical Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open private signatureContribution from Langlands.Shimura.PEL.HarrisKottwitzRealTests

open private charpoly_roots_diagonal diagonalParameters diagonalPoint diagonalPoint_matrix
  exists_diagonal_stablyConjugate isCompact_diagonalParameters continuous_diagonalPoint
  charpoly_eq_of_tendsto isStablyConjugate_diagonalPoint_of_charpoly_eq reanchor
  from Langlands.Shimura.PEL.HarrisShelstadCartanReduction

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => (E →+* ℝ)
local notation "P" => pointMatrices D C

section Ambient

variable [Module.Finite ℚ A]

private def orbitPullback (f : G → ℂ) (γ : G) (g : G₁) : ℂ :=
  f (g.val⁻¹ * γ * g.val)

omit C in
private theorem orbitPullback_conj (μ : Measure G₁) [IsHaarMeasure μ]
    (f : G → ℂ) {γ δ : G} (h : IsConj γ δ) (hγ : HasCompactSupport (orbitPullback D f γ)) :
    HasCompactSupport (orbitPullback D f δ) ∧
      (∫ g, orbitPullback D f γ g ∂μ) = ∫ g, orbitPullback D f δ g ∂μ := by
  obtain ⟨x, hx⟩ := exists_normOne_conjugator D h
  have he : orbitPullback D f δ = orbitPullback D f γ ∘ Homeomorph.mulLeft x := by
    funext g
    change f (g.val⁻¹ * δ * g.val) = f ((x.val * g.val)⁻¹ * γ * (x.val * g.val))
    rw [hx, mul_inv_rev]
    simp only [mul_assoc]
  rw [he]
  exact ⟨hγ.comp_homeomorph _, (integral_mul_left_eq_self (orbitPullback D f γ) x).symm⟩

set_option maxHeartbeats 500000 in
private theorem harrisShelstadRegularDiagonalEllipticLimit
    (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) (hμ : IsHaarMeasure μ)
    (f : TestFunction σ χ) (γ₀ : G) (hreg₀ : IsRegularSemisimple D C γ₀)
    (e₀ : IsElliptic D C γ₀) (M₀ : StableClassMeasures D C μ γ₀) (γ : ℕ → G)
    (hreg : ∀ k, IsRegularSemisimple D C (γ k))
    (hell : ∀ k, IsElliptic D C (γ k)) (packages : ∀ k, StableClassMeasures D C μ (γ k))
    (hν : ∀ k, multiplier σ (γ k) = multiplier σ γ₀) (hγ : Tendsto γ atTop (𝓝 γ₀))
    (hdiag₀ : ∀ τ : I, ∃ a : Fin n → ℂ, P γ₀ τ = Matrix.diagonal a)
    (hdiag : ∀ k (τ : I), ∃ a : Fin n → ℂ, P (γ k) τ = Matrix.diagonal a) :
    Tendsto (fun k => ((((packages k).compactForm (hell k)).measure Set.univ).toReal : ℂ) *
        stableOrbitalIntegral D C (packages k) f.toFun) atTop
      (𝓝 ((((M₀.compactForm e₀).measure Set.univ).toReal : ℂ) *
        stableOrbitalIntegral D C M₀ f.toFun)) := by
  let : IsHaarMeasure μ := hμ
  let c := multiplier σ γ₀
  let entries (x : G) (τ : I) (i : Fin n) := P x τ i i
  let d₀ := entries γ₀
  let d (k : ℕ) := entries (γ k)
  have hdiag_entries {x : G} (hx : ∀ τ, ∃ a, P x τ = Matrix.diagonal a) (τ : I) :
      P x τ = Matrix.diagonal (entries x τ) := by
    obtain ⟨a, ha⟩ := hx τ
    have he : entries x τ = a := by
      funext i
      simp [entries, ha]
    rw [he, ha]
  have hnorm {x : G} (hx : ∀ τ, P x τ = Matrix.diagonal (entries x τ))
      (he : IsElliptic D C x) (hcx : multiplier σ x = c) :
      ∀ τ i, Complex.normSq (entries x τ i) = (c : ℝ) := by
    intro τ i
    rw [← hcx]
    apply he τ
    rw [hx, charpoly_roots_diagonal, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨i, rfl⟩
  have hinj {x : G} (hx : ∀ τ, P x τ = Matrix.diagonal (entries x τ))
      (h : IsRegularSemisimple D C x) (τ : I) : Function.Injective (entries x τ) := by
    simpa only [hx τ, charpoly_roots_diagonal, Multiset.coe_nodup, List.nodup_ofFn] using h τ
  have hd₀ := hnorm (hdiag_entries hdiag₀) e₀ rfl
  have hd (k : ℕ) := hnorm (hdiag_entries (hdiag k)) (hell k) (hν k)
  have hinj₀ := hinj (hdiag_entries hdiag₀) hreg₀
  have hinjk (k : ℕ) := hinj (hdiag_entries (hdiag k)) (hreg k)
  have hentries : Continuous entries :=
    continuous_pi fun τ => continuous_pi fun i =>
      ((continuous_apply τ).comp (continuous_pointMatrices D C)).matrix_elem i i
  have hdt : Tendsto (fun k => (⟨d k, hd k⟩ : diagonalParameters (E := E) (n := n) c))
      atTop (𝓝 ⟨d₀, hd₀⟩) :=
    tendsto_subtype_rng.mpr (hentries.continuousAt.tendsto.comp hγ)
  let perm := harrisPermutedDiagonalPoint D C c
  have hp₀ (i : Fin M₀.size) : ∃ p : I → Equiv.Perm (Fin n),
      IsConj (M₀.representatives i) (perm d₀ hd₀ p) :=
    (isStablyConjugate_iff_exists_isConj_harrisPermutedDiagonalPoint D C c d₀ hd₀
      hreg₀.isSemisimple e₀ rfl (hdiag_entries hdiag₀) _).mp (M₀.inStableClass i)
  choose p hp using hp₀
  let x₀ (i : Fin M₀.size) := perm d₀ hd₀ (p i)
  let x (k : ℕ) (i : Fin M₀.size) := perm (d k) (hd k) (p i)
  have hstable (k : ℕ) (q : I → Equiv.Perm (Fin n)) :
      IsStablyConjugate D (γ k) (perm (d k) (hd k) q) :=
    isStablyConjugate_harrisPermutedDiagonalPoint D C c (d k) (hd k) q
      (hν k) (hdiag_entries (hdiag k))
  have hexhaustive (k : ℕ) {δ : G} (hδ : IsStablyConjugate D (γ k) δ) :
      ∃ i, IsConj (x k i) δ := by
    obtain ⟨q, hq⟩ := (isStablyConjugate_iff_exists_isConj_harrisPermutedDiagonalPoint
      D C c (d k) (hd k) (hreg k).isSemisimple (hell k) (hν k) (hdiag_entries (hdiag k)) δ).mp hδ
    have hq₀ : IsStablyConjugate D γ₀ (perm d₀ hd₀ q) :=
      isStablyConjugate_harrisPermutedDiagonalPoint D C c d₀ hd₀ q rfl (hdiag_entries hdiag₀)
    obtain ⟨i, hi⟩ := M₀.exhaustive _ hq₀
    have hconj := isConj_harrisPermutedDiagonalPoint_of_injective
      D C c c d₀ (d k) hd₀ (hd k) (p i) q hinj₀ ((hp i).symm.trans hi)
    exact ⟨i, hconj.trans hq.symm⟩
  have hind (k : ℕ) (i : Fin M₀.size) := (packages k).exhaustive _ (hstable k (p i))
  choose index hindex using hind
  have hbij (k : ℕ) : Function.Bijective (index k) := by
    constructor
    · intro i j hij
      by_contra hne
      have hconj : IsConj (x k i) (x k j) :=
        (hindex k i).symm.trans (by rw [hij]; exact hindex k j)
      have hback : IsConj (x₀ i) (x₀ j) :=
        isConj_harrisPermutedDiagonalPoint_of_injective D C c c (d k) d₀ (hd k) hd₀
          (p i) (p j) (hinjk k) hconj
      exact M₀.distinct hne ((hp i).trans (hback.trans (hp j).symm))
    · intro j
      obtain ⟨i, hi⟩ := hexhaustive k ((packages k).inStableClass j)
      refine ⟨i, ?_⟩
      by_contra hne
      exact (packages k).distinct hne ((hindex k i).trans hi)
  let equiv (k : ℕ) := Equiv.ofBijective (index k) (hbij k)
  let pull := orbitPullback D f.toFun
  have hxT (i : Fin M₀.size) : Tendsto (fun k => x k i) atTop (𝓝 (x₀ i)) := by
    let y (a : diagonalParameters (E := E) (n := n) c) := perm a.val a.property (p i)
    have hy : Continuous y := continuous_harrisPermutedDiagonalPoint D C c (p i)
    change Tendsto (y ∘ fun k => (⟨d k, hd k⟩ : diagonalParameters (E := E) (n := n) c))
      atTop (𝓝 (y ⟨d₀, hd₀⟩))
    exact (hy.tendsto _).comp hdt
  have hdiagx₀ (i : Fin M₀.size) (τ : I) : P (x₀ i) τ = Matrix.diagonal (d₀ τ ∘ p i τ) :=
    pointMatrices_harrisPermutedDiagonalPoint D C c d₀ hd₀ (p i) τ
  have hdiagx (i : Fin M₀.size) (k : ℕ) (τ : I) :
      P (x k i) τ = Matrix.diagonal (d k τ ∘ p i τ) :=
    pointMatrices_harrisPermutedDiagonalPoint D C c (d k) (hd k) (p i) τ
  have hinjx₀ (i : Fin M₀.size) (τ : I) : Function.Injective (d₀ τ ∘ p i τ) :=
    (hinj₀ τ).comp (p i τ).injective
  have hinjx (i : Fin M₀.size) (k : ℕ) (τ : I) : Function.Injective (d k τ ∘ p i τ) :=
    (hinjk k τ).comp (p i τ).injective
  have hνx (i : Fin M₀.size) (k : ℕ) : multiplier σ (x k i) = multiplier σ (x₀ i) :=
    (multiplier_harrisPermutedDiagonalPoint D C c (d k) (hd k) (p i)).trans
      (multiplier_harrisPermutedDiagonalPoint D C c d₀ hd₀ (p i)).symm
  have hambient (i : Fin M₀.size) := harrisDiagonalAmbientLimit D C χ μ hμ f
    (x₀ i) (fun k => x k i) (fun τ => d₀ τ ∘ p i τ) (fun k τ => d k τ ∘ p i τ)
    (hdiagx₀ i) (hdiagx i) (hinjx₀ i) (hinjx i) (hνx i) (hxT i)
  choose K hK hsupp₀ hsupp hlim using hambient
  have hOrb₀ (i : Fin M₀.size) :=
    orbitPullback_conj D μ f.toFun (hp i).symm
      ((hK i).of_isClosed_subset isClosed_closure (hsupp₀ i))
  have hOrb (k : ℕ) (i : Fin M₀.size) :=
    orbitPullback_conj D μ f.toFun (hindex k i).symm
      ((hK i).of_isClosed_subset isClosed_closure (hsupp i k))
  have hsum {δ : G} (hδ : IsRegularSemisimple D C δ) (he : IsElliptic D C δ)
      (S : StableClassMeasures D C μ δ)
      (hsupp : ∀ i, HasCompactSupport (pull (S.representatives i))) :
      (((S.compactForm he).measure Set.univ).toReal : ℂ) * stableOrbitalIntegral D C S f.toFun =
        ∑ i, ∫ g, pull (S.representatives i) g ∂μ := by
    rw [harrisRegularEllipticAmbientIntegral D C μ hμ δ hδ he S χ f hsupp]
    exact Finset.sum_congr rfl fun i _ => by
      rw [centralizerSign_eq_one_of_isRegularSemisimple D C
        (IsRegularSemisimple.of_isStablyConjugate D C hδ (S.inStableClass i)),
        one_mul]
      rfl
  have hsum₀ :
      (((M₀.compactForm e₀).measure Set.univ).toReal : ℂ) * stableOrbitalIntegral D C M₀ f.toFun =
        ∑ i, ∫ g, pull (x₀ i) g ∂μ :=
    (hsum hreg₀ e₀ M₀ (fun i => (hOrb₀ i).1)).trans
      (Finset.sum_congr rfl fun i _ => (hOrb₀ i).2.symm)
  have hsumk (k : ℕ) :
      ((((packages k).compactForm (hell k)).measure Set.univ).toReal : ℂ) *
        stableOrbitalIntegral D C (packages k) f.toFun =
        ∑ i, ∫ g, pull (x k i) g ∂μ := by
    have hc (j : Fin (packages k).size) : HasCompactSupport (pull ((packages k).representatives j)) := by
      rw [← (equiv k).apply_symm_apply j]
      exact (hOrb k ((equiv k).symm j)).1
    exact (hsum (hreg k) (hell k) (packages k) hc).trans
      (Fintype.sum_equiv (equiv k) _ _ fun i => (hOrb k i).2).symm
  simp only [hsum₀, hsumk]
  exact tendsto_finsetSum Finset.univ fun i _ => hlim i

end Ambient

/-- At a regular elliptic limiting point, the compact-form volume times the
stable orbital integral converges for any Harris test function along a regular
elliptic sequence with constant multiplier. -/
def HarrisShelstadRegularEllipticLimitStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (f : TestFunction σ χ) (γ₀ : G), IsRegularSemisimple D C γ₀ →
  ∀ (e₀ : IsElliptic D C γ₀) (M₀ : StableClassMeasures D C μ γ₀) (γ : ℕ → G),
    (∀ k, IsRegularSemisimple D C (γ k)) →
  ∀ (hell : ∀ k, IsElliptic D C (γ k)) (packages : ∀ k, StableClassMeasures D C μ (γ k)),
    (∀ k, multiplier σ (γ k) = multiplier σ γ₀) → Tendsto γ atTop (𝓝 γ₀) →
    Tendsto (fun k => ((((packages k).compactForm (hell k)).measure Set.univ).toReal : ℂ) *
        stableOrbitalIntegral D C (packages k) f.toFun) atTop
      (𝓝 ((((M₀.compactForm e₀).measure Set.univ).toReal : ℂ) *
        stableOrbitalIntegral D C M₀ f.toFun))

set_option maxHeartbeats 1000000 in
theorem harrisShelstadRegularEllipticLimit : HarrisShelstadRegularEllipticLimitStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro χ μ hμ f γ₀ hreg₀ e₀ M₀ γ hreg hell packages hν hγ
  apply tendsto_of_subseq_tendsto
  intro ns hns
  let c := multiplier σ γ₀
  have hex (k : ℕ) : ∃ d : diagonalParameters (E := E) (n := n) c,
      IsStablyConjugate D (γ (ns k)) (diagonalPoint D C c d.val d.property) := by
    have hc : multiplier σ (γ (ns k)) = c := hν (ns k)
    rw [← hc]
    obtain ⟨d, hd, hs⟩ := exists_diagonal_stablyConjugate D C
      (hreg (ns k)).isSemisimple (hell (ns k))
    exact ⟨⟨d, hd⟩, hs⟩
  choose d hd using hex
  obtain ⟨a, ha, ms, hms, ht⟩ := (isCompact_diagonalParameters (E := E) (n := n) c).tendsto_subseq
    (x := fun k => (d k).val) fun k => (d k).property
  let δ₀ := diagonalPoint D C c a ha
  let δ (k : ℕ) := diagonalPoint D C c (d (ms k)).val (d (ms k)).property
  have hδ : Tendsto δ atTop (𝓝 δ₀) :=
    ((continuous_diagonalPoint D C c).tendsto ⟨a, ha⟩).comp (tendsto_subtype_rng.mpr ht)
  have hchar := charpoly_eq_of_tendsto D C ((hγ.comp hns).comp hms.tendsto_atTop)
    hδ (fun k => hd (ms k))
  obtain ⟨b, hb, hs₀⟩ := exists_diagonal_stablyConjugate D C hreg₀.isSemisimple e₀
  have hdiag (τ : I) : (Matrix.diagonal (b τ)).charpoly = (Matrix.diagonal (a τ)).charpoly := by
    rw [← diagonalPoint_matrix D C c b hb, ← diagonalPoint_matrix D C c a ha]
    exact (charpoly_eq_of_isStablyConjugate D C hs₀ τ).symm.trans (hchar τ)
  have hs : IsStablyConjugate D γ₀ δ₀ :=
    hs₀.trans (isStablyConjugate_diagonalPoint_of_charpoly_eq D C c hb ha hdiag)
  have e₀' : IsElliptic D C δ₀ := (isElliptic_iff_of_isStablyConjugate D C hs).mp e₀
  have hell' (k : ℕ) : IsElliptic D C (δ k) :=
    (isElliptic_iff_of_isStablyConjugate D C (hd (ms k))).mp (hell (ns (ms k)))
  exact ⟨ms, harrisShelstadRegularDiagonalEllipticLimit D C χ μ hμ f
    δ₀ (IsRegularSemisimple.of_isStablyConjugate D C hreg₀ hs) e₀' (reanchor D C hs M₀)
    δ (fun k => IsRegularSemisimple.of_isStablyConjugate D C (hreg (ns (ms k))) (hd (ms k)))
    hell' (fun k => reanchor D C (hd (ms k)) (packages (ns (ms k)))) (fun _ => rfl) hδ
    (fun τ => ⟨a τ, diagonalPoint_matrix D C c a ha τ⟩)
    (fun k τ => ⟨(d (ms k)).val τ,
      diagonalPoint_matrix D C c (d (ms k)).val (d (ms k)).property τ⟩)⟩

end Langlands.Shimura.KottwitzReal
