import Langlands.Endoscopy.Generic.OrdinaryFiltration
import Langlands.Endoscopy.Generic.ExponentialCoordinatesProof
import Langlands.Endoscopy.Generic.ChartContractionProof
import Langlands.Endoscopy.Tempered.AdaptedLatticeProof
import Langlands.Endoscopy.Tempered.WhittakerFiltrationProof

/-! # A common lattice for the ordinary Whittaker and orbit tests -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered NormedSpace
open scoped Pointwise _root_.Topology
universe g w
namespace OrdinaryFiltration

variable {F : Type} [NontriviallyNormedField F]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y]

private theorem phase (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F Y)
    (x : Y) (c : Fˣ) (y : Y) :
    (inversePhase ψ β x c ((c : F) ^ 2 • y) : ℂ) = ψ.complex (β (-x) y) := by
  change ψ.complex (β (-((c ^ 2)⁻¹ • x)) ((c : F) ^ 2 • y)) = _
  rw [← smul_neg, Units.smul_def, LinearMap.map_smul₂, LinearMap.map_smul, smul_smul,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

private theorem scaled_set (L : AddSubgroup Y) (t : Fˣ) :
    (scaledSubgroup L t : Set Y) = t • (L : Set Y) :=
  Set.ext fun _ => Set.mem_smul_set_iff_inv_smul_mem.symm

omit [NormedAddCommGroup Y] in
private theorem image {G : Type g} [Group G] (K : Set G) (a : G)
    (e : Y → G) (N : Set Y) (h : ∀ g, a * g * a⁻¹ ∈ K ↔ g ∈ e '' N) :
    K = (fun y => a * e y * a⁻¹) '' N := by
  ext g
  rw [show g ∈ K ↔ a⁻¹ * g * a ∈ e '' N by rw [← h]; simp [mul_assoc]]
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨y, hy, by simp [he, mul_assoc]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp [mul_assoc]⟩

private theorem chooseSeq {X : Type*} {R : ℕ → X → Prop}
    (h : ∀ᶠ n in atTop, ∃ x, R n x) : ∃ x : ℕ → X, ∀ᶠ n in atTop, R n (x n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  choose x hx using fun n => hN (max n N) (le_max_right _ _)
  exact ⟨x, (eventually_ge_atTop N).mono fun n hn => by simpa only [max_eq_left hn] using hx n⟩

end OrdinaryFiltration
open OrdinaryFiltration

set_option maxHeartbeats 800000 in
theorem ordinaryFiltration : OrdinaryFiltrationStatement.{g,w} := by
  intro F _ _ _ _ _ _ Y _ _ _ _ G _ _ _ _ A _ _ _ _ i ρ e ψ β hs hn x b d q U Q χ a D C hB
    hi hρ he h₁ hexp hb hbr hqq hsk hpol hker hzero hU hQ hχ hC heq hdir hnorm hlim
  let := FiniteDimensional.proper F Y
  obtain ⟨L, ho, hc, hL⟩ := adaptedLattice ψ hs hn d q hqq hsk hpol
  obtain ⟨s, S, hs0, hcS, ht, hcontrol⟩ := chartContraction e a D U Q q L C he h₁ ho hc hC heq
    (hdir.mono fun _ h c => ⟨(h c).1, (h c).2.1⟩) hnorm hlim
  let t : ℕ → Fˣ := fun n => s ^ n
  let Z := (LinearMap.ker d).toAddSubgroup
  have hqZ : ∀ z ∈ Z, q z = 0 := fun z hz => hker z hz
  have hqL : ∀ y ∈ L, q y ∈ L := by
    simpa [scaledSubgroup] using (hL 1).1
  let W := {y | ψ.complex (β (-x) y) = 1}
  have hw : W ∈ 𝓝 (0 : Y) := by
    have hl := isLocallyConstant_of_continuous_addChar _ ψ.continuous_complex
    have h := (hl.comp_continuous (β (-x)).continuous_of_finiteDimensional).eventually_eq 0
    change ∀ᶠ y in 𝓝 (0 : Y), ψ.complex (β (-x) y) = 1
    simpa [Function.comp_def] using h
  have h := exponentialCoordinates i ρ e b q L Z t W S hi hρ he hexp hb ho hc hqq hqL hqZ ht hw hcS
  have hcoords : ∀ᶠ n in atTop, ∃ (K : OpenSubgroup G) (M J : AddSubgroup Y),
      WhittakerCoordinates U χ Q K (a (t n)) e (scaledSubgroup L (t n))
        M Z J b (inversePhase ψ β x (t n)) ∧ t n • S ⊆ (M : Set Y) := by
    filter_upwards [h, TwistedLattice.shrink hc ht hdir] with n hn hlocal
    have good := fun y (hy : y ∈ scaledSubgroup L (t n)) =>
      hlocal (Set.mem_smul_set_iff_inv_smul_mem.mpr hy) (t n)
    refine hn U Q χ (a (t n)) _ ((hL (t n)).2.2 x b hbr) ?_
      (fun y hy => (good y hy).1) (fun y hy => (good y hy).2.1) (fun y hy => (good y hy).2.2) ?_
    · intro v hv
      rw [Units.ext_iff, phase]
      exact hv
    · intro y _ hy
      rw [Units.ext_iff]
      change ψ.complex (β (-((t n ^ 2)⁻¹ • x)) y) = 1
      rw [map_neg, LinearMap.neg_apply, Units.smul_def, LinearMap.map_smul₂, hzero y hy,
        smul_zero, neg_zero, AddChar.map_zero_eq_one]
  obtain ⟨K, hK⟩ := chooseSeq hcoords
  obtain ⟨hex, hcof, hstep⟩ := hcontrol K (hK.mono fun n hk => by
    obtain ⟨M, J, h, _⟩ := hk
    exact h.image)
  refine ⟨L,s,ho,hc,hs0,ht,fun c => (hL c).2.1,?_⟩
  intro _ _ _ _ μ _ _ _ dY R m hvol hpatch
  obtain ⟨V, hv, hvol⟩ := hvol
  refine whittakerFiltration μ U χ Q K ψ hs hn dY e x R m L t hU hQ hχ ho hc ht
    hpatch hex hcof ?_
  filter_upwards [hK, hstep, TwistedLattice.shrink hc ht hv] with n hk hstepn hV
  obtain ⟨M, J, h, hM⟩ := hk
  refine ⟨hstepn.1, hstepn.2.1, ?_, a (t n), M, Z, J, b, q.toLinearMap.toAddMonoidHom,
    h, (hL (t n)).1, hqZ, ?_⟩
  · rw [image _ _ _ _ h.image, scaled_set]
    exact hvol _ hV (ho.smul _) (hc.smul _) _
  · intro u hu
    obtain ⟨y, hy, hq, hu'⟩ := hstepn.2.2 u hu
    exact ⟨y, hM hy, hq, hu'⟩

end Langlands.Endoscopy.Generic
