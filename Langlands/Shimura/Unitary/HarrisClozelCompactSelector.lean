import Langlands.Representation.Character.Basic
import Langlands.Representation.Character.CompactCharacterInnerProduct
import Langlands.Representation.Clifford.Twist
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.Representation.Twist.SubquotientProof

/-! # A test selecting twists trivial on a compact open normal subgroup -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.HarrisClozel

open MeasureTheory HarmonicAnalysis Hecke

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (K : Subgroup G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
  {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (τ : Representation ℂ G V) (hτ : IsAdmissible τ)
  (ρ : Representation ℂ G W) (hρ : IsAdmissible ρ)

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] in
include hτ in
private theorem character_locallyConstant : IsLocallyConstant τ.character := by
  let b := Module.finBasis ℂ V
  have ht : IsLocallyConstant (fun x => τ x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have H := Filter.eventually_all.mpr (fun i =>
      (orbitMap_locallyConstant τ (hτ.1 (b i))).eventually_eq x)
    exact H.mono fun y hy => b.ext hy
  exact ht.comp (LinearMap.trace ℂ V)

/-- The inverse character of `τ`, restricted to `K` and extended by zero. -/
def compactSelector (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (hτ : IsAdmissible τ) : SchwartzBruhat G := by
  classical
  let e := TestFunction.characteristic (show IsClopen (K : Set G) from ⟨hc.isClosed, ho⟩) hc
  refine ⟨(K : Set G).indicator (fun g => τ.character g⁻¹), ?_,
    HasCompactSupport.intro hc fun _ hg => Set.indicator_of_notMem hg _⟩
  rw [show (K : Set G).indicator (fun g => τ.character g⁻¹) =
      fun g => e g * τ.character g⁻¹ by
    ext x
    change (K : Set G).indicator _ x = (K : Set G).indicator (fun _ => (1 : ℂ)) x * _
    simp [Set.indicator_apply]]
  exact e.locallyConstant.mul ((character_locallyConstant τ hτ).comp_continuous continuous_inv)

private theorem distribution_integral_character (f : SchwartzBruhat G) :
    Character.distribution μ ρ hρ f = ∫ g, f g * ρ.character g ∂μ := by
  let b := Module.finBasis ℂ W
  rw [Character.distribution_apply, FiniteRankEnd.trace_eq_ambient]
  change LinearMap.trace ℂ W (integratedAction μ ρ hρ.1 f) =
    ∫ g, f g * LinearMap.trace ℂ W (ρ g) ∂μ
  simp only [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply, ← Module.Basis.coord_apply, integratedAction_dual, Finset.mul_sum]
  refine (integral_finsetSum _ (fun i _ => ?_)).symm
  exact (f.continuous.mul (((orbitMap_locallyConstant ρ (hρ.1 (b i))).comp
    (b.coord i)).continuous)).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right

/-- Nonzero trace on the test detects a common constituent on the subgroup. -/
theorem compactSelector_distribution_ne_zero_iff :
    Character.distribution μ ρ hρ (compactSelector K τ ho hc hτ) ≠ 0 ↔
    ∃ T : Representation.IntertwiningMap (τ.comp K.subtype) (ρ.comp K.subtype), T ≠ 0 := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let _ : (μ.comap K.subtype).IsHaarMeasure := Measure.IsHaarMeasure.comap
    (mH := inferInstance) μ ho.isOpenEmbedding_subtypeVal
  rw [← Representation.Character.compactCharacterInnerProduct_ne_zero_iff (μ.comap K.subtype)
    _ _ (isSmooth_comp K.subtype continuous_subtype_val hτ.1)
    (isSmooth_comp K.subtype continuous_subtype_val hρ.1), distribution_integral_character]
  have he : (fun g => compactSelector K τ ho hc hτ g * ρ.character g) =
      (K : Set G).indicator (fun g => ρ.character g * τ.character g⁻¹) := by
    funext g
    change (K : Set G).indicator (fun y => τ.character y⁻¹) g * _ = _
    by_cases hg : g ∈ K <;> simp [hg, mul_comm]
  rw [he, integral_indicator ho.measurableSet, ← integral_subtype_comap ho.measurableSet]
  rfl

theorem compactSelector_distribution_ne_zero (hi : τ.IsIrreducible) :
    Character.distribution μ τ hτ (compactSelector K τ ho hc hτ) ≠ 0 := by
  rw [compactSelector_distribution_ne_zero_iff]
  let _ := hi
  let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) τ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact ⟨Representation.IntertwiningMap.id _, fun h =>
    hv (congrArg (fun T : Representation.IntertwiningMap (τ.comp K.subtype) (τ.comp K.subtype) => T v) h)⟩

variable [K.Normal] [μ.IsMulRightInvariant]

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
private theorem compactSelector_conj (a : G) :
    TestFunction.pullback (Distribution.conjugationHomeomorph a) (compactSelector K τ ho hc hτ) =
      compactSelector K τ ho hc hτ := by
  ext g
  change (K : Set G).indicator (fun y => τ.character y⁻¹) (a * g * a⁻¹) =
    (K : Set G).indicator (fun y => τ.character y⁻¹) g
  have he : a * g * a⁻¹ ∈ K ↔ g ∈ K := by
    rw [Subgroup.Normal.mem_comm_iff ‹K.Normal›, inv_mul_cancel_left]
  by_cases hg : g ∈ K
  · rw [Set.indicator_of_mem (he.mpr hg), Set.indicator_of_mem hg,
      show (a * g * a⁻¹)⁻¹ = a * g⁻¹ * a⁻¹ by group, Representation.char_conj]
  · rw [Set.indicator_of_notMem (mt he.mp hg), Set.indicator_of_notMem hg]

omit [FiniteDimensional ℂ W] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
private theorem compactSelector_scalar (hi : ρ.IsIrreducible) :
    ∃ c : ℂ, integratedAction μ ρ hρ.1 (compactSelector K τ ho hc hτ) = c • LinearMap.id := by
  let A := integratedAction μ ρ hρ.1 (compactSelector K τ ho hc hτ)
  have hA (a : G) (v : W) : A (ρ a v) = ρ a (A v) := by
    have hp : MeasurePreserving (Distribution.conjugationHomeomorph a) μ μ :=
      (measurePreserving_mul_right μ a⁻¹).comp (measurePreserving_mul_left μ a)
    have he := Character.integratedAction_conjugation_of_measurePreserving μ ρ hρ a hp
      (compactSelector K τ ho hc hτ) v
    rw [compactSelector_conj] at he
    exact (ρ.self_inv_apply a _).symm.trans (congrArg (ρ a) he.symm)
  let B := A.intertwiningMap_of_isIntertwiningMap ρ ρ hA
  obtain ⟨c, hc', -⟩ := admissibleSchur_scalarEndomorphism ρ hρ hi B
  exact ⟨c, congrArg (fun T : ρ.IntertwiningMap ρ => T.toLinearMap) hc'⟩

/-- In an irreducible representation nonzero action implies nonzero trace here. -/
theorem compactSelector_distribution_ne_zero_of_action (hi : ρ.IsIrreducible)
    (hne : integratedAction μ ρ hρ.1 (compactSelector K τ ho hc hτ) ≠ 0) :
    Character.distribution μ ρ hρ (compactSelector K τ ho hc hτ) ≠ 0 := by
  obtain ⟨c, he⟩ := compactSelector_scalar μ K ho hc τ hτ ρ hρ hi
  have hn : c ≠ 0 := fun h => hne (he.trans (by rw [h, zero_smul]))
  let _ := hi
  let _ : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  rw [Character.distribution_apply, FiniteRankEnd.trace_eq_ambient,
    Character.finiteRankIntegratedAction_coe, he, map_smul, LinearMap.trace_id, smul_eq_mul]
  exact mul_ne_zero hn (Nat.cast_ne_zero.mpr (Module.finrank_pos : 0 < Module.finrank ℂ W).ne')

/-- When the quotient is abelian, the selector acts only on twists of `τ`
by characters trivial on `K`. -/
theorem exists_twist_of_compactSelector (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ K)
    (ht : τ.IsIrreducible) (hi : ρ.IsIrreducible)
    (hne : integratedAction μ ρ hρ.1 (compactSelector K τ ho hc hτ) ≠ 0) :
    ∃ χ : G →* ℂˣ, K ≤ χ.ker ∧ Nonempty (ρ.Equiv (twist χ τ)) := by
  obtain ⟨P, hP⟩ := (compactSelector_distribution_ne_zero_iff μ K ho hc τ hτ ρ hρ).mp
    (compactSelector_distribution_ne_zero_of_action μ K ho hc τ hτ ρ hρ hi hne)
  obtain ⟨χ, hχ, T, hT⟩ := Clifford.exists_twist_intertwining K hcomm τ ρ P hP
  obtain ⟨e⟩ := FiniteRepresentation.SplitDegree.nonempty_equiv_of_ne_zero _ _ ht
    ((isIrreducible_twist_iff χ ρ).mpr hi) T hT
  refine ⟨χ⁻¹, fun g hg => ?_, ?_⟩
  · change (χ g)⁻¹ = 1
    exact inv_eq_one.mpr (hχ hg)
  · have H := twistEquiv χ⁻¹ e.symm
    rw [twist_inv_twist] at H
    exact ⟨H⟩

end Langlands.Shimura.HarrisClozel
