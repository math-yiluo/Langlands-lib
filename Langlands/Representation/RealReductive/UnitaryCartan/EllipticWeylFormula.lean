import Langlands.Representation.RealReductive.UnitaryCartan.TorusIntegration
import Langlands.Representation.RealReductive.UnitaryCartan.TorusJacobian
import Langlands.Representation.RealReductive.UnitaryCartan.StableWeylIntegrationProof
import Langlands.Representation.RealReductive.UnitaryCartan.StableClassExistence
import Langlands.Representation.RealReductive.UnitaryCartan.EllipticRestriction

/-!
# The Weyl integration formula near a regular elliptic point

For `G = productUnitaryGroup ι n p` and a regular torus point `t_{θ₀}`, this file rewrites the
stable Weyl integration formula near `t_{θ₀}` as an integral over the period box of the angles:
`∫_G f · (φ ∘ χ) = (c / |W|) ∫_{[0,2π)^{ι × Fin n}} φ(χ(t_θ)) |V(θ)|² SO(θ) dθ`, where `SO` is
the stable orbital integral on the diagonal torus.
-/

open Filter Function MeasureTheory MeasureTheory.Measure Set
open Langlands.TraceFormula
open scoped Topology

noncomputable section

namespace Langlands.RealReductive

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

local notation "E" => TorusAngles ι n
local notation "W" => UnitaryWeylGroup ι n
local notation "V" => vandermonde ι n
local notation "G" => productUnitaryGroup ι n p

omit [Fintype ι] [DecidableEq ι] in
private theorem isEllipticPoint_torusPoint_aux (θ : E) :
    IsEllipticPoint ι n p (torusPoint ι n p θ) := by
  intro i z hz
  change z ∈ (Matrix.diagonal fun k => circlePoint (θ (i, k))).charpoly.roots at hz
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun k _ => Polynomial.X_sub_C_ne_zero _)] at hz
  simp_rw [Polynomial.roots_X_sub_C] at hz
  rw [Multiset.bind_singleton] at hz
  obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hz
  exact Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq ι] in
/-- The Weyl sign has absolute value one. -/
theorem norm_unitaryWeylSign (w : W) : ‖unitaryWeylSign w‖ = 1 := by
  unfold unitaryWeylSign
  rw [norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rcases Int.units_eq_one_or (w i).sign with h | h <;> simp [h]

omit [DecidableEq ι] in
/-- At regular angles, the Weyl permutations act freely. -/
theorem eq_of_permuteUnitaryAngles_eq {θ : E} (hθ : V θ ≠ 0) {w w' : W}
    (h : permuteUnitaryAngles w θ = permuteUnitaryAngles w' θ) : w = w' := by
  have hinj := (unitaryVandermonde_ne_zero_iff θ).1 hθ
  funext i
  ext a
  have h1 := congrFun h (i, a)
  simp only [permuteUnitaryAngles] at h1
  exact congrArg Fin.val (hinj i (congrArg circlePoint h1))

/-- The integrand `Θ(χ(t_θ)) ‖V(θ)‖² SO(θ)` of the Weyl integration formula on the period box,
where `χ` is the family of characteristic polynomial coefficients and
`SO = torusStableOrbital p μG c f` is the stable orbital integral on the diagonal torus. -/
def torusWeylIntegrand (μG : Measure G) (c : ℝ) (f : G → ℂ) (Θ : (ι → Fin n → ℂ) → ℂ)
    (θ : E) : ℂ :=
  Θ (charpolyCoeffs ι n p (torusPoint ι n p θ)) * ((‖V θ‖ ^ 2 : ℝ) : ℂ) *
    torusStableOrbital p μG c f θ

/-- **The Weyl integration formula near a regular elliptic point.** Assume statement (i)
(existence of stable class measures at regular points). Let `μG` be a Haar measure, `0 < c` and
`V(θ₀) ≠ 0`. There is a neighbourhood `N` of `χ(t_{θ₀})` such that every `g` with `χ(g) ∈ N` is
regular and elliptic, and for every continuous `φ` vanishing off `N` and every test function `f`,
the function `θ ↦ φ(χ(t_θ)) |V(θ)|² SO(θ)` is integrable on the period box and
`∫_G f · (φ ∘ χ) dμG = (c / |W|) ∫_box φ(χ(t_θ)) |V(θ)|² SO(θ) dθ`, with
`SO = torusStableOrbital p μG c f`. -/
theorem exists_nhds_ellipticWeylFormula
    (hexist : UnitaryRegularStableClassMeasuresStatement ι n p)
    (μG : Measure G) [IsHaarMeasure μG] {c : ℝ} (hc : 0 < c) {θ₀ : E} (hθ₀ : V θ₀ ≠ 0) :
    ∃ N ∈ 𝓝 (charpolyCoeffs ι n p (torusPoint ι n p θ₀)),
      (∀ g : G, charpolyCoeffs ι n p g ∈ N →
        IsRegularPoint ι n p g ∧ IsEllipticPoint ι n p g) ∧
      ∀ φ : (ι → Fin n → ℂ) → ℂ, Continuous φ → (∀ z ∉ N, φ z = 0) →
      ∀ f, IsTestFunction ι n p f →
        IntegrableOn (torusWeylIntegrand μG c f φ) (unitaryAngleBox ι n) ∧
        ∫ g, f g * φ (charpolyCoeffs ι n p g) ∂μG =
          ((c : ℂ) / (Fintype.card W : ℂ)) *
            ∫ θ in unitaryAngleBox ι n, torusWeylIntegrand μG c f φ θ := by
  classical
  unfold torusWeylIntegrand
  have hγ₀ : IsRegularPoint ι n p (torusPoint ι n p θ₀) :=
    (isRegularPoint_torusPoint_iff p θ₀).2 hθ₀
  obtain ⟨M₀⟩ := (hexist μG c hc _ hγ₀).some.nonempty_orbit
  obtain ⟨N, hN, U, -, -, hUreg, hUinj, hNcov, hform⟩ :=
    unitaryStableWeylIntegration_slice μG hc hγ₀ M₀
  -- the points of the centralizer in angle coordinates
  let u : E → pointCentralizer ι n p (torusPoint ι n p θ₀) := fun θ =>
    torusCoordinates ι n p θ₀ (torusAngleClass ι n θ)
  have hu : ∀ θ, ((u θ : pointCentralizer ι n p (torusPoint ι n p θ₀)) : G) =
      torusPoint ι n p θ := fun θ => torusCoordinates_torusAngleClass p θ₀ θ
  have hsurj : ∀ v : pointCentralizer ι n p (torusPoint ι n p θ₀),
      ∃ ψ ∈ unitaryAngleBox ι n, u ψ = v := by
    intro v
    obtain ⟨x, rfl⟩ := torusCoordinates_surjective ι n p hθ₀ v
    obtain ⟨ψ, hψ, rfl⟩ := exists_mem_unitaryAngleBox_torusAngleClass x
    exact ⟨ψ, hψ, rfl⟩
  refine ⟨N, hN, ?_, ?_⟩
  · intro g hg
    obtain ⟨v, hvU, hvg⟩ := hNcov g hg
    obtain ⟨ψ, -, rfl⟩ := hsurj v
    refine ⟨hvg.isRegularPoint (hUreg _ hvU), ?_⟩
    intro i z hz
    rw [← hvg.charpoly_eq p i, hu ψ] at hz
    exact isEllipticPoint_torusPoint_aux ψ i z hz
  intro φ hφ hφN f hf
  let S : ∀ v : pointCentralizer ι n p (torusPoint ι n p θ₀), v ∈ U →
      StableClassMeasures ι n p μG v c := fun v hv => (hexist μG c hc v (hUreg v hv)).some
  obtain ⟨hFint, hFeq⟩ := hform φ hφ hφN f hf S
  let F : pointCentralizer ι n p (torusPoint ι n p θ₀) → ℂ := fun v =>
    if hv : v ∈ U then φ (charpolyCoeffs ι n p v) *
      (unitaryWeylJacobian ι n p (torusPoint ι n p θ₀) v : ℂ) * (S v hv).stableOrbitalIntegral f
    else 0
  let Φ : E → ℂ := fun θ => φ (charpolyCoeffs ι n p (torusPoint ι n p θ)) *
    ((‖V θ‖ ^ 2 : ℝ) : ℂ) * torusStableOrbital p μG c f θ
  let Ũ : Set E := {θ | u θ ∈ U}
  have hFint' : Integrable F M₀.centralizer :=
    hFint.integrable_of_forall_notMem_eq_zero fun v hv => dite_eq_right hv
  -- the integrand in angle coordinates
  have hkey : ∀ θ, F (u θ) = Ũ.indicator Φ θ := by
    intro θ
    by_cases hθU : θ ∈ Ũ
    · rw [Set.indicator_of_mem hθU]
      have hθU' : u θ ∈ U := hθU
      have hreg := hUreg _ hθU'
      rw [hu θ] at hreg
      have hVθ : V θ ≠ 0 := (isRegularPoint_torusPoint_iff p θ).1 hreg
      have hSO : ∀ (γ : G) (_ : γ = torusPoint ι n p θ) (M : StableClassMeasures ι n p μG γ c),
          M.stableOrbitalIntegral f = torusStableOrbital p μG c f θ := by
        rintro γ rfl M
        exact (torusStableOrbital_eq p hc hf hVθ M).symm
      change (if hv : u θ ∈ U then φ (charpolyCoeffs ι n p (u θ)) *
        (unitaryWeylJacobian ι n p (torusPoint ι n p θ₀) (u θ) : ℂ) *
          (S (u θ) hv).stableOrbitalIntegral f else 0) = Φ θ
      rw [dite_eq_left hθU', hSO _ (hu θ) (S (u θ) hθU'), hu θ, unitaryWeylJacobian_torusPoint hθ₀ θ]
    · rw [Set.indicator_of_notMem hθU]
      exact dite_eq_right hθU
  have hUint : IntegrableOn (Ũ.indicator Φ) (unitaryAngleBox ι n) := by
    have := M₀.integrableOn_unitaryAngleBox_of_integrable p hθ₀ hFint'
    exact this.congr_fun (fun θ _ => hkey θ)
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  -- Weyl invariance
  have hΦ : ∀ w θ, Φ (permuteUnitaryAngles w θ) = Φ θ := by
    intro w θ
    change φ (charpolyCoeffs ι n p (torusPoint ι n p (permuteUnitaryAngles w θ))) *
      ((‖V (permuteUnitaryAngles w θ)‖ ^ 2 : ℝ) : ℂ) *
        torusStableOrbital p μG c f (permuteUnitaryAngles w θ) = Φ θ
    rw [← charpolyCoeffs_eq_of_isStablyConjugate (isStablyConjugate_permuteUnitaryAngles p w θ),
      vandermonde_permuteUnitaryAngles, norm_mul, norm_unitaryWeylSign, one_mul,
      torusStableOrbital_permute]
  -- exactly one Weyl translate lies in `Ũ`
  have huniq : ∀ θ ∈ unitaryAngleBox ι n, Φ θ ≠ 0 →
      ∃! w : W, permuteUnitaryAngles w θ ∈ Ũ := by
    intro θ hθB hΦθ
    have hφθ : φ (charpolyCoeffs ι n p (torusPoint ι n p θ)) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul hΦθ)
    have hχN : charpolyCoeffs ι n p (torusPoint ι n p θ) ∈ N := by
      by_contra h
      exact hφθ (hφN _ h)
    obtain ⟨v, hvU, hvθ⟩ := hNcov _ hχN
    obtain ⟨ψ, -, rfl⟩ := hsurj v
    have hregθ : IsRegularPoint ι n p (torusPoint ι n p θ) := hvθ.isRegularPoint (hUreg _ hvU)
    have hVθ : V θ ≠ 0 := (isRegularPoint_torusPoint_iff p θ).1 hregθ
    rw [hu ψ] at hvθ
    have hθψ : IsStablyConjugate ι n p (torusPoint ι n p θ) (torusPoint ι n p ψ) :=
      IsConj.symm hvθ
    obtain ⟨w, hw⟩ := (isStablyConjugate_torusPoint_iff p θ ψ).1 hθψ
    have huw : u (permuteUnitaryAngles w θ) = u ψ := Subtype.ext (by rw [hu, hu, hw])
    refine ⟨w, show u (permuteUnitaryAngles w θ) ∈ U by rw [huw]; exact hvU, ?_⟩
    intro w' hw'
    have hw'U : u (permuteUnitaryAngles w' θ) ∈ U := hw'
    have hwU : u (permuteUnitaryAngles w θ) ∈ U := by rw [huw]; exact hvU
    have hcp : ∀ i, (unitaryMatrices ι n p (u (permuteUnitaryAngles w' θ)) i).charpoly =
        (unitaryMatrices ι n p (u (permuteUnitaryAngles w θ)) i).charpoly := by
      intro i
      rw [hu, hu, ← (isStablyConjugate_permuteUnitaryAngles p w' θ).charpoly_eq p i,
        ← (isStablyConjugate_permuteUnitaryAngles p w θ).charpoly_eq p i]
    have h1 := hUinj _ hw'U _ hwU hcp
    have h2 : torusPoint ι n p (permuteUnitaryAngles w' θ) =
        torusPoint ι n p (permuteUnitaryAngles w θ) := by
      have h := congrArg Subtype.val h1
      rwa [hu, hu] at h
    have h3 := eq_of_torusPoint_eq_of_mem_unitaryAngleBox p
      ((permuteUnitaryAngles_mem_unitaryAngleBox_iff w' θ).2 hθB)
      ((permuteUnitaryAngles_mem_unitaryAngleBox_iff w θ).2 hθB) h2
    exact eq_of_permuteUnitaryAngles_eq hVθ h3
  obtain ⟨hΦint, hΦeq⟩ := integrableOn_and_setIntegral_eq_card_mul hΦ huniq hUint
  refine ⟨hΦint, ?_⟩
  have hF1 : ∫ g, f g * φ (charpolyCoeffs ι n p g) ∂μG = ∫ v, F v ∂M₀.centralizer := by
    rw [hFeq]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => dite_eq_right hv
  have hF2 := M₀.integral_centralizer_eq_setIntegral_unitaryAngleBox p hθ₀
    hFint'.aestronglyMeasurable
  have hF3 : ∫ θ in unitaryAngleBox ι n, F (u θ) =
      ∫ θ in unitaryAngleBox ι n, Ũ.indicator Φ θ :=
    integral_congr_ae (Filter.Eventually.of_forall hkey)
  have hW : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change ∫ g, f g * φ (charpolyCoeffs ι n p g) ∂μG =
    ((c : ℂ) / (Fintype.card W : ℂ)) * ∫ θ in unitaryAngleBox ι n, Φ θ
  rw [hF1, hF2]
  change (c : ℂ) * ∫ θ in unitaryAngleBox ι n, F (u θ) = _
  rw [hF3, hΦeq]
  field_simp

section Global

omit [Fintype ι] [DecidableEq ι] in
/-- Every torus point is the torus point of angles in the period box. -/
theorem exists_mem_unitaryAngleBox_torusPoint_eq (θ : E) :
    ∃ ψ ∈ unitaryAngleBox ι n, torusPoint ι n p ψ = torusPoint ι n p θ := by
  obtain ⟨ψ, hψ, hcl⟩ := exists_mem_unitaryAngleBox_torusAngleClass (torusAngleClass ι n θ)
  refine ⟨ψ, hψ, ?_⟩
  rw [← torusCoordinates_torusAngleClass p 0 ψ, hcl, torusCoordinates_torusAngleClass]

omit [Fintype ι] [DecidableEq ι] in
/-- The characteristic polynomial coefficients of `t_θ` depend continuously on `θ`. -/
theorem continuous_charpolyCoeffs_torusPoint :
    Continuous fun θ : E => charpolyCoeffs ι n p (torusPoint ι n p θ) := by
  have h : (fun θ : E => charpolyCoeffs ι n p (torusPoint ι n p θ)) = fun θ =>
      charpolyCoeffs ι n p ((torusCoordinates ι n p 0 (torusAngleClass ι n θ) : G)) :=
    funext fun θ => by rw [torusCoordinates_torusAngleClass]
  rw [h]
  have hcl : Continuous (torusAngleClass ι n) :=
    continuous_pi fun r => by exact (AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_apply r)
  exact continuous_charpolyCoeffs.comp (continuous_subtype_val.comp
    ((continuous_torusCoordinates ι n p 0).comp hcl))

omit [Fintype ι] [DecidableEq ι] in
/-- The characteristic polynomial coefficients of the torus points form a compact set. -/
theorem isCompact_range_charpolyCoeffs_torusPoint :
    IsCompact (range fun θ : E => charpolyCoeffs ι n p (torusPoint ι n p θ)) := by
  have hc := continuous_charpolyCoeffs_torusPoint (ι := ι) (n := n) (p := p)
  have : range (fun θ : E => charpolyCoeffs ι n p (torusPoint ι n p θ)) =
      (fun θ : E => charpolyCoeffs ι n p (torusPoint ι n p θ)) ''
        Set.pi univ fun _ => Icc 0 (2 * Real.pi) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨θ, rfl⟩
    obtain ⟨ψ, hψ, hψθ⟩ := exists_mem_unitaryAngleBox_torusPoint_eq (p := p) θ
    exact ⟨ψ, pi_mono (fun _ _ => Ico_subset_Icc_self) hψ, by simp only [hψθ]⟩
  rw [this]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image hc

omit [Fintype ι] [DecidableEq ι] in
/-- The characteristic polynomial coefficients of a regular elliptic point are those of a
torus point. -/
theorem charpolyCoeffs_mem_range_torusPoint {g : G} (hreg : IsRegularPoint ι n p g)
    (hell : IsEllipticPoint ι n p g) :
    charpolyCoeffs ι n p g ∈ range fun θ : E => charpolyCoeffs ι n p (torusPoint ι n p θ) := by
  obtain ⟨θ, hθ⟩ := exists_isConj_torusPoint p hreg hell
  exact ⟨θ, (charpolyCoeffs_eq_of_isStablyConjugate (isStablyConjugate_of_isConj hθ)).symm⟩

/-- **The elliptic Weyl integration formula.** Assume statement (i). Let `μG` be a Haar
measure, `0 < c`, `f` a test function and `Θ` a continuous function on coefficient families whose
topological support contains no coefficient family with a repeated root. Then
`θ ↦ Θ(χ(t_θ)) |V(θ)|² SO(θ)` is integrable on the period box and
`∫_{G_ell} f · (Θ ∘ χ) dμG = (c / |W|) ∫_box Θ(χ(t_θ)) |V(θ)|² SO(θ) dθ`, where `G_ell` is the set
of elliptic points and `SO = torusStableOrbital p μG c f`. -/
theorem ellipticWeylFormula
    (hexist : UnitaryRegularStableClassMeasuresStatement ι n p)
    (μG : Measure G) [IsHaarMeasure μG] {c : ℝ} (hc : 0 < c)
    {Θ : (ι → Fin n → ℂ) → ℂ} (hΘ : Continuous Θ)
    (hΘs : Disjoint (tsupport Θ) (singularCoeffs ι n))
    {f : G → ℂ} (hf : IsTestFunction ι n p f) :
    IntegrableOn (torusWeylIntegrand μG c f Θ) (unitaryAngleBox ι n) ∧
    ∫ g in {g : G | IsEllipticPoint ι n p g}, f g * Θ (charpolyCoeffs ι n p g) ∂μG =
      ((c : ℂ) / (Fintype.card W : ℂ)) *
        ∫ θ in unitaryAngleBox ι n, torusWeylIntegrand μG c f Θ θ := by
  classical
  unfold torusWeylIntegrand
  have hTc := isCompact_range_charpolyCoeffs_torusPoint (ι := ι) (n := n) (p := p)
  have hKc := hTc.inter_right (isClosed_tsupport Θ)
  have hregΘ : ∀ g : G, charpolyCoeffs ι n p g ∈ tsupport Θ → IsRegularPoint ι n p g := by
    intro g hg
    by_contra h
    exact Set.disjoint_left.1 hΘs hg ((charpolyCoeffs_mem_singularCoeffs_iff g).2 h)
  have hloc : ∀ z ∈ (range fun θ : E => charpolyCoeffs ι n p (torusPoint ι n p θ)) ∩ tsupport Θ,
      ∃ N ∈ 𝓝 z, (∀ g : G, charpolyCoeffs ι n p g ∈ N →
        IsRegularPoint ι n p g ∧ IsEllipticPoint ι n p g) ∧
      ∀ φ : (ι → Fin n → ℂ) → ℂ, Continuous φ → (∀ z ∉ N, φ z = 0) →
        IntegrableOn (fun θ => φ (charpolyCoeffs ι n p (torusPoint ι n p θ)) *
            ((‖V θ‖ ^ 2 : ℝ) : ℂ) * torusStableOrbital p μG c f θ) (unitaryAngleBox ι n) ∧
        ∫ g, f g * φ (charpolyCoeffs ι n p g) ∂μG =
          ((c : ℂ) / (Fintype.card W : ℂ)) * ∫ θ in unitaryAngleBox ι n,
            φ (charpolyCoeffs ι n p (torusPoint ι n p θ)) * ((‖V θ‖ ^ 2 : ℝ) : ℂ) *
              torusStableOrbital p μG c f θ := by
    rintro z ⟨⟨θ, rfl⟩, hzΘ⟩
    obtain ⟨N, hN, hNell, hNint⟩ := exists_nhds_ellipticWeylFormula hexist μG hc
      ((isRegularPoint_torusPoint_iff p θ).1 (hregΘ _ hzΘ))
    exact ⟨N, hN, hNell, fun φ hφ hφN => hNint φ hφ hφN f hf⟩
  choose! N hN hNell hNint using hloc
  set K := (range fun θ : E => charpolyCoeffs ι n p (torusPoint ι n p θ)) ∩ tsupport Θ with hK
  have hcov : K ⊆ ⋃ z : K, interior (N z) := fun z hz =>
    mem_iUnion.2 ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.2 (hN z hz)⟩
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun z : K => interior (N z))
    (fun _ => isOpen_interior) hcov
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate hKc.isClosed
    (fun i : t => interior (N i.1)) (fun _ => isOpen_interior) (by
      intro z hz
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩)
  -- the pieces `φ_i = Θ ρ_i`
  let φ : t → (ι → Fin n → ℂ) → ℂ := fun i z => Θ z * (ρ i z : ℂ)
  have hφc : ∀ i, Continuous (φ i) := fun i =>
    hΘ.mul (Complex.continuous_ofReal.comp (ρ i).continuous)
  have hφN : ∀ i, ∀ z ∉ N i.1.1, φ i z = 0 := by
    intro i z hz
    have : ρ i z = 0 := by
      by_contra h
      exact hz (interior_subset (hρ i (subset_tsupport _ h)))
    simp [φ, this]
  have hsum : ∀ z ∈ range (fun θ : E => charpolyCoeffs ι n p (torusPoint ι n p θ)),
      Θ z = ∑ i : t, φ i z := by
    intro z hzT
    by_cases hz : Θ z = 0
    · simp [φ, hz]
    have hzK : z ∈ K := ⟨hzT, subset_tsupport _ hz⟩
    have h1 : ∑ i : t, ρ i z = 1 := by
      have := ρ.sum_eq_one hzK
      rwa [finsum_eq_sum_of_fintype] at this
    simp only [φ]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, h1, Complex.ofReal_one, mul_one]
  have hloc' := fun i : t => hNint i.1.1 i.1.2 (φ i) (hφc i) (hφN i)
  -- the torus side
  have hbox : ∀ θ : E, Θ (charpolyCoeffs ι n p (torusPoint ι n p θ)) * ((‖V θ‖ ^ 2 : ℝ) : ℂ) *
        torusStableOrbital p μG c f θ =
      ∑ i : t, φ i (charpolyCoeffs ι n p (torusPoint ι n p θ)) * ((‖V θ‖ ^ 2 : ℝ) : ℂ) *
        torusStableOrbital p μG c f θ := by
    intro θ
    rw [hsum _ ⟨θ, rfl⟩, Finset.sum_mul, Finset.sum_mul]
  have hBm : MeasurableSet (unitaryAngleBox ι n) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hint : IntegrableOn (fun θ : E => ∑ i : t, φ i (charpolyCoeffs ι n p (torusPoint ι n p θ)) *
      ((‖V θ‖ ^ 2 : ℝ) : ℂ) * torusStableOrbital p μG c f θ) (unitaryAngleBox ι n) :=
    integrable_finsetSum _ fun i _ => (hloc' i).1
  refine ⟨hint.congr_fun (fun θ _ => (hbox θ).symm) hBm, ?_⟩
  -- the group side
  have hEll : MeasurableSet {g : G | IsEllipticPoint ι n p g} := by
    have : {g : G | IsEllipticPoint ι n p g} = charpolyCoeffs ι n p ⁻¹' ellipticCoeffs ι n := by
      ext g
      exact (charpolyCoeffs_mem_ellipticCoeffs_iff g).symm
    rw [this]
    exact (isClosed_ellipticCoeffs.preimage continuous_charpolyCoeffs).measurableSet
  have hgrp : EqOn (fun g => f g * Θ (charpolyCoeffs ι n p g))
      (fun g => ∑ i : t, f g * φ i (charpolyCoeffs ι n p g)) {g : G | IsEllipticPoint ι n p g} := by
    intro g hg
    by_cases hz : Θ (charpolyCoeffs ι n p g) = 0
    · simp [φ, hz]
    have hreg := hregΘ g (subset_tsupport _ hz)
    simp only
    rw [hsum _ (charpolyCoeffs_mem_range_torusPoint hreg hg), Finset.mul_sum]
  have hvan : ∀ i : t, ∀ g ∉ {g : G | IsEllipticPoint ι n p g},
      f g * φ i (charpolyCoeffs ι n p g) = 0 := by
    intro i g hg
    by_contra h
    have hφ0 : φ i (charpolyCoeffs ι n p g) ≠ 0 := right_ne_zero_of_mul h
    have hgN : charpolyCoeffs ι n p g ∈ N i.1.1 := by
      by_contra hN'
      exact hφ0 (hφN i _ hN')
    exact hg (hNell i.1.1 i.1.2 g hgN).2
  have hgi : ∀ i : t, Integrable (fun g => f g * φ i (charpolyCoeffs ι n p g)) μG := fun i =>
    (hf.continuous.mul ((hφc i).comp continuous_charpolyCoeffs)).integrable_of_hasCompactSupport
      hf.1.mul_right
  calc ∫ g in {g : G | IsEllipticPoint ι n p g}, f g * Θ (charpolyCoeffs ι n p g) ∂μG
      = ∫ g in {g : G | IsEllipticPoint ι n p g},
          ∑ i : t, f g * φ i (charpolyCoeffs ι n p g) ∂μG := setIntegral_congr_fun hEll hgrp
    _ = ∑ i : t, ∫ g in {g : G | IsEllipticPoint ι n p g},
          f g * φ i (charpolyCoeffs ι n p g) ∂μG :=
        integral_finsetSum _ fun i _ => (hgi i).integrableOn
    _ = ∑ i : t, ∫ g, f g * φ i (charpolyCoeffs ι n p g) ∂μG :=
        Finset.sum_congr rfl fun i _ => setIntegral_eq_integral_of_forall_compl_eq_zero (hvan i)
    _ = ∑ i : t, ((c : ℂ) / (Fintype.card W : ℂ)) * ∫ θ in unitaryAngleBox ι n,
          φ i (charpolyCoeffs ι n p (torusPoint ι n p θ)) * ((‖V θ‖ ^ 2 : ℝ) : ℂ) *
            torusStableOrbital p μG c f θ :=
        Finset.sum_congr rfl fun i _ => (hloc' i).2
    _ = ((c : ℂ) / (Fintype.card W : ℂ)) * ∫ θ in unitaryAngleBox ι n,
          ∑ i : t, φ i (charpolyCoeffs ι n p (torusPoint ι n p θ)) * ((‖V θ‖ ^ 2 : ℝ) : ℂ) *
            torusStableOrbital p μG c f θ := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun i _ => (hloc' i).1]
    _ = _ := by
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun θ => (hbox θ).symm)

end Global

end Langlands.RealReductive
