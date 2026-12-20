import Langlands.Covering.KazhdanPatterson.KPFixedCentreNormalizedCoefficient
import Langlands.Covering.KazhdanPatterson.KPTraceCentralAverages
import Langlands.Covering.KazhdanPatterson.WindowTracePairing
import Langlands.Representation.OrbitSpan
import Langlands.Representation.Hecke.IntegratedConvolution
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.Smooth.Schur.Proof

/-! # Selection of an irreducible representation by a central average -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure QuotientIntegration HarmonicAnalysis
open BaseChange HarishChandraSchwartz

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {π : Representation ℂ G V} {ρ : Representation ℂ G W}

/-- A matrix coefficient evaluated at the inverse element. -/
def IsKPInverseCoefficient (π : Representation ℂ G V) (u : G → ℂ) : Prop :=
  ∃ (v : V) (L : V →ₗ[ℂ] ℂ), ∀ g, u g = L (π g⁻¹ v)

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Unitarization writes a scalar multiple of the conjugated coefficient as a
coefficient on the inverse, with the roles of the two vectors interchanged. -/
theorem IsKPNormalizedCoefficient.inverseCoefficient
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    {ν : Measure (G ⧸ Subgroup.center G)} [ν.IsHaarMeasure] [ν.IsInvInvariant] {u : G → ℂ}
    (hu : IsKPNormalizedCoefficient ν π u) (hπ : IsSquareIntegrableModCenter π ν)
    (hiπ : π.IsIrreducible)
    (hcof : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K)
    (c : ℂ) : IsKPInverseCoefficient π (fun g => c * u g) := by
  obtain ⟨d,v,ℓ,_,_,rfl⟩ := hu
  have hsq := (isSquareIntegrableModCentralSubgroup_center_iff π ν).mpr hπ
  obtain ⟨b⟩ := isUnitarizable_of_isSquareIntegrable (Subgroup.center G) le_rfl ν
    hπ.2.choose.acts hcof hsq hiπ
  obtain ⟨w, hw⟩ := b.toSmoothDual_surjective hcof hπ.1 ℓ
  let ℓv : SmoothDual π := b.toSmoothDual hπ.1.1 v
  refine ⟨w, (c * (d : ℂ)) • ℓv.val, fun g => ?_⟩
  have hs : star (ℓ.val (π g v)) = ℓv.val (π g⁻¹ w) := by
    rw [← hw]
    change star (b.inner w (π g v)) = b.inner v (π g⁻¹ w)
    rw [← b.invariant g v (π g⁻¹ w), Representation.self_inv_apply]
    exact b.conj_inner_symm (π g v) w
  change c * ((d : ℂ) * star (ℓ.val (π g v))) = (c * (d : ℂ)) * ℓv.val (π g⁻¹ w)
  rw [hs, mul_assoc]

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (m : Measure (Subgroup.center G)) [m.IsHaarMeasure] {χ : Subgroup.center G →* ℂˣ}

private theorem action_eq (hρ : IsAdmissible ρ)
    (hχ : Classification.HasScalarCharacter ρ (Subgroup.center G).subtype χ)
    {f f' : SchwartzBruhat G} (he : centerAverage m χ f = centerAverage m χ f') :
    Hecke.integratedAction μ ρ hρ.1 f = Hecke.integratedAction μ ρ hρ.1 f' := by
  have hZ : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center G) := hZ.locallyCompactSpace
  have : SecondCountableTopology (Subgroup.center G) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : m.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m
  have : m.IsMulRightInvariant := ⟨fun z => by
    have heq : (· * z) = (z * ·) :=
      funext fun s => Subtype.ext (Subgroup.mem_center_iff.mp z.property s.val)
    rw [heq, map_mul_left_eq_self]⟩
  let : MeasurableSpace (LeftQuotient (Subgroup.center G)) := borel _
  have : BorelSpace (LeftQuotient (Subgroup.center G)) := ⟨rfl⟩
  obtain ⟨ν, hν⟩ := compatibleMeasureExists (Subgroup.center G) hZ μ m
  exact integratedAction_eq_of_centerAverage_eq m hχ hν hρ.1 he

private def averageLinear (hχ : Continuous χ) : SchwartzBruhat G →ₗ[ℂ] G → ℂ where
  toFun f := centerAverage m χ f
  map_add' f t := by
    funext g
    have hZ : IsClosed (Subgroup.center G : Set G) := by
      rw [Subgroup.coe_center, ← Set.centralizer_univ]
      exact Set.isClosed_centralizer _
    have hI (a : SchwartzBruhat G) : Integrable
        (fun z : Subgroup.center G => a (z.val * g) * (χ z : ℂ)) m := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact (a.continuous.comp (continuous_subtype_val.mul continuous_const)).mul
          (Units.continuous_val.comp hχ)
      · exact ((a.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight g)).comp_isClosedEmbedding
          hZ.isClosedEmbedding_subtypeVal).mul_right
    change (∫ z : Subgroup.center G, (f (z.val * g) + t (z.val * g)) * (χ z : ℂ) ∂m) = _
    simp only [add_mul]
    exact integral_add (hI f) (hI t)
  map_smul' c f := by
    funext g
    change (∫ z : Subgroup.center G, c * f (z.val * g) * (χ z : ℂ) ∂m) =
      c * ∫ z : Subgroup.center G, f (z.val * g) * (χ z : ℂ) ∂m
    simp only [mul_assoc, integral_const_mul]

omit [LocallyCompactSpace G] [SecondCountableTopology G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] in
private theorem average_translate (hχ : Continuous χ) (h : G) (f : SchwartzBruhat G) (g : G) :
    averageLinear m hχ (Hecke.TestFunction.leftTranslate h f) g = averageLinear m hχ f (h⁻¹ * g) := by
  change centerAverage m χ (Hecke.TestFunction.leftTranslate h f) g = centerAverage m χ f (h⁻¹ * g)
  unfold centerAverage
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  rw [Hecke.TestFunction.leftTranslate_apply, ← mul_assoc, Subgroup.mem_center_iff.mp z.property,
    mul_assoc]

omit [LocallyCompactSpace G] [SecondCountableTopology G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] in
private theorem exists_tests (hχ : Continuous χ) (hiπ : π.IsIrreducible)
    {v : V} (hv : v ≠ 0) {L : V →ₗ[ℂ] ℂ} {f : SchwartzBruhat G}
    (hf : ∀ g, averageLinear m hχ f g = L (π g⁻¹ v)) (w : V) :
    ∃ t : SchwartzBruhat G, ∀ g, averageLinear m hχ t g = L (π g⁻¹ w) := by
  have hw : w ∈ Submodule.span ℂ (Set.range fun h : G => π h v) := by
    rw [span_range_orbit_eq_top hiπ hv]
    trivial
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨h, rfl⟩ := hx
    refine ⟨Hecke.TestFunction.leftTranslate h f, fun g => ?_⟩
    rw [average_translate, hf, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s + t, fun g => by simp only [map_add, Pi.add_apply, hs, ht]⟩
  | smul a _ _ hx =>
    obtain ⟨s, hs⟩ := hx
    exact ⟨a • s, fun g => by simp only [map_smul, Pi.smul_apply, hs]⟩

/-- If the central average of a test is an inverse coefficient of an irreducible
representation, its nonzero trace in an irreducible admissible representation
with the prescribed central action forces equivalence. -/
theorem IsKPInverseCoefficient.equiv_of_trace {f : SchwartzBruhat G}
    (hf : IsKPInverseCoefficient π (centerAverage m χ f)) (hiπ : π.IsIrreducible)
    (hiρ : ρ.IsIrreducible) (hρ : IsAdmissible ρ)
    (hχ : Classification.HasScalarCharacter ρ (Subgroup.center G).subtype χ)
    (hne : Character.distribution μ ρ hρ f ≠ 0) : Nonempty (π.Equiv ρ) := by
  classical
  let := hiπ
  let := hiρ
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have hc : Continuous χ := (isLocallyConstant_of_isOpen_character_ker χ
    (isOpen_ker_of_scalar_action ρ hρ.1 _ continuous_subtype_val χ hχ)).continuous
  let B := averageLinear m hc
  let A := Hecke.integratedAction μ ρ hρ.1
  have he {s t : SchwartzBruhat G} (e : B s = B t) : A s = A t := action_eq μ m hρ hχ e
  have ha : A f ≠ 0 := by
    intro h
    apply hne
    have e : Character.finiteRankIntegratedAction μ ρ hρ f = 0 := Subtype.ext h
    rw [Character.distribution_apply, e, map_zero]
  obtain ⟨v,L,hf⟩ := hf
  change ∀ g, B f g = L (π g⁻¹ v) at hf
  have hv : v ≠ 0 := by
    rintro rfl
    apply ha
    rw [← map_zero A]
    exact he (by ext g; simp [hf])
  choose t ht using exists_tests m hc hiπ hv (L := L) (f := f) hf
  change ∀ w g, B (t w) g = L (π g⁻¹ w) at ht
  by_contra h
  let : IsEmpty (π.Equiv ρ) := ⟨fun e => h ⟨e⟩⟩
  apply ha
  rw [he (s := f) (t := t v) (by ext g; rw [hf, ht])]
  ext x
  let T : V →ₗ[ℂ] W :=
    { toFun := fun w => A (t w) x
      map_add' := fun w y => by
        rw [he (t := t w + t y) (by ext g; simp only [map_add, ht, Pi.add_apply]),
          map_add, LinearMap.add_apply]
      map_smul' := fun a w => by
        rw [he (t := a • t w) (by ext g; simp only [map_smul, ht, Pi.smul_apply]),
          map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hT : ∀ (g : G) (w : V), T (π g w) = ρ g (T w) := by
    intro g w
    change A (t (π g w)) x = ρ g (A (t w) x)
    have e : B (t (π g w)) = B (Hecke.TestFunction.leftTranslate g (t w)) := by
      funext s
      rw [ht, show B (Hecke.TestFunction.leftTranslate g (t w)) s = B (t w) (g⁻¹ * s) from
        average_translate m hc g (t w) s, ht, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
    rw [he e]
    exact Hecke.integratedAction_leftTranslate μ ρ hρ.1 g (t w) x
  have h0 : T.intertwiningMap_of_isIntertwiningMap π ρ hT = 0 := Subsingleton.elim _ _
  exact congrArg (fun S : π.IntertwiningMap ρ => S.toLinearMap v) h0

end Langlands.KazhdanPatterson
