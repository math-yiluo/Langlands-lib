import Langlands.Stabilization.Ordinary.Spectral.FixedRadius
import Langlands.Stabilization.Global.HeckeShellTypes
import Langlands.Stabilization.Spectral.AdelicTypeLevelProof
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof

/-! # Uniform finite support at bounded radius between two fixed tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 240000
open AlgebraicGeometry CategoryTheory Filter MeasureTheory
open scoped CategoryTheory.MonObj Classical Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral
open Langlands.Stabilization.Global.HeckeShellTypes

namespace Langlands.Stabilization.Ordinary.Spectral.FixedRadius

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I}

local notation "A" => AdelicGroupPoints F G

/-- Products with fixed outer factors, including the product without a middle test. -/
def between (h k : D.Test) : Set D.Test :=
  {f | f = h.convolution k ∨ ∃ g : D.Test, f = h.convolution (g.convolution k)}

private theorem type_left (h : D.Test) : ∃ U : CompactTypeData D.K,
    ∀ π : AdelicOmegaRep.{0,v} D, π.integrated h ≠ 0 → π.HasInfiniteType U := by
  let B : Set D.Test := {h}
  let E := Submodule.span ℂ (Set.range fun k : D.K => fun x : A => h.val (x * ofInfinite F G k)⁻¹)
  let _ : FiniteDimensional ℂ E := h.property.2.2
  let L := LinearMap.funLeft ℂ ℂ (fun p : B × A => p.2⁻¹)
  have hd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (translates B))) := by
    apply Submodule.finiteDimensional_of_le (S₂ := E.map L)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    funext p
    change h.val (p.2⁻¹ * ofInfinite F G k)⁻¹ = p.1.val.val ((D.infiniteCompact k)⁻¹ * p.2)
    rw [show p.1.val = h from p.1.property, mul_inv_rev, inv_inv]
    rfl
  have hc : Continuous (translates B) := by
    apply continuous_pi
    intro p
    exact p.1.val.property.1.1.1.comp
      (((ofInfinite F G).continuous.comp continuous_subtype_val).inv.mul continuous_const)
  obtain ⟨M⟩ := model (translates B) hc hd (by
    intro k p
    exact ⟨(p.1, (D.infiniteCompact k)⁻¹ * p.2), fun l => by
      simp only [translates, map_mul, mul_inv_rev, mul_assoc]⟩)
  refine ⟨M.T, fun π hn => ?_⟩
  have hex : ∃ x, π.integrated h x ≠ 0 := by
    by_contra! he
    exact hn (ContinuousLinearMap.ext he)
  obtain ⟨x, hx⟩ := hex
  exact M.intertwiner (π.ordinary.comp D.infiniteCompact) _ hx
    (relation_integrated π (⟨h, rfl⟩ : B) x)

private theorem invariant_left (h u : D.Test) {z : A} (hz : ∀ x, h.val (z * x) = h.val x)
    (x : A) : (h.convolution u).val (z * x) = (h.convolution u).val x := by
  change (∫ y : A, h.val y * u.val (y⁻¹ * (z * x)) ∂Measure.haar) = _
  rw [← integral_mul_left_eq_self _ z]
  simp only [hz, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rfl

private theorem invariant_right (h u : D.Test) {z : A} (hz : ∀ x, u.val (x * z) = u.val x)
    (x : A) : (h.convolution u).val (x * z) = (h.convolution u).val x := by
  change (∫ y : A, h.val y * u.val (y⁻¹ * (x * z)) ∂Measure.haar) = _
  simp only [← mul_assoc, hz]
  rfl

private theorem compact_level (h k : D.Test) (V : Finset (FinitePlace F)) :
    ∃ J : OpenSubgroup (displayedFinite F G V), IsCompact (J : Set (displayedFinite F G V)) ∧
      ∀ f ∈ between h k, ∀ z ∈ J, ∀ x : A,
        f.val (z.val * x) = f.val x ∧ f.val (x * z.val) = f.val x := by
  obtain ⟨U, hu, hU⟩ := h.property.1.2.2
  obtain ⟨W, hw, hW⟩ := k.property.1.1.2.2
  obtain ⟨J, hc, hj⟩ := (finiteAdelicGroupCompactOpenBasis F G).2.mem_iff.mp
    (inter_mem (hu.mem_nhds U.one_mem) (hw.mem_nhds W.one_mem))
  let L := displayedFinite F G V
  let J' := OpenSubgroup.comap ((finite F G).toMonoidHom.comp L.subtype)
    ((finite F G).continuous.comp continuous_subtype_val) J
  have he (z : L) : ofFinite F G (finite F G z.val) = z.val := by
    have hz : infinite F G z.val = 1 := z.property.1
    rw [ofFinite_eq_pair, ← hz, pair_projections]
  refine ⟨J', ?_, ?_⟩
  · apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    apply (hc.image (ofFinite F G).continuous).of_isClosed_subset
    · exact (displayed_closed V).isClosedEmbedding_subtypeVal.isClosedMap _ J'.isClosed
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hz, he z⟩
  · intro f hf z hz x
    have hm : finite F G z.val ∈ (U : Set _) ∩ (W : Set _) := hj hz
    have hl (y : A) : h.val (z.val * y) = h.val y := by
      simpa only [he z] using hU _ hm.1 y
    have hr (y : A) : k.val (y * z.val) = k.val y := by
      simpa only [he z] using hW _ hm.2 y
    rcases hf with rfl | ⟨g, rfl⟩
    · exact ⟨invariant_left h k hl x, invariant_right h k hr x⟩
    · exact ⟨invariant_left h _ hl x, invariant_right h _ (invariant_right g k hr) x⟩

variable [IsAffineHom G.X.hom] {N : AdelicSpectralNorms D} {a : I → ℂ}

/-- One finite set of irreducibles works for the entire family `between h k`,
uniformly over all imaginary sizes at most `R`. -/
theorem finite_between (ha : S.IsSemiFinite N a) (h k : D.Test) (R : ℝ) :
    {i | a i ≠ 0 ∧ N.imaginarySize (S.infinitesimal i) ≤ R ∧
      ∃ f ∈ between h k, (S.rep i).character f ≠ 0}.Finite := by
  obtain ⟨T, ht, hg⟩ := (adelicTestTypes D K).2.2 h k
  have ht' (f : D.Test) (hf : f ∈ between h k) : T.Contains (K.full D).subtype f.val := by
    rcases hf with rfl | ⟨g, rfl⟩
    · exact ht
    · exact hg g
  obtain ⟨V, hV, _, hu⟩ := ((eventually_ge_atTop ram).and (adelicTypeLevel.{v} D K T)).exists
  obtain ⟨U, hU⟩ := type_left.{v} h
  obtain ⟨J, hc, hJ⟩ := compact_level h k V
  have hp : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
  have hs := ha.finite_labels V hV _ hp U J hc
  apply (hs.biUnion (fun p _ => ha.finite_at_types p.1 T)).subset
  rintro i ⟨hi, hr, f, hf, hn⟩
  have hv : (S.rep i).TraceOnTypes (K.full D).subtype T := ⟨f, ht' f hf, hn⟩
  obtain ⟨c, hc'⟩ := S.spherical i V hV (hu _ hv)
  have hn' : (S.rep i).integrated h ≠ 0 := by
    intro hz
    apply hn
    have he : (S.rep i).twistedOperator f = 0 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (S.rep i).integrated f ((S.rep i).twist x.val) = 0
      rcases hf with rfl | ⟨g, rfl⟩ <;> rw [AdelicOmegaRep.integrated_convolution, hz] <;> rfl
    rw [AdelicOmegaRep.character, he, map_zero]
  exact Set.mem_iUnion₂.mpr ⟨(S.infinitesimal i, c),
    ⟨hr.trans (le_max_right _ _), i, S.part_ne_zero.mpr ⟨hc', rfl, hi⟩, hU _ hn',
      f, hJ f hf, hn⟩, hi, rfl, hv⟩

/-- One set suffices for all the middle tests and all radii up to the bound.
Any finite enlargement is allowed, for instance to include a chosen index. -/
theorem finite_expansion (ha : S.IsSemiFinite N a) (h k : D.Test) (R : ℝ) :
    ∃ s : Finset I, ∀ u : Finset I, s ⊆ u → ∀ f ∈ between h k, ∀ t ≤ R,
      trace S N t a f = ∑ i ∈ u, project S N t a i * (S.rep i).character f := by
  have hs := finite_between ha h k R
  refine ⟨hs.toFinset, fun u hu f hf t ht => ?_⟩
  rw [← trace_project]
  apply HasSum.tsum_eq
  apply (hasSum_sum (s := u) fun i _ =>
    (Pi.hasSum.mp (S.hasSum_infinitesimalPart (project S N t a)) i).mul_right
      ((S.rep i).character f)).congr_fun
  intro ν
  apply tsum_eq_sum
  intro i hi
  by_contra hn
  obtain ⟨hv, hχ⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hr, ha'⟩ := Set.indicator_apply_ne_zero.mp (S.infinitesimalPart_ne_zero.mp hv).2
  exact hi (hu (hs.mem_toFinset.mpr ⟨ha', (show N.imaginarySize (S.infinitesimal i) = t
    from hr).trans_le ht, f, hf, hχ⟩))

end Langlands.Stabilization.Ordinary.Spectral.FixedRadius
