import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationInputs
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Stabilization.Local.WeightedPadic.RationalHeightsProof
import Langlands.GroupScheme.Rational.IdentityParabolic
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProperReduction
import Langlands.Representation.Smooth.DiscreteOrbitProof
import Langlands.BaseChange.SigmaLiftTransport

/-! # The full-group chart for induction of tempered twisted traces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis HarishChandraSchwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F)

namespace FullGroup

private theorem haar {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [Subsingleton G] : (Measure.dirac (1 : G)).IsHaarMeasure where
  map_mul_left_eq_self g := by
    rw [show (g * ·) = (id : G → G) by funext x; exact Subsingleton.elim _ _, Measure.map_id]
  open_pos U _ h := by
    obtain ⟨x,hx⟩ := h
    rw [Subsingleton.elim x (1 : G)] at hx
    rw [Measure.dirac_apply_of_mem hx]
    exact one_ne_zero

local notation "G₀" => rationalPoints X.G

private theorem trivial_val (a : (⊥ : Subgroup G₀)) : a.val = 1 := a.property

private def chart : ParabolicChart (rationalTwist X.α) (rationalTwist X.α) where
  ambient := rationalTwist_isTopological _
  levi := rationalTwist_isTopological _
  i := ContinuousMonoidHom.id _
  inj := Function.injective_id
  j := id
  left := fun _ _ => rfl
  right := fun _ _ => rfl
  U := ⊥
  closed := isClosed_singleton
  product := by
    have he : (fun q : G₀ × (⊥ : Subgroup G₀) => (rationalTwist X.α).right (id q.1) q.2.val) =
        Prod.fst := by
      funext q
      rw [trivial_val, TwistedSpace.right_one]
      rfl
    rw [he]
    exact (Homeomorph.prodUnique G₀ (⊥ : Subgroup G₀)).isClosedEmbedding
  K := ⊥
  compact := isCompact_singleton
  du := Measure.dirac 1
  dk := Measure.dirac 1
  haarU := haar
  haarK := haar
  adU := fun _ => .refl _
  restrict := by
    intro y a
    rw [trivial_val, trivial_val, map_one]
  root := fun _ => 1
  positive := fun _ => one_pos
  smooth := IsLocallyConstant.const _
  modulus := by
    intro y
    change (Measure.dirac (1 : (⊥ : Subgroup G₀))).map id = _
    simp

private def coordinates : LeviCoordinates X.α X.α where
  reductive := X.D.reductive
  finiteOrder := X.D.finiteOrder
  leviOrder := X.D.finiteOrder
  P := X.G
  U := Grp.trivial _
  affineU := by change IsAffineHom (𝟙 (Spec (CommRingCat.of F))); infer_instance
  finiteU := by change LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of F))); infer_instance
  incl := 𝟙 _
  levi := 𝟙 _
  radical := kernelUnit X.G
  parabolic := X.D.reductive.isParabolicSubgroup_id
  rational := X.D.reductive.isRationalLeviSubgroup_id
  unipotent := X.D.reductive.isGeometricUnipotentRadical_kernelUnit
  decomposition := isIso_subgroupMultiplication_id_kernelUnit
  z := 1
  twist := by rw [adjointAt, Iso.trans_hom, innerIso_one_hom]; simp
  chart := chart X
  points := by
    intro m
    rw [Category.id_comp, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    rfl
  origin := by intro m; rw [mul_one]; rfl
  range := by
    rw [Category.comp_id]
    symm
    apply le_bot_iff.mp
    rintro _ ⟨a,rfl⟩
    rw [show a = 1 from CartesianMonoidalCategory.toUnit_unique _ _, map_one]
    exact Subgroup.one_mem _
  action := fun _ => Iso.refl _
  square := fun _ => Subsingleton.elim _ _

private theorem measures : SourceRestriction (coordinates X) X.D X.D where
  iwasawa := by
    let Y := (⊥ : Subgroup G₀)
    have h : (fun q : G₀ × (Y × Y) => (coordinates X).chart.i q.1 *
        (coordinates X).chart.uk q.2) = Prod.fst := by
      funext q
      change q.1 * (q.2.1.val * q.2.2.val) = q.1
      rw [trivial_val,trivial_val,one_mul,mul_one]
    unfold ParabolicChart.Iwasawa
    erw [h]
    change X.D.dg = (X.D.dg.prod ((Measure.dirac (1 : Y)).prod (Measure.dirac (1 : Y)))).map
      Prod.fst
    rw [Measure.dirac_prod_dirac, Measure.prod_dirac,
      Measure.map_map measurable_fst measurable_prodMk_right]
    exact Measure.map_id.symm
  character := by ext x; rfl
  radical := bot_le
  common := fun _ => ⟨.refl _,fun _ => rfl,MeasurePreserving.id _⟩

/-- The measured full-group chart, with both embeddings the identity. -/
def levi : SourceLevi X X := ⟨coordinates X, measures X⟩

variable {X} {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (d : Weighted.HeightImage X.α ≃+ Λ) (τ : TemperedOmega.{u} X)

private theorem factor (m : G₀) : inducingFactor (levi X) d 0 m = 1 := by
  have hz (x : Λ) : phase x 0 = 1 := by
    change phase x (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = _
    simp only [phase_mk, LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [inducingFactor, hz]
  change ((1 : NNReal) : ℂ) / ((1 : NNReal) : ℂ) * 1 = 1
  simp

private theorem determined (f : sections (levi X) d τ 0) (g : G₀) :
    f.val g = τ.π.representation g (f.val 1) := by
  have h := f.property.2 g 1 1
  rw [factor, one_smul] at h
  change f.val (g * 1 * 1) = _ at h
  simpa only [mul_one] using h

/-- Evaluation at one on the common model for full-group induction. -/
def evaluation : sections (levi X) d τ 0 ≃ₗ[ℂ] τ.π where
  toFun f := f.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun g => τ.π.representation g v, by
    constructor
    · let : TopologicalSpace τ.π := ⊥
      let : DiscreteTopology τ.π := discreteTopology_bot _
      exact (IsLocallyConstant.iff_continuous _).mpr
        ((isSmoothVector_iff_continuous_orbitMap _ _).mp (τ.π.isSmooth v))
    intro m a x
    rw [factor,one_smul]
    change τ.π.representation (m * a.val * x) v = _
    rw [show a.val = 1 from a.property, mul_one, map_mul]
    rfl⟩
  left_inv f := Subtype.ext (funext fun g => (determined d τ f g).symm)
  right_inv v := by change τ.π.representation 1 v = v; rw [map_one]; rfl

private theorem trace (R : ∀ s, sections (levi X) d τ 0 ≃ₗ[ℂ] sections (levi X) d τ s)
    (P : InducedAction Λ G₀ (sections (levi X) d τ 0)) (h : Induces (levi X) d τ R P) :
    τ.trace = inducingTrace (M := X) P 0 := by
  let A := (R 0).trans (evaluation d τ)
  have he (g : G₀) : A.toLinearMap.comp (P.ρ 0 g) = (τ.π.representation g).comp A.toLinearMap := by
    apply LinearMap.ext
    intro f
    change (R 0 (P.ρ 0 g f)).val 1 = τ.π.representation g ((R 0 f).val 1)
    rw [h.1, one_mul, determined d τ _ g]
  let B := Representation.Equiv.mk A he
  have ha : B.toLinearEquiv.conj (P.origin 0) = τ.A.toLinearMap := by
    apply LinearMap.ext
    intro v
    obtain ⟨f,rfl⟩ := A.surjective v
    change A (P.origin 0 (A.symm (A f))) = τ.A (A f)
    rw [A.symm_apply_apply]
    have heq : (1 : G₀) * 1 = (rationalTwist X.α).right ((levi X).L.chart.j 1) 1 := by
      rw [TwistedSpace.right_one, mul_one]; rfl
    have ho := h.2 0 1 f 1 1 1 heq
    have hz : (Weighted.twistedHeight X.α).height 1 = 0 := by
      change 0 + (Weighted.twistedHeight X.α).linear 0 = 0
      rw [map_zero, add_zero]
    have hr : (levi X).L.chart.root 1 = 1 := rfl
    change (R 0 (P.origin 0 f)).val 1 = τ.A ((R 0 f).val 1)
    simpa [hr,hz,phase] using ho
  have hh := BaseChange.twistedDistribution_eq_of_equivalent X.D.dg
    (P.admissible 0) τ.admissible B (P.origin 0)
  rw [ha] at hh
  exact hh

end FullGroup

/-- Evaluation on the full-group chart identifies induction at zero with the original trace. -/
theorem identityInduction : IdentityInduction.{u} := by
  intro F _ _ _ _ _ X hX τ hτ
  obtain ⟨full,⟨d⟩⟩ := (hasLatticeCoordinates X).2.2
  let Q := FullGroup.levi X
  have h := twistedInduction.{u,0,0} Q d τ hX full
  obtain ⟨R,hR,_⟩ := h.1
  obtain ⟨P,hP,_⟩ := (h.2 R hR).1
  let n := Module.finrank ℤ (Weighted.HeightImage X.α)
  let C : Chart X := {
    N := X, character := hX, Q := Q, space := Fin n → ℝ,
    lattice := Weighted.heightLattice n, full := full, d := d }
  exact ⟨C,⟨τ,hτ,P,R,hR,hP⟩,FullGroup.trace d τ R P hP⟩

end Langlands.Stabilization.Local.WeightedPadic.Generation
