import Langlands.Endoscopy.Weighted.FacetInheritedParabolicReduction
import Langlands.Endoscopy.Weighted.NestedParabolicProof
import Langlands.Endoscopy.Weighted.LeadingLeviOrbit
import Langlands.Endoscopy.Weighted.LeadingHeight
import Langlands.Endoscopy.Weighted.FacetFixerTopologyProof
import Langlands.Endoscopy.Weighted.LocalOrbitIndependenceProof
import Langlands.GroupScheme.Lie.DimensionInduction
import Langlands.GroupScheme.Rational.MaximalLeviDynamicReduction
import Langlands.GroupScheme.Rational.PseudoParabolicAmbientTransport
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.GroupScheme.Rational.SplitComponentLeviPoints
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Representation.Plancherel.RationalCharacterTopology

/-! # Waldspurger C, Lemma 5.4, when the Levi has all the roots

Let the Levi `L` of an inherited parabolic chart have all the roots `R` of
the ambient chart. Then the Levi inclusion `l` is an isomorphism (its Lie map
is onto, `isIso_l`), so the parabolic `Q` is the whole group and its
unipotent radical has one rational point. The moved integral of Waldspurger
C, Lemma 5.4, has no corrections: the radical average is trivial, the height
vector of `Q` vanishes on the compact points, and the orbit measures of `L`
and of the ambient group correspond along `l`. Right invariance of the
quotient measure removes the translation, and `fullParabolic` proves
`FullParabolicStatement`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie TensorProduct

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {D : BasedDatum.{i,x,y}} {I R S q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}

local notation "K" => SeparableClosure F

namespace Inherited.Parabolic

variable (J : Y.Parabolic R q)

private theorem map_comp' {G H L : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (g : H ⟶ L) (x : rationalPoints G) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

/-- When the Levi has all the roots, every rational Lie vector of the ambient
group is the image of one of the Levi. -/
theorem surjective_lie : Function.Surjective (Lie.targetMapLinear J.l F) := by
  have h : (SubgroupFunctor.range J.l).IsRepresentedBy J.l :=
    ⟨J.restricts.closed.mono_overHom, rfl⟩
  intro x
  obtain ⟨⟨X, z⟩, hXz⟩ := Y.C.expand.surjective (Y.C.G.lieKernelMapLinear (Algebra.ofId F K) x)
  have hK : Y.C.G.lieKernelMapLinear (Algebra.ofId F K) x ∈
      (SubgroupFunctor.range J.l).lie K := by
    rw [SubgroupFunctor.lie_eq_range _ K J.l h, ← hXz]
    refine ⟨J.L.expand (X, z), ?_⟩
    rw [J.restricts.expand, insertRoots_refl]
  rw [SubgroupFunctor.lie_eq_map_baseChange _ K J.l h] at hK
  obtain ⟨y, hy, hyx⟩ := hK
  have hy' : y = (1 : K) ⊗ₜ[F] x := by
    apply (Lie.kernelScalarExtension Y.C.G K).injective
    rw [Lie.kernelScalarExtension_tmul, one_smul]
    exact hyx
  rw [hy'] at hy
  have hx := Lie.AdBaseChange.mem_of_one_tmul_mem_baseChange K hy
  rw [SubgroupFunctor.lie_eq_range _ F J.l h] at hx
  exact hx

/-- The Levi inclusion is an isomorphism. -/
theorem isIso_l : IsIso J.l := by
  have : ConnectedSpace Y.C.G.X.left := Y.C.redG.connectedSpace
  exact Lie.isIso_of_surjective_targetMapLinear J.l J.restricts.closed J.surjective_lie

/-- The parabolic is the whole group. -/
theorem range_Q : SubgroupFunctor.range J.Q.p = ⊤ := by
  have := J.isIso_l
  have h := full_range_of_isIso J.l
  rw [← J.Q.inclusion] at h
  apply le_antisymm
  · intro T x _
    exact Subgroup.mem_top x
  · rw [← h]
    exact SubgroupFunctor.range_comp_le _ _

theorem isIso_Q : IsIso J.Q.p :=
  isIso_of_full_range J.Q.p J.Q.parabolic.isClosedSubgroup.mono_overHom J.range_Q

/-- The unipotent radical has trivial rational points in the ambient group. -/
theorem unipotent_eq_one (b : rationalPoints J.U) : J.unipotent b = 1 := by
  have := J.isIso_Q
  have h := (J.radical.comp_iso (asIso J.Q.p)).range_eq_bot Y.C.redG.hasTrivialUnipotentRadical
  have hb : J.unipotent b ∈
      (SubgroupFunctor.range (J.u ≫ (asIso J.Q.p).hom)).carrier (Over.mk (𝟙 _)) := ⟨b, rfl⟩
  rw [h] at hb
  exact hb

theorem unipotent_injective : Function.Injective J.unipotent := by
  have : Mono J.u.hom.hom := J.radical.isClosedSubgroup.mono_overHom
  have : Mono J.Q.p.hom.hom := J.Q.parabolic.isClosedSubgroup.mono_overHom
  intro b b' h
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom] at h
  exact (cancel_mono _).mp h

/-- The unipotent radical has a single rational point. -/
theorem subsingleton_U : Subsingleton (rationalPoints J.U) :=
  ⟨fun b b' => J.unipotent_injective (by rw [J.unipotent_eq_one, J.unipotent_eq_one])⟩

/-- Rational points in the common norm kernel have height zero. -/
theorem height_eq_zero {g : rationalPoints Y.C.G}
    (hg : g ∈ Plancherel.rationalCommonNormKernel Y.C.G) : J.Q.height g = 0 := by
  have := J.isIso_Q
  have hpg : rationalPoints.map J.Q.p (rationalPoints.map (inv J.Q.p) g) = g := by
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, IsIso.inv_hom_id,
      Grp.id_hom_hom, Category.comp_id]
  rw [J.Q.height_eq g (rationalPoints.map (inv J.Q.p) g) (by
      rw [hpg, inv_mul_cancel]; exact Y.base.model.integralPoints.one_mem),
    ← map_comp', _root_.Langlands.Endoscopy.Weighted.valuationHeight_map,
    (FixerTopology.valuationHeight_eq_zero_iff _ g).2 hg]
  rfl

theorem heightVector_eq_zero {g : rationalPoints Y.C.G}
    (hg : g ∈ Plancherel.rationalCommonNormKernel Y.C.G) : J.heightVector g = 0 := by
  unfold heightVector
  rw [J.height_eq_zero hg, map_zero]

section Measures

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance lc [LocallyOfFiniteType G.X.hom] :
    LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
private local instance sc [LocallyOfFiniteType G.X.hom] :
    SecondCountableTopology (rationalPoints G) := rationalPoint_secondCountableTopology F G
private local instance t2 [LocallyOfFiniteType G.X.hom] : T2Space (rationalPoints G) :=
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  rationalPoint_t2Space F G
private local instance qm (H : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient H) := borel _
private local instance qb (H : Subgroup (rationalPoints G)) :
    BorelSpace (LeftQuotient H) := ⟨rfl⟩
private local instance rm : MeasurableSpace (t.relative e S R) := borel _
private local instance rb : BorelSpace (t.relative e S R) := ⟨rfl⟩

theorem radicalMass_eq (U : Y.At Z) (n : rationalPoints Y.C.G)
    (du : Measure (rationalPoints J.U)) : J.radicalMass U n du = du.real Set.univ := by
  unfold radicalMass
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, J.unipotent_eq_one, mul_one,
    inv_mul_cancel]
  exact U.compact.K.one_mem

theorem radical_real_ne_zero (du : Measure (rationalPoints J.U)) [du.IsHaarMeasure] :
    du.real Set.univ ≠ 0 := by
  have := J.subsingleton_U
  have : Finite (rationalPoints J.U) := Finite.of_subsingleton
  rw [measureReal_def, Ne, ENNReal.toReal_eq_zero_iff, not_or]
  exact ⟨(isOpen_univ.measure_pos du ⟨1, trivial⟩).ne', isCompact_univ.measure_ne_top⟩

/-- The Levi inclusion on rational points, as an isomorphism of topological groups. -/
def pointEquiv : rationalPoints J.L.G ≃ₜ* rationalPoints Y.C.G :=
  have := J.isIso_l
  { rationalPoints.mapEquiv (asIso J.l) with
    continuous_toFun := continuous_rationalPoints_map J.l
    continuous_invFun := continuous_rationalPoints_map (inv J.l) }

theorem pointEquiv_apply (x : rationalPoints J.L.G) :
    J.pointEquiv x = rationalPoints.map J.l x := rfl

/-- The model Haar measure of the Levi is carried to the model Haar measure
of the ambient group. -/
theorem map_groupHaar : Measure.map J.pointEquiv (RationalLie.groupHaar J.model) =
    RationalLie.groupHaar Y.base.model := by
  have hpre : J.pointEquiv ⁻¹' (Y.base.model.integralPoints : Set (rationalPoints Y.C.G)) =
      J.model.integralPoints := by
    rw [J.compact]
    rfl
  symm
  show Measure.haarMeasure (RationalLie.compactUnit Y.base.model) = _
  rw [Measure.haarMeasure_eq_iff]
  change Measure.map J.pointEquiv (RationalLie.groupHaar J.model)
    (Y.base.model.integralPoints : Set (rationalPoints Y.C.G)) = 1
  rw [Measure.map_apply (show Measurable J.pointEquiv from J.pointEquiv.continuous.measurable)
    Y.base.model.isOpen_integralPoints_localField.measurableSet, hpre]
  exact RationalLie.groupHaar_self J.model

variable (z : RationalLie.Space Y.M.G)

/-- The centralizer in the Levi and the ambient stabilizer correspond. -/
def stabilizerEquiv : J.centralizer z ≃ₜ*
    stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) :=
  subgroupContinuousMulEquiv J.pointEquiv _ _ (fun x => (J.mem_centralizer_iff z x).symm)

/-- The orbit quotients of the Levi and of the ambient group correspond. -/
def quotientEquiv : LeftQuotient (J.centralizer z) ≃ₜ
    LeftQuotient (stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)) :=
  Homeomorph.Quotient.congr J.pointEquiv.toHomeomorph (by
    intro a b
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change b * a⁻¹ ∈ J.centralizer z ↔ J.pointEquiv b * (J.pointEquiv a)⁻¹ ∈ _
    rw [← _root_.map_inv, ← _root_.map_mul]
    exact J.mem_centralizer_iff z _)

theorem quotientEquiv_mk (a : rationalPoints J.L.G) :
    J.quotientEquiv z (Quotient.mk _ a) = Quotient.mk _ (rationalPoints.map J.l a) := rfl

/-- The quotient measures of the two orbit measures correspond. -/
theorem map_quotientMeasure (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z))
    (mL : OrbitMeasure J.model (J.point z)) :
    Measure.map (J.quotientEquiv z) mL.ν = m.ν := by
  have hc := (RationalLie.stabilizerStatement Y.C.G (Lie.targetMapLinear Y.i F z)).1
  have : LocallyCompactSpace
      (stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)) :=
    hc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology
      (stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)) :=
    inferInstanceAs (SecondCountableTopology
      ((stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) :
        Subgroup (rationalPoints Y.C.G)) : Set (rationalPoints Y.C.G)))
  have hpres : MeasurePreserving (J.stabilizerEquiv z) mL.dt m.dt :=
    measurePreserving_of_largestCompact _ mL.dt m.dt mL.standard m.standard
  have h := isCompatible_map_equiv J.pointEquiv (J.centralizer z) _ (J.stabilizerEquiv z)
    (fun _ => rfl) (J.quotientEquiv z) (fun _ => rfl) (RationalLie.groupHaar J.model) mL.dt
    mL.ν mL.compatible
  rw [J.map_groupHaar] at h
  have h' : IsCompatible _ (RationalLie.groupHaar Y.base.model) m.dt
      (Measure.map (J.quotientEquiv z) mL.ν) := by
    convert h
    exact hpres.map_eq.symm
  exact IsCompatible.unique hc h' m.compatible

theorem test_mk (f : RationalLie.Space Y.C.G → ℂ) (g : rationalPoints Y.C.G)
    (a : rationalPoints J.L.G) :
    J.test z f g (Quotient.mk _ a) = ActionOrbital.orbitFunction (rationalPoints Y.C.G)
      (Lie.targetMapLinear Y.i F z) f (Quotient.mk _ (rationalPoints.map J.l a * g)) := by
  change f (g⁻¹ • Lie.targetMapLinear J.l F (a⁻¹ • J.point z)) =
    f ((rationalPoints.map J.l a * g)⁻¹ • Lie.targetMapLinear Y.i F z)
  rw [GeometricLie.target_smul, J.map_point, _root_.map_inv, mul_inv_rev, mul_smul]

theorem surjective_chambers : Function.Surjective (Subtype.val : J.Chambers → _) := by
  intro a
  refine ⟨⟨a, ?_⟩, rfl⟩
  rw [J.range_Q]
  intro T x _
  exact Subgroup.mem_top x

variable (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
    (rationalPoints.map Y.i).range)

theorem weight_mk_vertices (hL : J.centralizer z ≤ (rationalPoints.map J.j).range)
    (g : rationalPoints Y.C.G) (a : rationalPoints J.L.G) :
    J.weight z hL g (Quotient.mk _ a) = arthurWeight volume
      (Y.parabolics.vertices (Y.M.project t e Y.height R) _ hz
        (Quotient.mk _ (rationalPoints.map J.l a * g))) := by
  unfold weight arthurWeight
  congr 2
  exact J.surjective_chambers.range_comp (Y.parabolics.vertices (Y.M.project t e Y.height R) _ hz
    (Quotient.mk _ (rationalPoints.map J.l a * g)))

/-- The inner orbital integral over the Levi quotient is the ambient
weighted orbital integral without the discriminant. -/
theorem inner_eq (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z))
    (hL : J.centralizer z ≤ (rationalPoints.map J.j).range)
    (mL : OrbitMeasure J.model (J.point z)) (f : RationalLie.Space Y.C.G → ℂ)
    (g : rationalPoints Y.C.G) :
    ∫ a, J.test z f g a * (J.weight z hL g a : ℂ) ∂mL.ν =
      arthurIntegral m.ν volume (Y.parabolics.vertices (Y.M.project t e Y.height R) _ hz)
        (ActionOrbital.orbitFunction (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) f) := by
  set Φ := arthurIntegrand volume (Y.parabolics.vertices (Y.M.project t e Y.height R) _ hz)
    (ActionOrbital.orbitFunction (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) f)
  have h₁ : ∀ q, J.test z f g q * (J.weight z hL g q : ℂ) =
      Φ (rightTranslate _ g (J.quotientEquiv z q)) := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      rw [quotientEquiv_mk, rightTranslate_mk, J.test_mk, J.weight_mk_vertices z hz, mul_comm]
      rfl
  simp_rw [h₁]
  have hq : MeasurePreserving (J.quotientEquiv z) mL.ν m.ν :=
    ⟨(J.quotientEquiv z).continuous.measurable, J.map_quotientMeasure z m mL⟩
  rw [hq.integral_comp (J.quotientEquiv z).measurableEmbedding
    (fun q => Φ (rightTranslate _ g q))]
  exact (m.compatible.right_invariant g).integral_comp (rightTranslate _ g).measurableEmbedding Φ

/-- Waldspurger C, Lemma 5.4, when the Levi has all the roots: the moved
integral is the volume of the compact open, times the height multiplier at
the origin, times the ambient weighted orbital integral. -/
theorem integral_eq (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z))
    (hL : J.centralizer z ≤ (rationalPoints.map J.j).range)
    (mL : OrbitMeasure J.model (J.point z)) (du : Measure (rationalPoints J.U))
    [du.IsHaarMeasure] (U : Y.At Z) (n : rationalPoints Y.C.G)
    (hn : n ∈ Y.base.model.integralPoints) (χ : t.flat e R → ℂ) (φ : t.grade v d → ℂ) :
    J.integral z hL mL du U n χ φ = (U.volume : ℂ) * χ 0 * U.value z hz m φ := by
  have hker : ∀ x ∈ (U.compact.K : Set (rationalPoints Y.C.G)),
      n * x ∈ Plancherel.rationalCommonNormKernel Y.C.G := fun x hx =>
    mul_mem (Plancherel.compactSubgroup_le_rationalCommonNormKernel _ _
      Y.base.model.isCompact_integralPoints_localField hn)
      (Plancherel.compactSubgroup_le_rationalCommonNormKernel _ _ U.compact.isCompact hx)
  have hdu : (du.real Set.univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (J.radical_real_ne_zero du)
  unfold integral
  dsimp only
  rw [J.radicalMass_eq]
  have hx : ∀ x ∈ (U.compact.K : Set (rationalPoints Y.C.G)),
      (∫ a, ∫ b, J.test z (Y.f.inflate (U.compact.range_eq d) φ) (J.unipotent b * n * x) a *
        (J.weight z hL (J.unipotent b * n * x) a : ℂ) * χ (J.heightVector (n * x)) ∂du ∂mL.ν) =
      (du.real Set.univ : ℂ) * χ 0 *
        arthurIntegral m.ν volume (Y.parabolics.vertices (Y.M.project t e Y.height R) _ hz)
          (ActionOrbital.orbitFunction (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)
            (Y.f.inflate (U.compact.range_eq d) φ)) := by
    intro x hx
    simp only [J.unipotent_eq_one, one_mul, J.heightVector_eq_zero (hker x hx), integral_const,
      Complex.real_smul]
    rw [← J.inner_eq z hz m hL mL _ (n * x), ← integral_const_mul]
    congr 1
    funext a
    ring
  rw [setIntegral_congr_fun U.compact.isOpen.measurableSet hx, setIntegral_const,
    Complex.real_smul]
  unfold At.value Chart.integral weightedLieIntegral At.volume
  field_simp

end Measures

end Inherited.Parabolic

/-- Waldspurger C, Lemma 5.4, when the Levi has all the roots. -/
theorem fullParabolic : FullParabolicStatement.{i,x,y,r,u,w} := by
  intro D I R S q k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ v d N _ _ _ _ _ _ Y Z J U n hn χ φ
  refine ⟨fun j => j.elim0, fun z _ hz m hL mL du _ => ⟨fun j => j.elim0, fun j => j.elim0, ?_⟩⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact J.integral_eq z hz m hL mL du U n hn χ φ

end Langlands.Endoscopy.Weighted.Facet
