import Langlands.Endoscopy.LieKernel.Orbitals
import Langlands.Endoscopy.Weighted.ToralOrbitClosedProof
import Langlands.Endoscopy.Weighted.LeviDescentActualProof
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.GroupScheme.Rational.MaximalTorusParameterExistenceProof
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Convergence and conjugation invariance of regular orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory MulAction
open QuotientIntegration Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The orbit of a regular point is closed. -/
theorem isClosed_orbit_of_regular [CharZero F] (hG : IsConnectedReductive G) {x : Space G}
    (hx : Regular G x) : IsClosed (orbit (rationalPoints G) x) := by
  obtain ⟨hreg, S, t, ht, he⟩ := hx
  exact toralOrbitClosed G hG x hreg S t ht he

/-- The rational Lie algebra is Hausdorff and locally compact. -/
theorem space_t2_locallyCompact :
    T2Space (Space G) ∧ LocallyCompactSpace (Space G) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : ContinuousAdd (Space G) := IsModuleTopology.toContinuousAdd F _
  let c := Lie.coordinateEquiv (Lie.finiteCoordinates G) F
  let e : Space G ≃ₜ (Fin _ → F) :=
    { c.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap c.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap c.symm.toLinearMap }
  exact ⟨e.isEmbedding.t2Space, e.isOpenEmbedding.locallyCompactSpace⟩

section Transport

variable {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]

private theorem conj_mem_stabilizer_smul_iff (g : Γ) (x : X) (c : Γ) :
    g * c * g⁻¹ ∈ stabilizer Γ (g • x) ↔ c ∈ stabilizer Γ x := by
  simp only [mem_stabilizer_iff, mul_smul, inv_smul_smul, smul_left_cancel_iff]

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- Left translation by `g` identifies the orbit quotients of `x` and `g • x`. -/
def orbitQuotientSmul (g : Γ) (x : X) :
    LeftQuotient (stabilizer Γ x) ≃ₜ LeftQuotient (stabilizer Γ (g • x)) :=
  Homeomorph.Quotient.congr (Homeomorph.mulLeft g) (by
    intro a b
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change b * a⁻¹ ∈ stabilizer Γ x ↔ (g * b) * (g * a)⁻¹ ∈ stabilizer Γ (g • x)
    rw [show (g * b) * (g * a)⁻¹ = g * (b * a⁻¹) * g⁻¹ by group]
    exact (conj_mem_stabilizer_smul_iff g x _).symm)

@[simp] theorem orbitQuotientSmul_mk (g : Γ) (x : X) (a : Γ) :
    orbitQuotientSmul g x (Quotient.mk _ a) = Quotient.mk _ (g * a) := rfl

theorem orbitFunction_orbitQuotientSmul {A : Type*} (g : Γ) (x : X) (f : X → A)
    (q : LeftQuotient (stabilizer Γ x)) :
    ActionOrbital.orbitFunction Γ (g • x) f (orbitQuotientSmul g x q) =
      ActionOrbital.orbitFunction Γ x f q := by
  induction q using Quotient.inductionOn with
  | h a =>
    change f ((g * a)⁻¹ • g • x) = f (a⁻¹ • x)
    rw [mul_inv_rev, mul_smul, inv_smul_smul]

theorem orbitalIntegral_map_orbitQuotientSmul (g : Γ) (x : X)
    [MeasurableSpace (LeftQuotient (stabilizer Γ x))] [BorelSpace (LeftQuotient (stabilizer Γ x))]
    [MeasurableSpace (LeftQuotient (stabilizer Γ (g • x)))]
    [BorelSpace (LeftQuotient (stabilizer Γ (g • x)))]
    (ν : Measure (LeftQuotient (stabilizer Γ x))) (f : X → ℂ) :
    ActionOrbital.orbitalIntegral Γ (g • x) (ν.map (orbitQuotientSmul g x)) f =
      ActionOrbital.orbitalIntegral Γ x ν f := by
  unfold ActionOrbital.orbitalIntegral
  rw [show (orbitQuotientSmul g x : _ → _) = (orbitQuotientSmul g x).toMeasurableEquiv from rfl,
    integral_map_equiv]
  exact integral_congr_ae (Eventually.of_forall
    (orbitFunction_orbitQuotientSmul g x f))

variable [MeasurableSpace Γ] [BorelSpace Γ]


private theorem quotientAverage_orbitQuotientSmul (g : Γ) (x : X)
    (hH : IsClosed (stabilizer Γ x : Set Γ)) (hK : IsClosed (stabilizer Γ (g • x) : Set Γ))
    (μH : Measure (stabilizer Γ x)) [Measure.IsMulRightInvariant μH]
    (μK : Measure (stabilizer Γ (g • x))) [Measure.IsMulRightInvariant μK]
    (hμ : μH.map (fun t => g * t.val * g⁻¹) = μK.map Subtype.val)
    (f : Γ → ℂ) (q : LeftQuotient (stabilizer Γ x)) :
    quotientAverage (stabilizer Γ (g • x)) μK f (orbitQuotientSmul g x q) =
      quotientAverage (stabilizer Γ x) μH (fun a => f (g * a)) q := by
  induction q using Quotient.inductionOn with
  | h a =>
    rw [orbitQuotientSmul_mk, quotientAverage_mk, quotientAverage_mk]
    let c : Γ ≃ₜ Γ := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
    have hc : MeasurableEmbedding (fun t : stabilizer Γ x => g * t.val * g⁻¹) :=
      c.toMeasurableEquiv.measurableEmbedding.comp
        (MeasurableEmbedding.subtype_coe hH.measurableSet)
    calc
      (∫ k : stabilizer Γ (g • x), f (k.val * (g * a)) ∂μK) =
          ∫ z, f (z * (g * a)) ∂(μK.map Subtype.val) :=
        ((MeasurableEmbedding.subtype_coe hK.measurableSet :
          MeasurableEmbedding (Subtype.val : stabilizer Γ (g • x) → Γ)).integral_map
          (fun z => f (z * (g * a)))).symm
      _ = ∫ z, f (z * (g * a)) ∂(μH.map (fun t => g * t.val * g⁻¹)) := by rw [hμ]
      _ = ∫ h : stabilizer Γ x, f (g * h.val * g⁻¹ * (g * a)) ∂μH :=
        hc.integral_map (fun z => f (z * (g * a)))
      _ = ∫ h : stabilizer Γ x, f (g * (h.val * a)) ∂μH := by
        simp only [mul_assoc, inv_mul_cancel_left]

/-- Left translation transports a compatible quotient measure for `x` to one for
`g • x`, when the stabilizer measures correspond under conjugation by `g`. -/
theorem isCompatible_map_orbitQuotientSmul (g : Γ) (x : X)
    [MeasurableSpace (LeftQuotient (stabilizer Γ x))] [BorelSpace (LeftQuotient (stabilizer Γ x))]
    [MeasurableSpace (LeftQuotient (stabilizer Γ (g • x)))]
    [BorelSpace (LeftQuotient (stabilizer Γ (g • x)))]
    (hH : IsClosed (stabilizer Γ x : Set Γ)) (hK : IsClosed (stabilizer Γ (g • x) : Set Γ))
    (dg : Measure Γ) [Measure.IsMulLeftInvariant dg]
    (μH : Measure (stabilizer Γ x)) [Measure.IsMulRightInvariant μH]
    (μK : Measure (stabilizer Γ (g • x))) [Measure.IsMulRightInvariant μK]
    (hμ : μH.map (fun t => g * t.val * g⁻¹) = μK.map Subtype.val)
    (ν : Measure (LeftQuotient (stabilizer Γ x)))
    (hν : IsCompatible (stabilizer Γ x) dg μH ν) :
    IsCompatible (stabilizer Γ (g • x)) dg μK (ν.map (orbitQuotientSmul g x)) where
  nonzero := (Measure.map_ne_zero_iff
    (orbitQuotientSmul g x).continuous.measurable.aemeasurable).2 hν.nonzero
  regular := by
    let := hν.regular
    exact Measure.Regular.map (orbitQuotientSmul g x)
  right_invariant k := by
    let e := orbitQuotientSmul g x
    let source := rightTranslate (stabilizer Γ x) k
    let target := rightTranslate (stabilizer Γ (g • x)) k
    refine ⟨target.continuous.measurable, ?_⟩
    have hcomm : target ∘ e = e ∘ source := by
      funext q
      induction q using Quotient.inductionOn with
      | h a =>
        simp only [e, source, target, Function.comp_apply, rightTranslate_mk,
          orbitQuotientSmul_mk, mul_assoc]
    change Measure.map target (Measure.map e ν) = Measure.map e ν
    rw [Measure.map_map target.continuous.measurable e.continuous.measurable,
      hcomm, ← Measure.map_map e.continuous.measurable source.continuous.measurable]
    exact congrArg (Measure.map e) (hν.right_invariant k).map_eq
  averaging_integrable f hf hfc := by
    apply (integrable_map_equiv (orbitQuotientSmul g x).toMeasurableEquiv _).2
    change Integrable (fun q => quotientAverage _ μK f (orbitQuotientSmul g x q)) ν
    simp_rw [quotientAverage_orbitQuotientSmul g x hH hK μH μK hμ]
    exact hν.averaging_integrable (fun a => f (g * a))
      (hf.comp (Homeomorph.mulLeft g).continuous)
      (hfc.comp_isClosedEmbedding (Homeomorph.mulLeft g).isClosedEmbedding)
  integral_formula f hf hfc := by
    let e := orbitQuotientSmul g x
    calc
      (∫ q, quotientAverage _ μK f q ∂Measure.map e ν) =
          ∫ q, quotientAverage _ μK f (e q) ∂ν := integral_map_equiv e.toMeasurableEquiv _
      _ = ∫ q, quotientAverage _ μH (fun a => f (g * a)) q ∂ν := by
        simp_rw [e, quotientAverage_orbitQuotientSmul g x hH hK μH μK hμ]
      _ = ∫ a, f (g * a) ∂dg :=
        hν.integral_formula (fun a => f (g * a))
          (hf.comp (Homeomorph.mulLeft g).continuous)
          (hfc.comp_isClosedEmbedding (Homeomorph.mulLeft g).isClosedEmbedding)
      _ = ∫ a, f a ∂dg := integral_mul_left_eq_self f g

end Transport

private theorem eq_of_toBase {S : Scheme} {T : Over S} (φ ψ : T ⟶ Over.mk (𝟙 S)) : φ = ψ :=
  Over.mkIdTerminal.hom_ext _ _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- Conjugating by a rational section conjugates the scheme centralizer of a
tangent vector. -/
theorem mem_elementCentralizer_smul (g : rationalPoints G) (x : Space G)
    {V : Over (Spec (CommRingCat.of F))} (y : V ⟶ G.X) :
    y ∈ (Lie.elementCentralizer G (g • x).toMul).carrier V ↔
      (G.constantPoint g V)⁻¹ * y * G.constantPoint g V ∈
        (Lie.elementCentralizer G x.toMul).carrier V := by
  have key : ∀ (A : Type u) [CommRing A] [Algebra (CommRingCat.of F) A]
      (a : (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of F) A)) ⟶ V),
      Commute (Lie.constant G (a ≫ y))
          (lieKernelMap G (Algebra.ofId (CommRingCat.of F) A) (g • x).toMul).val ↔
        Commute (Lie.constant G (a ≫ ((G.constantPoint g V)⁻¹ * y * G.constantPoint g V)))
          (lieKernelMap G (Algebra.ofId (CommRingCat.of F) A) x.toMul).val := by
    intro A _ _ a
    have hc : a ≫ G.constantPoint g V = Lie.affineMap G (Algebra.ofId (CommRingCat.of F) A)
        (AffineWeil.sectionsCoeffEquiv F G g) := by
      have e1 : AffineWeil.sectionsCoeffEquiv F G g = G.constantPoint g
          ((algSpec (CommRingCat.of F)).obj
            (Opposite.op (CommAlgCat.of (CommRingCat.of F) (CommRingCat.of F)))) := by
        unfold GroupScheme.constantPoint
        exact congrArg (fun u : _ ⟶ Over.mk (𝟙 (Spec (CommRingCat.of F))) => u ≫ g)
          (eq_of_toBase (ringTestSelfIso F).hom _)
      rw [G.constantPoint_naturality, Lie.affineMap_apply, e1, G.constantPoint_naturality]
    have hX : lieKernelMap G (Algebra.ofId (CommRingCat.of F) A) (g • x).toMul =
        lieKernelConjugation G (a ≫ G.constantPoint g V)
          (lieKernelMap G (Algebra.ofId (CommRingCat.of F) A) x.toMul) := by
      rw [hc]
      exact lieKernelConjugation_naturality G _ _ _
    rw [hX, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, map_mul, map_mul, map_inv]
    set C := Lie.constant G (a ≫ G.constantPoint g V)
    set k := Lie.constant G (a ≫ y)
    change Commute k (C * _ * C⁻¹) ↔ _
    rw [← Commute.conj_iff C (a := C⁻¹ * k * C), show C * (C⁻¹ * k * C) * C⁻¹ = k by group]
  exact ⟨fun h A _ _ a => (key A a).1 (h A a), fun h A _ _ a => (key A a).2 (h A a)⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Regularity is stable under rational conjugation. -/
theorem regular_smul (g : rationalPoints G) {x : Space G} (hx : Regular G x) :
    Regular G (g • x) := by
  obtain ⟨hd, S, t, ht, he⟩ := hx
  refine ⟨by rwa [LeviDescentActual.lieDiscriminant_smul_rational], S,
    t ≫ (G.innerIso g).hom, ht.comp_iso _, (he.comp_iso _).1, ?_⟩
  ext V w
  rw [MaximalTorusParameterExistence.mem_range_comp_innerIso_iff, he.2,
    mem_elementCentralizer_smul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem regular_smul_iff (g : rationalPoints G) (x : Space G) :
    Regular G (g • x) ↔ Regular G x :=
  ⟨fun h => by simpa only [inv_smul_smul] using regular_smul g⁻¹ h, regular_smul g⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- Rational conjugation sends the centralizer of `x` to that of `g • x`. -/
theorem sendsTorus_smul (g : rationalPoints G) (x : Space G) : SendsTorus G x (g • x) g :=
  fun t => (conj_mem_stabilizer_smul_iff g x t).symm

variable {ψ : UnitaryAdditiveCharacter F}

namespace Kernel

/-- Absolute convergence of every regular orbital integral: the orbit map is a
closed embedding of the quotient, so a test pulls back to a continuous function
with compact support. -/
theorem converges [CharZero F] (hG : IsConnectedReductive G) (P : Kernel G ψ) :
    P.Converges := by
  intro x hx f
  have hc := isClosed_orbit_of_regular hG hx
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have he := RationalLie.closedOrbitEmbedding (rationalPoints G) x hc
  have hcomp : ActionOrbital.orbitFunction (rationalPoints G) x f.val =
      f.val ∘ ActionOrbital.orbitFunction (rationalPoints G) x id := by
    funext q
    induction q using Quotient.inductionOn with | h g => rfl
  have := (P.measures x hx).compat.regular
  rw [hcomp]
  exact (f.prop.1.continuous.comp he.continuous).integrable_of_hasCompactSupport
    (f.prop.2.comp_isClosedEmbedding he)

/-- For coherent measures the quotient measure of `g • x` is the left translate of
that of `x`. -/
theorem measures_smul_ν (P : Kernel G ψ) (hcoh : CoherentMeasures G P.dg P.measures)
    (g : rationalPoints G) {x : Space G} (hx : Regular G x) :
    (P.measures (g • x) (regular_smul g hx)).ν =
      (P.measures x hx).ν.map (orbitQuotientSmul g x) := by
  have := P.dg.prop
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have hy := regular_smul g hx
  exact IsCompatible.unique (P.measures (g • x) hy).closed (P.measures (g • x) hy).compat
    (isCompatible_map_orbitQuotientSmul g x (P.measures x hx).closed
      (P.measures (g • x) hy).closed P.dg.val _ _
      (hcoh x (g • x) hx hy g (sendsTorus_smul g x)) _ (P.measures x hx).compat)

/-- Invariance of the normalized orbital integral under rational conjugation. -/
theorem J_smul (P : Kernel G ψ) (hcoh : CoherentMeasures G P.dg P.measures)
    (g : rationalPoints G) (x : Space G) (f : SchwartzBruhat (Space G)) :
    P.J (g • x) f = P.J x f := by
  unfold Kernel.J
  by_cases hx : Regular G x
  · rw [dite_eq_left_of_eq_true (eq_true (regular_smul g hx)), dite_eq_left_of_eq_true (eq_true hx), measures_smul_ν P hcoh g hx,
      orbitalIntegral_map_orbitQuotientSmul]
    unfold lieDiscriminantFactor
    rw [LeviDescentActual.lieDiscriminant_smul_rational]
  · rw [dite_eq_right_of_eq_false (eq_false (mt (regular_smul_iff g x).1 hx)),
      dite_eq_right_of_eq_false (eq_false hx)]

end Kernel

end Langlands.Endoscopy.LieKernel
