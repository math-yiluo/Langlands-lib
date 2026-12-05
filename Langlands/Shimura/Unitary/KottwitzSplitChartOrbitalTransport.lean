import Langlands.Shimura.Unitary.KottwitzSplitChartFactorMatching

/-!
# Scalar extension, centralizers and measures in the product coordinates of a split chart

At a prime where every place of `E` splits in `K`, this module computes the scalar extension
of base points in the product coordinates of `KottwitzSplitChartCoordinates`, transfers
regularity to the upper components, and shows that norm associated Haar measures on the two
centralizers are determined by one isomorphism of the centralizers. It also identifies the
topology of the local data of the unramified extension with its canonical topology. See the
paired Markdown.
-/

noncomputable section

open NumberField IsDedekindDomain Topology MeasureTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula

section Extend

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)

/-- At an upper place, the component of the scalar extension of a base point is the scalar
extension of its component. -/
theorem extensionCoordinates_extendPoints_fst (x : LocalPoints σ (rationalPrimePlace p))
    (w : UpperPlace E K p) :
    (extensionCoordinates D hsplit (D.extendPoints x)).1 w =
      Matrix.GeneralLinearGroup.map
        (algebraMap (splitPlaceField w.1).Carrier
          (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))
        ((baseCoordinates c hsplit x).1 w) := by
  apply Units.ext
  ext a b
  rw [extensionCoordinates_apply, extensionCoordinatesMulEquiv_fst, upperFactor_val,
    extendPoints_eq_basePointsMap]
  exact extensionChart_baseChange (c := c) (S := D.extension.field.Carrier) (x := (x.1.1 : BaseField p ⊗[ℚ] A)) (w := w.1) (k := a) (l := b)

/-- The multiplier coordinate of the scalar extension of a base point is the scalar extension of
its multiplier coordinate. -/
theorem extensionCoordinates_extendPoints_snd (x : LocalPoints σ (rationalPrimePlace p)) :
    (extensionCoordinates D hsplit (D.extendPoints x)).2 =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] D.extension.field.Carrier)
        ((baseCoordinates c hsplit x).2) := by
  apply Units.ext
  ext a b
  have ha : a = 0 := Subsingleton.elim a 0
  have hb : b = 0 := Subsingleton.elim b 0
  subst ha hb
  rw [extensionCoordinates_apply, extensionCoordinatesMulEquiv_snd]
  have h := RingHom.congr_fun D.algebraMap_baseField_comp
    (baseFieldEquiv p (x.1.2 : BaseField p))
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.refl_apply] at h
  change (D.extension.baseMap (x.1.2 : BaseField p)) = _
  rw [show (D.extension.baseMap (x.1.2 : BaseField p)) =
      algebraMap (BaseField p) D.extension.field.Carrier (x.1.2 : BaseField p) from rfl]
  have h2 : (baseFieldEquiv p).symm.toRingEquiv ((baseFieldEquiv p) (x.1.2 : BaseField p)) =
      (x.1.2 : BaseField p) := (baseFieldEquiv p).symm_apply_apply _
  rw [h2] at h
  rw [h]
  change _ = algebraMap ℚ_[p] D.extension.field.Carrier
    (((baseCoordinates c hsplit x).2).val 0 0)
  rw [baseCoordinates_apply, baseCoordinatesMulEquiv_snd_val]
  simp

/-- At a split prime, the components at the upper places of an element stably conjugate to a
regular semisimple `gamma` are regular semisimple. -/
theorem isRegularSemisimple_baseCoordinates {gamma x : LocalPoints σ (rationalPrimePlace p)}
    (hreg : IsRegularSemisimple D.geometric gamma) (hx : IsStablyConjugate gamma x)
    (w : UpperPlace E K p) :
    JacquetLanglands.IsRegularSemisimple ((baseCoordinates c hsplit x).1 w) := by
  change (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w.1).charpoly.Separable
  rw [charpoly_chart_of_isStablyConjugate D.geometric hx w.1]
  exact separable_chart_of_isRegularSemisimple D.geometric hreg w.1

/-- Every element of `GL_1` of a field is regular semisimple. -/
theorem isRegularSemisimple_generalLinear_one {F : Type*} [Field F] (g : GeneralLinear 1 F) :
    JacquetLanglands.IsRegularSemisimple g := by
  change (g : Matrix (Fin 1) (Fin 1) F).charpoly.Separable
  rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]
  exact Polynomial.separable_X_sub_C

/-- At a split prime, two elements of the extension group commuting with the scalar extension of
a base point with separable chart components commute with each other. -/
theorem commute_of_commute_extendPoints {x : LocalPoints σ (rationalPrimePlace p)}
    (hxs : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {a b : D.ExtensionPoints} (ha : Commute a (D.extendPoints x))
    (hb : Commute b (D.extendPoints x)) : Commute a b := by
  have key : ∀ g : D.ExtensionPoints, Commute g (D.extendPoints x) →
      Commute (g.1.1 : D.extension.field.Carrier ⊗[ℚ] A)
        (AlgebraInvolution.changeCoefficients
          (IsScalarTower.toAlgHom ℚ (BaseField p) D.extension.field.Carrier)
          (x.1.1 : BaseField p ⊗[ℚ] A)) := by
    intro g hg
    have h1 := congrArg
      (fun z : D.ExtensionPoints => ((z.1.1 : (D.extension.field.Carrier ⊗[ℚ] A)ˣ) :
        D.extension.field.Carrier ⊗[ℚ] A)) hg.eq
    rw [extendPoints_eq_basePointsMap] at h1
    exact h1
  have hab := commute_of_commute_changeCoefficients c hxs (key a ha) (key b hb)
  show a * b = b * a
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (a.1.1 : D.extension.field.Carrier ⊗[ℚ] A) * b.1.1 = b.1.1 * a.1.1
    exact hab.eq
  · exact mul_comm _ _

/-- Norm association determines the twisted centralizer measure from the ordinary one. Assume
that for every place of `K` above `p` the chart matrix of `x` has separable characteristic
polynomial, so that the centralizer of `x_L` is commutative. Let `h` conjugate `δ` to an exact
norm of `x`, and let `Ψ` be an isomorphism of the centralizers acting by `t ↦ h t_L h⁻¹`. Then
every pair of norm associated measures `(mx, md)` satisfies `md = Ψ_* mx`. -/
theorem eq_map_of_isNormAssociatedHaar {x : LocalPoints σ (rationalPrimePlace p)}
    (hxs : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {δ h : D.ExtensionPoints} (hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x)
    (Ψ : letI := D.extension.localData.topology
      twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x ≃ₜ*
        twistedCentralizer D.twist δ)
    (hΨ : ∀ t, ((Ψ t : twistedCentralizer D.twist δ) : D.ExtensionPoints) =
      h * D.extendPoints (t : LocalPoints σ (rationalPrimePlace p)) * h⁻¹)
    {mx : Measure (twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x)}
    {md : letI := D.extension.localData.topology
      Measure (twistedCentralizer D.twist δ)}
    (hassoc : IsNormAssociatedHaar D x δ mx md) :
    letI := D.extension.localData.topology
    md = Measure.map Ψ mx := by
  let := D.extension.localData.topology
  have := extension_isTopologicalRing D
  have := D.extension.localData.fieldT2
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution D.extension.field.Carrier
  obtain ⟨y, hy, hmap⟩ := hassoc
  have hNδ : h⁻¹ * D.norm δ * h = D.extendPoints x := by
    rw [← hN, norm_eq_iteratedNorm, norm_eq_iteratedNorm, iteratedNorm_twistedConj,
      twist_iterate_eq_self]
  have hv : Commute (h⁻¹ * y) (D.extendPoints x) := by
    have h1 : (h⁻¹ * y)⁻¹ * D.extendPoints x * (h⁻¹ * y) = D.extendPoints x := by
      conv_lhs => rw [← hNδ]
      rw [← hy]
      group
    calc (h⁻¹ * y) * D.extendPoints x
        = (h⁻¹ * y) * ((h⁻¹ * y)⁻¹ * D.extendPoints x * (h⁻¹ * y)) := by rw [h1]
      _ = D.extendPoints x * (h⁻¹ * y) := by group
  have hconj : ∀ t : twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x,
      y⁻¹ * ((Ψ t : twistedCentralizer D.twist δ) : D.ExtensionPoints) * y =
        D.extendPoints (t : LocalPoints σ (rationalPrimePlace p)) := by
    intro t
    have ht : Commute (D.extendPoints (t : LocalPoints σ (rationalPrimePlace p)))
        (D.extendPoints x) := by
      have h1 : (t : LocalPoints σ (rationalPrimePlace p)) * x = x * t := by
        have h2 := (mem_twistedCentralizer_id_iff x t).mp t.2
        exact h2
      show D.extendPoints _ * D.extendPoints x = D.extendPoints x * D.extendPoints _
      rw [← map_mul, ← map_mul, h1]
    have hc := commute_of_commute_extendPoints D hxs hv ht
    rw [hΨ]
    calc y⁻¹ * (h * D.extendPoints (t : LocalPoints σ (rationalPrimePlace p)) * h⁻¹) * y
        = (h⁻¹ * y)⁻¹ * (D.extendPoints (t : LocalPoints σ (rationalPrimePlace p)) *
            (h⁻¹ * y)) := by group
      _ = (h⁻¹ * y)⁻¹ * ((h⁻¹ * y) *
            D.extendPoints (t : LocalPoints σ (rationalPrimePlace p))) := by rw [hc.eq]
      _ = D.extendPoints (t : LocalPoints σ (rationalPrimePlace p)) := by group
  have hclosed : IsClosed (twistedCentralizer D.twist δ : Set D.ExtensionPoints) :=
    isClosed_twistedCentralizer D.twist (continuous_twist D) δ
  have hF : MeasurableEmbedding (fun z : twistedCentralizer D.twist δ =>
      y⁻¹ * (z : D.ExtensionPoints) * y) := by
    have hconjE : MeasurableEmbedding (fun g : D.ExtensionPoints => y⁻¹ * g * y) :=
      (Homeomorph.mulLeft y⁻¹ |>.trans (Homeomorph.mulRight y)).measurableEmbedding
    exact hconjE.comp (MeasurableEmbedding.subtype_coe hclosed.measurableSet)
  apply hF.map_injective
  rw [hmap, Measure.map_map hF.measurable (map_continuous Ψ).measurable]
  congr 1
  funext t
  exact (hconj t).symm

/-- The topology of the local data of the unramified extension is its canonical topology: both
are the `ℚ_p`-module topology. -/
theorem extension_localData_topology_eq :
    D.extension.localData.topology = D.extension.field.canonicalTopologicalData.topology := by
  have h1 : D.extension.localData.topology =
      moduleTopology (Padic p) D.extension.field.Carrier := by
    let := D.extension.localData.topology
    have := D.extension.localData.moduleTopology
    exact eq_moduleTopology (Padic p) D.extension.field.Carrier
  have h2 : D.extension.field.canonicalTopologicalData.topology =
      moduleTopology (Padic p) D.extension.field.Carrier := by
    let := D.extension.field.canonicalTopologicalData.topology
    have := D.extension.field.canonicalTopologicalData.moduleTopology
    exact eq_moduleTopology (Padic p) D.extension.field.Carrier
  exact h1.trans h2.symm

/-- The identity of `GL_m(L)`, from the topology of the local data of the extension to its
canonical topology, as an isomorphism of topological groups. -/
def extensionGeneralLinearCanonicalEquiv (m : ℕ) :
    @ContinuousMulEquiv (GeneralLinear m D.extension.field.Carrier)
      (D.extension.localData.generalLinearTopology m)
      (GeneralLinear m D.extension.field.Carrier)
      (D.extension.field.canonicalGeneralLinearTopology m) _ _ :=
  have h : D.extension.localData.generalLinearTopology m =
      D.extension.field.canonicalGeneralLinearTopology m := by
    unfold PadicField.TopologicalData.generalLinearTopology
      PadicField.canonicalGeneralLinearTopology PadicField.TopologicalData.generalLinearTopology
    rw [extension_localData_topology_eq D]
  @ContinuousMulEquiv.mk (GeneralLinear m D.extension.field.Carrier)
    (D.extension.localData.generalLinearTopology m) (GeneralLinear m D.extension.field.Carrier)
    (D.extension.field.canonicalGeneralLinearTopology m) _ _ (MulEquiv.refl _)
    (continuous_id_of_le h.le) (continuous_id_of_le h.ge)

theorem extensionGeneralLinearCanonicalEquiv_apply (m : ℕ)
    (g : GeneralLinear m D.extension.field.Carrier) :
    extensionGeneralLinearCanonicalEquiv D m g = g :=
  rfl

end Extend

end Langlands.Shimura.KottwitzLocal
