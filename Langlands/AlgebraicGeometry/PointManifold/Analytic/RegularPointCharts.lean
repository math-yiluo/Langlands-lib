import Langlands.AlgebraicGeometry.PointManifold.Analytic.PointCharts
import Langlands.AlgebraicGeometry.PointManifold.Analytic.EvaluationDerivation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Regular charts on complex points with values in complex normed spaces -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Filter Topology
open _root_.AlgebraicGeometry
open scoped ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

section Derivation

open Analytic in
/-- A tangent of a family of algebra points of `B` that kills the image of a formally unramified
ring homomorphism `A → B` kills all of `B`. This is the ring-homomorphism form of
`Analytic.evaluationDerivation_eq_zero_of_unramified`: no algebra structure on `A` is used. -/
theorem fderiv_eq_zero_of_formallyUnramified {k A B E : Type*} [NontriviallyNormedField k]
    [CommRing A] [CommRing B] [Algebra k B] [NormedAddCommGroup E] [NormedSpace k E]
    (φ : A →+* B) (hφ : φ.FormallyUnramified) (q : E → (B →ₐ[k] k)) (t v : E)
    (h : ∀ b, DifferentiableAt k (fun x => q x b) t)
    (hzero : ∀ a, fderiv k (fun x => q x (φ a)) t v = 0) (b : B) :
    fderiv k (fun x => q x b) t v = 0 := by
  let : Algebra A B := φ.toAlgebra
  let : Algebra B k := pointAlgebra (q t)
  let : Algebra A k := ((q t).toRingHom.comp φ).toAlgebra
  let : IsScalarTower A B k := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.FormallyUnramified A B := hφ
  let D := evaluationDerivation q t v h
  let DA : Derivation A B k := Derivation.mk' {
    toFun := D
    map_add' := D.map_add
    map_smul' := by
      intro a b
      change D (algebraMap A B a * b) = a • D b
      rw [D.leibniz]
      have hz : D (algebraMap A B a) = 0 := hzero a
      rw [hz, smul_zero, add_zero]
      rfl
  } D.leibniz
  have : Subsingleton (Derivation A B k) :=
    (KaehlerDifferential.linearMapEquivDerivation A B).toEquiv.surjective.subsingleton
  exact congrArg (fun d : Derivation A B k => d b) (Subsingleton.elim DA 0)

end Derivation

section InverseFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The inverse function theorem for a map that is `C²` on an open set: at a point where the
derivative is invertible there is an open partial homeomorphism given by the map, with source in
the open set and `C²` inverse on its target. -/
theorem exists_openPartialHomeomorph_of_contDiffOn {f : E → F} {O : Set E} (hO : IsOpen O)
    (hf : ContDiffOn ℂ 2 f O) {x : E} (hx : x ∈ O) {L : E ≃L[ℂ] F}
    (hL : HasFDerivAt f (L : E →L[ℂ] F) x) :
    ∃ e : OpenPartialHomeomorph E F, (e : E → F) = f ∧ x ∈ e.source ∧ e.source ⊆ O ∧
      ContDiffOn ℂ 2 e.symm e.target := by
  have h := hf.contDiffAt (hO.mem_nhds hx)
  let e := h.toOpenPartialHomeomorph f hL (by norm_num)
  let S : Set E := O ∩ fderiv ℂ f ⁻¹' range ((↑) : (E ≃L[ℂ] F) → E →L[ℂ] F)
  have hS : IsOpen S :=
    (hf.continuousOn_fderiv_of_isOpen hO (by norm_num)).isOpen_inter_preimage hO
      ContinuousLinearEquiv.isOpen
  let e' := e.restrOpen S hS
  have he' : (e' : E → F) = f := rfl
  refine ⟨e', he', ⟨h.mem_toOpenPartialHomeomorph_source hL _, hx, ?_⟩, fun y hy ↦ hy.2.1, ?_⟩
  · change fderiv ℂ f x ∈ range ((↑) : (E ≃L[ℂ] F) → E →L[ℂ] F)
    rw [hL.fderiv]
    exact mem_range_self L
  · intro y hy
    have hmem := e'.map_target hy
    obtain ⟨d, hd⟩ := hmem.2.2
    have hfy : ContDiffAt ℂ 2 f (e'.symm y) := hf.contDiffAt (hO.mem_nhds hmem.2.1)
    apply (e'.contDiffAt_symm hy (f₀' := d) ?_ hfy).contDiffWithinAt
    rw [he', hd]
    exact (hfy.differentiableAt (by norm_num)).hasFDerivAt

end InverseFunction

variable {X Y : Over (Spec (CommRingCat.of ℂ))}
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {G' : Type} [NormedAddCommGroup G'] [NormedSpace ℂ G']

/-- An open partial homeomorphism from the complex points of `X` to a complex normed space is a
*regular chart* if its inverse is a regular `C²` family at every point of its target, and its
values along every regular `C²` family through its source are `C²`. -/
structure IsRegularChart (ψ : OpenPartialHomeomorph (RationalPoint ℂ X) G) : Prop where
  regularC2At_symm : ∀ z ∈ ψ.target, RegularC2At (fun w => ψ.symm w) z
  contDiffAt_comp : ∀ {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
    {γ : T → RationalPoint ℂ X} {t₀ : T}, RegularC2At γ t₀ → γ t₀ ∈ ψ.source →
      ContDiffAt ℂ 2 (fun t => ψ (γ t)) t₀

namespace IsRegularChart

variable {ψ φ : OpenPartialHomeomorph (RationalPoint ℂ X) G}

/-- The transition map between two regular charts is `C²`. -/
theorem contDiffAt_transition (hφ : IsRegularChart φ) {ψ' : OpenPartialHomeomorph
    (RationalPoint ℂ X) G'} (hψ : IsRegularChart ψ') {z : G}
    (hz : z ∈ (φ.symm.trans ψ').source) : ContDiffAt ℂ 2 (ψ' ∘ φ.symm) z :=
  hψ.contDiffAt_comp (hφ.regularC2At_symm z hz.1) hz.2

/-- Composing a regular chart with a `C²` open partial homeomorphism with `C²` inverse gives a
regular chart. -/
theorem trans (hψ : IsRegularChart ψ) {e : OpenPartialHomeomorph G G'}
    (he : ContDiffOn ℂ 2 e e.source) (he' : ContDiffOn ℂ 2 e.symm e.target) :
    IsRegularChart (ψ.trans e) where
  regularC2At_symm z hz :=
    (hψ.regularC2At_symm (e.symm z) hz.2).comp_contDiffAt
      (he'.contDiffAt (e.open_target.mem_nhds hz.1))
  contDiffAt_comp := fun {T} _ _ {γ} {t₀} hγ h ↦ by
    have h1 : ContDiffAt ℂ 2 (fun t => ψ (γ t)) t₀ := hψ.contDiffAt_comp hγ h.1
    exact ContDiffAt.comp (g := e) (f := fun t => ψ (γ t)) t₀
      (he.contDiffAt (e.open_source.mem_nhds h.2)) h1

/-- Restricting a regular chart to an open set gives a regular chart. -/
theorem restrOpen (hψ : IsRegularChart ψ) (s : Set (RationalPoint ℂ X)) (hs : IsOpen s) :
    IsRegularChart (ψ.restrOpen s hs) where
  regularC2At_symm z hz := hψ.regularC2At_symm z hz.1
  contDiffAt_comp hγ h := hψ.contDiffAt_comp hγ h.1

end IsRegularChart

namespace PointChart

variable {d : ℕ} (c : PointChart X d)

/-- A point chart as an open partial homeomorphism of the complex points. -/
def toOpenPartialHomeomorph : OpenPartialHomeomorph (RationalPoint ℂ X) (Fin d → ℂ) where
  toFun := c.toCoord
  invFun := c.ofCoord
  source := c.source
  target := c.chart.homeomorph.target
  map_source' _ h := c.toCoord_mem_target h
  map_target' _ h := c.ofCoord_mem_source h
  left_inv' _ h := c.ofCoord_toCoord h
  right_inv' _ h := c.toCoord_ofCoord h
  open_source := c.isOpen_source
  open_target := c.chart.homeomorph.open_target
  continuousOn_toFun := c.continuousOn_toCoord
  continuousOn_invFun := c.continuousOn_ofCoord

@[simp] theorem toOpenPartialHomeomorph_apply (y : RationalPoint ℂ X) :
    c.toOpenPartialHomeomorph y = c.toCoord y := rfl

@[simp] theorem toOpenPartialHomeomorph_symm_apply (v : Fin d → ℂ) :
    c.toOpenPartialHomeomorph.symm v = c.ofCoord v := rfl

@[simp] theorem toOpenPartialHomeomorph_source : c.toOpenPartialHomeomorph.source = c.source :=
  rfl

@[simp] theorem toOpenPartialHomeomorph_target :
    c.toOpenPartialHomeomorph.target = c.chart.homeomorph.target := rfl

theorem regularC2At_toOpenPartialHomeomorph_symm {z : Fin d → ℂ}
    (hz : z ∈ c.toOpenPartialHomeomorph.target) :
    RegularC2At (fun w => c.toOpenPartialHomeomorph.symm w) z := by
  rw [toOpenPartialHomeomorph_target] at hz
  simp only [toOpenPartialHomeomorph_symm_apply]
  exact c.regularC2At_ofCoord hz

theorem contDiffAt_toOpenPartialHomeomorph_comp {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℂ T] {γ : T → RationalPoint ℂ X} {t₀ : T} (hγ : RegularC2At γ t₀)
    (h : γ t₀ ∈ c.toOpenPartialHomeomorph.source) :
    ContDiffAt ℂ 2 (fun t => c.toOpenPartialHomeomorph (γ t)) t₀ := by
  rw [toOpenPartialHomeomorph_source] at h
  simp only [toOpenPartialHomeomorph_apply]
  exact hγ.contDiffAt_toCoord c h

/-- Point charts are regular charts. -/
theorem isRegularChart : IsRegularChart c.toOpenPartialHomeomorph :=
  ⟨fun _ hz => c.regularC2At_toOpenPartialHomeomorph_symm hz,
    fun hγ h => c.contDiffAt_toOpenPartialHomeomorph_comp hγ h⟩

end PointChart

end Langlands.AlgebraicGeometry.PointManifold
