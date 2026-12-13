import Langlands.BaseChange.Unitary.SimilitudeLeviMultiplierSum
import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterion.SplitNorm

/-! # The single twisted class in a nonempty scalar norm fibre -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open MeasureTheory Topology Langlands.GeneralLinear Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open private cyclicNorm_eq_orderedNorm from Langlands.BaseChange.Unitary.SimilitudeSplitNorm

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Single
variable {G : Type*} [Group G] (θ : G →* G) (X : Set G)

/-- The set is empty or contained in a single twisted conjugacy class. -/
def AtMostOneTwistedClass : Prop :=
  ∀ y ∈ X, ∀ z ∈ X, IsTwistedConjugate ⊤ θ y z

variable {θ X}

theorem AtMostOneTwistedClass.representatives (h : AtMostOneTwistedClass θ X) :
    Nonempty (ConjugacyRepresentatives θ X) := by
  by_cases hx : X.Nonempty
  · obtain ⟨x, hx⟩ := hx
    exact ⟨⟨1, fun _ => ⟨x, hx⟩, fun y => ⟨0, h x hx y.val y.property⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩⟩
  · exact ⟨⟨0, Fin.elim0, fun y => (hx ⟨_, y.property⟩).elim, fun i => Fin.elim0 i⟩⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} {N : G → Measure G → Prop} {f : G → ℂ} {z : ℂ}

/-- All the local evaluations use the prescribed normalization. If the fibre
is empty the value must be supplied as zero. -/
theorem AtMostOneTwistedClass.eq_value (h : AtMostOneTwistedClass θ X)
    (hz : HasOrbitalSum θ μ X N f z) (v : ℂ) (he : ¬ X.Nonempty → v = 0)
    (hm : ∀ y : X, ∃ m : OrbitalMeasuresAt θ μ y.val,
      N y.val (m.centralizer.map Subtype.val) ∧ twistedOrbitalIntegral θ y.val m.quotient f = v) :
    z = v := by
  obtain ⟨r, hr⟩ := hz
  choose m hn hv using hm
  let o : RegularOrbitalMeasures θ μ X :=
    { centralizer := fun y => (m y).centralizer
      quotient := fun y => (m y).quotient
      haar := fun y => (m y).haar
      rightInvariant := fun y => (m y).rightInvariant
      compatible := fun y => (m y).compatible }
  rw [← hr o hn, ConjugacyRepresentatives.signedOrbitalIntegral]
  by_cases hx : X.Nonempty
  · obtain ⟨y, hy⟩ := hx
    obtain ⟨i, _⟩ := r.covers ⟨y, hy⟩
    let : Unique (Fin r.count) := ⟨⟨i⟩, fun j => r.distinct j i
      (h _ (r.rep j).property _ (r.rep i).property)⟩
    rw [Fintype.sum_unique, one_mul]
    exact hv _
  · rw [he hx]
    exact Finset.sum_eq_zero fun i _ => (hx ⟨_, (r.rep i).property⟩).elim

end Single

namespace UnramifiedSimilitudeDatum

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

local notation "e₀" => scalarGeneralLinearEquiv F
local notation "e₁" => scalarGeneralLinearEquiv E.extension.L
local notation "τ" => Units.map E.generator.toRingHom.toMonoidHom
local notation "v" => Units.map (algebraMap F E.extension.L).toMonoidHom
local notation "bc" => Langlands.BaseChange.baseChange F E.extension.L 1

theorem scalarEquiv_generator (s : E.extension.Lˣ) :
    (e₁) ((τ) s) = entrywiseAut E.generator 1 ((e₁) s) := by
  apply Units.ext
  exact Matrix.ext fun _ _ => rfl

theorem scalarEquiv_baseChange (s : Fˣ) : (e₁) ((v) s) = (bc) ((e₀) s) := by
  apply Units.ext
  exact Matrix.ext fun _ _ => rfl

theorem cyclicNorm_scalarEquiv (s : E.extension.Lˣ) :
    cyclicNorm E.generator E.degree ((e₁) s) = (bc) ((e₀) (E.scalarNorm s)) := by
  let σ : MulAut E.extension.Lˣ := Units.mapEquiv E.generator.toRingEquiv.toMulEquiv
  rw [cyclicNorm_eq_orderedNorm]
  exact (orderedNorm_hom (e₁).toMulEquiv.toMonoidHom σ (entrywiseAut E.generator 1)
    E.scalarEquiv_generator E.degree s).symm.trans
      ((congrArg (⇑(e₁)) (E.orderedNorm_generatorUnits s)).trans (E.scalarEquiv_baseChange _))

theorem isNorm_scalarEquiv_iff (t : Fˣ) :
    IsNorm E.generator E.degree ((e₀) t) ↔ {y | t = E.scalarNorm y}.Nonempty := by
  constructor
  · rintro ⟨δ, a, ha⟩
    obtain ⟨s, rfl⟩ := (e₁).surjective δ
    rw [E.cyclicNorm_scalarEquiv, ← E.scalarEquiv_baseChange, ← E.scalarEquiv_baseChange] at ha
    have he := congrArg (⇑(e₁).symm) ha
    simp only [map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply] at he
    let : Nontrivial E.extension.L := Module.finrank_pos_iff.mp (E.cyclic.2.1.symm ▸ E.cyclic.pos)
    refine ⟨s, Units.map_injective (algebraMap F E.extension.L).injective ?_⟩
    simpa [mul_assoc, mul_comm, mul_left_comm] using he.symm
  · rintro ⟨s, hs⟩
    refine ⟨(e₁) s, 1, ?_⟩
    rw [inv_one, one_mul, mul_one, E.cyclicNorm_scalarEquiv, show t = E.scalarNorm s from hs]

theorem scalarNormFibre_single (t : Fˣ) : AtMostOneTwistedClass (τ) {s | t = E.scalarNorm s} := by
  intro y hy z hz
  have hn : cyclicNorm E.generator E.degree ((e₁) y) = cyclicNorm E.generator E.degree ((e₁) z) := by
    rw [E.cyclicNorm_scalarEquiv, E.cyclicNorm_scalarEquiv, (show t = E.scalarNorm y from hy).symm,
      (show t = E.scalarNorm z from hz).symm]
  obtain ⟨g, hg⟩ := (cyclicNormLemma F E.extension.L E.generator E.degree 1 E.cyclic).2.2
    (δ := (e₁) y) (δ' := (e₁) z) ⟨1, by simp only [inv_one, one_mul, mul_one, hn]⟩
  obtain ⟨a, rfl⟩ := (e₁).surjective g
  refine ⟨a, trivial, (e₁).injective ?_⟩
  change (e₁) (a⁻¹ * y * (τ) a) = _
  rw [map_mul, map_mul, map_inv, E.scalarEquiv_generator]
  exact hg

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
