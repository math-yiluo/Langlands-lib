import Langlands.BaseChange.Unitary.SimilitudeDiagonalTorus
import Langlands.BaseChange.Unitary.SimilitudeRegularParameter
import Langlands.Shimura.Unitary.SimilitudeCentralizerPoints
import Langlands.GroupScheme.Rational.SplitSeriesExtension

/-! # Recognition of an elliptic diagonal centralizer -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.Shimura Langlands.Shimura.AlgebraInvolution
open Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

open private range_le_of_affinePoints pointCentralizer_affine from
  Langlands.BaseChange.Unitary.SimilitudeRegularParameter

variable {F C A I J : Type} [Field F] [CharZero F] [Field C] [Algebra F C]
  [FiniteDimensional F C] [Ring A] [Algebra F A] [Fintype I] [Nonempty I] [Fintype J]
  (c : AlgebraInvolution F C) (σ : AlgebraInvolution F A) (b : Module.Basis J F A)
  (x : σ.similitudes) (j : (I → C) →ₐ[F] A)

local notation "s" => diagonalInvolution (I := I) c
local notation "B" => σ.similitudeCentralizerAlgebra x
local notation "t" => σ.similitudeCentralizerInvolution x
local notation "bₜ" => Module.finBasis F (I → C)
local notation "G" => groupScheme b σ
local notation "T" => groupScheme bₜ s
local notation "S" => Spec (CommRingCat.of F)

/-- The diagonal algebra identified with the entire commutant. -/
def diagonalCentralizerChart (hj : Function.Injective j)
    (hr : ∀ a : A, a ∈ B ↔ a ∈ Set.range j) : (I → C) ≃ₐ[F] B :=
  AlgEquiv.ofBijective (j.codRestrict B (fun v => (hr _).2 ⟨v, rfl⟩))
    ⟨fun _ _ h => hj (congrArg Subtype.val h),
      fun a => by
        obtain ⟨v, hv⟩ := (hr a.val).1 a.property
        exact ⟨v, Subtype.ext hv⟩⟩

private def centralizerPointChart
    (hc : ∀ d, j ((s) d) = σ (j d)) (hj : Function.Injective j)
    (hr : ∀ a : A, a ∈ B ↔ a ∈ Set.range j)
    (U : Type) [CommRing U] [Algebra F U] :
    (s).Points U ≃* twistedCentralizer (MonoidHom.id (σ.Points U)) (σ.diagonalPoints U x) := by
  let e := diagonalCentralizerChart σ x j hj hr
  let eU := Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[U] U) e
  refine (similitudesEquiv ((s).baseChange U) ((t).baseChange U) eU ?_).trans
    (σ.similitudeCentralizerPointsEquiv x U)
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul u d => exact congrArg (fun y : B => u ⊗ₜ[F] y) (Subtype.ext (hc d))
  | add z w hz hw => simp only [map_add, hz, hw]

omit [CharZero F] [FiniteDimensional F C] [Fintype I] [Nonempty I] in
private theorem centralizerPointChart_val
    (hc : ∀ d, j ((s) d) = σ (j d)) (hj : Function.Injective j)
    (hr : ∀ a : A, a ∈ B ↔ a ∈ Set.range j)
    (U : Type) [CommRing U] [Algebra F U]
    (y : (s).Points U) :
    (centralizerPointChart c σ x j hc hj hr U y).val = mapAlgebraPoints s σ j hc U y := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    let e := diagonalCentralizerChart σ x j hj hr
    let eU := Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[U] U) e
    change σ.similitudeCentralizerInclusion x U (eU (y.val.1 : U ⊗[F] (I → C))) =
      Algebra.TensorProduct.map (AlgHom.id U U) j (y.val.1 : U ⊗[F] (I → C))
    generalize (y.val.1 : U ⊗[F] (I → C)) = z
    induction z using TensorProduct.inductionOn with
    | tmul u d => rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  · rfl

/-- A point whose commutant is an involution-preserving copy of a diagonal
algebra over a nonsplit coefficient field has a regular elliptic centralizer. -/
theorem isSimilitudeRegular_of_diagonalCentralizer (hc₀ : ∃ z, c z ≠ z)
    (hc : ∀ d, j ((s) d) = σ (j d)) (hj : Function.Injective j)
    (hr : ∀ a : A, a ∈ B ↔ a ∈ Set.range j) :
    IsSimilitudeRegular (scalarTorus b σ) true
      ((affinePointsEquiv b σ (CommAlgCat.of F F)).symm (σ.diagonalPoints F x)) := by
  let p : (G).affinePoints (CommAlgCat.of F F) :=
    (affinePointsEquiv b σ (CommAlgCat.of F F)).symm (σ.diagonalPoints F x)
  let i := mapAlgebra bₜ b s σ j hc
  have hT : IsTorus T := isTorus_diagonalSimilitude (I := I) c hc₀
  let Tc : CommGroupScheme S := { T with comm := hT.isCommMonObj }
  let : IsAffineHom (G).X.hom := isAffineHom_of_isAffine (G).X.hom
  obtain ⟨K, k, hk, hkl⟩ := (G).pointCentralizer_isClosedRepresentable
    ((ringTestSelfIso F).inv ≫ p)
  let : IsAffineHom K.X.hom := hkl.isAffineHom
  let : IsAffine K.X.left := isAffine_of_isAffineHom K.X.hom
  have hmono : Mono i.hom.hom := by
    constructor
    intro U u v h
    apply (pointsEquiv bₜ s U).injective
    let R := ((algΓ (CommRingCat.of F)).obj U).unop
    apply (centralizerPointChart c σ x j hc hj hr R).injective
    apply Subtype.ext
    rw [centralizerPointChart_val, centralizerPointChart_val,
      ← mapAlgebra_points bₜ b s σ j hc U u, ← mapAlgebra_points bₜ b s σ j hc U v, h]
  have hRange (U : CommAlgCat F) : (affinePointsTarget T i U).range =
      twistedCentralizer (MonoidHom.id _)
        ((G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId F U)) p) := by
    let e := affinePointsEquiv b σ U
    let δ := (G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId F U)) p
    have hδ : e δ = σ.diagonalPoints U x := by
      change affinePointsEquiv b σ U ((algSpec (CommRingCat.of F)).map
        (CommAlgCat.ofHom (Algebra.ofId F U)).op ≫ p) = _
      rw [affinePointsEquiv_naturality, MulEquiv.apply_symm_apply]
      apply Subtype.ext
      apply Prod.ext
      · apply Units.ext
        change changeCoefficients (Algebra.ofId F U) (1 ⊗ₜ[F] (x.val.1 : A)) =
          1 ⊗ₜ[F] (x.val.1 : A)
        simp
      · apply Units.ext
        change algebraMap F U (algebraMap F F (x.val.2 : F)) = algebraMap F U (x.val.2 : F)
        rw [Algebra.algebraMap_self]
        rfl
    let e' := affinePointsEquiv bₜ s U
    let w := centralizerPointChart c σ x j hc hj hr U
    have he (y : (T).affinePoints U) : e (affinePointsTarget T i U y) = (w (e' y)).val := by
      rw [centralizerPointChart_val, mapAlgebra_affinePoints]
    have hmem (z : (G).affinePoints U) : z ∈ twistedCentralizer (MonoidHom.id _) δ ↔
        e z ∈ twistedCentralizer (MonoidHom.id _) (σ.diagonalPoints U x) := by
      rw [← hδ]
      rw [twistedCentralizer_id, twistedCentralizer_id]
      change z ∈ Subgroup.centralizer {δ} ↔
        (e z : (σ.baseChange U).similitudes) ∈ Subgroup.centralizer {e δ}
      rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
        ← _root_.map_mul e, ← _root_.map_mul e]
      exact ⟨congrArg e, fun h => e.injective h⟩
    apply Subgroup.ext
    intro z
    constructor
    · rintro ⟨y, rfl⟩
      apply (hmem _).mpr
      rw [he]
      exact (w (e' y)).property
    · intro hz
      let a := w.symm ⟨e z, (hmem z).mp hz⟩
      refine ⟨e'.symm a, e.injective ?_⟩
      rw [he, MulEquiv.apply_symm_apply]
      exact congrArg Subtype.val (w.apply_symm_apply ⟨e z, (hmem z).mp hz⟩)
  have hK (U : CommAlgCat F) : (affinePointsTarget K k U).range =
      twistedCentralizer (MonoidHom.id _)
        ((G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId F U)) p) :=
    (congrArg (fun P => SubgroupFunctor.carrier P (ringTest F U)) hk.2).trans
      (pointCentralizer_affine F G p U)
  have hil : IsClosedSubgroup i := RelativeRoot.IsClosedSubgroup.of_range_eq hkl
    (le_antisymm (range_le_of_affinePoints i k fun U => ((hRange U).trans (hK U).symm).le)
      (range_le_of_affinePoints k i fun U => ((hK U).trans (hRange U).symm).le))
  exact ⟨Tc, i, ⟨hT, hil, hRange⟩, fun _ =>
    ⟨scalarTorus bₜ s, scalarTorus_comp_mapAlgebra _ _ _ _ _ _,
      diagonalScalarTorus_isSplitComponent c⟩⟩

end Langlands.BaseChange.Unitary
