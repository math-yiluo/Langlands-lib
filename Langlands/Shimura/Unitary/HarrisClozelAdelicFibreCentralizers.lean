import Langlands.Shimura.Unitary.HarrisClozelPlaceFibreCentralizers
import Langlands.Global.AdelicPositiveImageClosed

/-! # Centralizers on a regular twisted norm fibre over the adeles of `ℚ`

Let `a ∈ Aˣ` be unitary for the involution of the CM datum `D`, with separable reduced
characteristic polynomial. The twisted centralizer in `G_ℚ(𝔸_ℚ)` of a point `y` with
`y θ(y) = 1 ⊗ a` is identified, by conjugation by `g`, with the centralizer in `G₀(𝔸_ℚ)` of a
point `y'` whose image in `G_ℚ(𝔸_ℚ)` is `g⁻¹ (1 ⊗ a) g`. The identification is compatible with
the local identifications of `HarrisClozelPlaceFibreCentralizers` at every place, and at a place
where `g_v` lies in the good level it matches the good levels of `G_ℚ` and `G₀`. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula Langlands.CentralSimple
open Langlands.JacquetLanglands
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "rcoord" =>
  FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (CommAlgCat.of ℚ (Adeles ℚ))
local notation "sQ" => D.rationalInvolution.baseChange (Adeles ℚ)
local notation "jA" => AdelicGroupPoints.map ℚ G₀ GQ (unitaryDivisionInclusion D)

section AdelicPoint

/-- The point of `G_ℚ(𝔸_ℚ)` with coordinates `1 ⊗ a ∈ (𝔸_ℚ ⊗_ℚ A)ˣ`, for a unit `a` of `A`. -/
def divisionRationalAdelicPoint : Aˣ →* AdelicGroupPoints ℚ GQ :=
  (rcoord).symm.toMonoidHom.comp
    (Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] Adeles ℚ ⊗[ℚ] A).toMonoidHom)

theorem rcoord_divisionRationalAdelicPoint (a : Aˣ) :
    rcoord (divisionRationalAdelicPoint D a) =
      Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] Adeles ℚ ⊗[ℚ] A).toMonoidHom a :=
  MulEquiv.apply_symm_apply _ _

/-- The component at `v` of the adelic point of `a` is the local point of `a`. -/
theorem atPlace_divisionRationalAdelicPoint (v : Place ℚ) (a : Aˣ) :
    atPlace ℚ GQ v (divisionRationalAdelicPoint D a) = divisionRationalLocalPoint D v a := by
  apply (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).injective
  rw [affinePointsEquiv_atPlace, rcoord_divisionRationalAdelicPoint,
    affinePointsEquiv_divisionRationalLocalPoint]
  apply Units.ext
  change AlgebraInvolution.changeCoefficients (A := A) (adeleProjection ℚ v)
      ((1 : Adeles ℚ) ⊗ₜ[ℚ] (a : A)) = (1 : placeCompletion ℚ v) ⊗ₜ[ℚ] (a : A)
  rw [AlgebraInvolution.changeCoefficients_tmul, map_one]

/-- The adelic twist of `G_ℚ(𝔸_ℚ)` is an involution. -/
theorem divisionRationalAdelicTwist_twist (c : AdelicGroupPoints ℚ GQ) :
    divisionRationalAdelicTwist D (divisionRationalAdelicTwist D c) = c := by
  apply (rcoord).injective
  rw [rcoord_divisionRationalAdelicTwist, rcoord_divisionRationalAdelicTwist]
  exact (sQ).inverseUnits.left_inv _

/-- The adelic twist fixes the point with coordinates `1 ⊗ a` for a unitary `a`. -/
theorem divisionRationalAdelicTwist_adelicPoint {a : Aˣ} (ha : a ∈ D.involution.unitary) :
    divisionRationalAdelicTwist D (divisionRationalAdelicPoint D a) =
      divisionRationalAdelicPoint D a := by
  apply (rcoord).injective
  rw [rcoord_divisionRationalAdelicTwist, rcoord_divisionRationalAdelicPoint]
  apply Units.ext
  have ha' : D.involution ((a⁻¹ : Aˣ) : A) = a := by
    have h : a = D.involution.units a⁻¹ := ha
    exact (congrArg Units.val h).symm
  change (sQ) ((1 : Adeles ℚ) ⊗ₜ[ℚ] ((a⁻¹ : Aˣ) : A)) = (1 : Adeles ℚ) ⊗ₜ[ℚ] (a : A)
  rw [AlgebraInvolution.baseChange_tmul]
  exact congrArg _ ha'

/-- The points of `G_ℚ(𝔸_ℚ)` commuting with the point with coordinates `1 ⊗ a`, for a regular
unit `a`, commute with each other. -/
theorem commute_of_commute_divisionRationalAdelicPoint {a : Aˣ}
    (hreg : JacquetLanglands.IsRegular F A a) (c d : AdelicGroupPoints ℚ GQ)
    (hc : Commute c (divisionRationalAdelicPoint D a))
    (hd : Commute d (divisionRationalAdelicPoint D a)) : Commute c d := by
  have key : ∀ x : AdelicGroupPoints ℚ GQ, Commute x (divisionRationalAdelicPoint D a) →
      Commute ((rcoord).toMonoidHom x) (extendUnit (Adeles ℚ) a) := by
    intro x hx
    have h0 := hx.map (rcoord).toMonoidHom
    have h1 : (rcoord).toMonoidHom (divisionRationalAdelicPoint D a) = extendUnit (Adeles ℚ) a :=
      rcoord_divisionRationalAdelicPoint D a
    rw [h1] at h0
    exact h0
  have h := commute_of_commute_extendUnit (k := ℚ) a (commute_of_commute_regular hreg)
    (Adeles ℚ) _ _ (key c hc) (key d hd)
  have h' := h.map (rcoord).symm.toMonoidHom
  rwa [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply] at h'

end AdelicPoint

section Inclusion

/-- The adelic coordinates of the image in `G_ℚ(𝔸_ℚ)` of a point of `G₀(𝔸_ℚ)` are its unitary
coordinates. -/
theorem rcoord_map_unitaryDivisionInclusion (u : AdelicGroupPoints ℚ G₀) :
    rcoord (jA u) =
      (D.rationalUnitaryAffinePointsEquiv (CommAlgCat.of ℚ (Adeles ℚ)) u :
        (Adeles ℚ ⊗[ℚ] A)ˣ) :=
  affinePointsEquiv_unitaryDivisionInclusion D _ u

/-- The points of `G_ℚ(𝔸_ℚ)` fixed by the adelic twist are the images of points of
`G₀(𝔸_ℚ)`. -/
theorem exists_map_unitaryDivisionInclusion_eq_of_twist (c : AdelicGroupPoints ℚ GQ)
    (hc : divisionRationalAdelicTwist D c = c) :
    ∃ u : AdelicGroupPoints ℚ G₀, jA u = c := by
  have hmem : rcoord c ∈ (sQ).unitary := by
    have h := congrArg rcoord hc
    rw [rcoord_divisionRationalAdelicTwist] at h
    exact h.symm
  refine ⟨(D.rationalUnitaryAffinePointsEquiv (CommAlgCat.of ℚ (Adeles ℚ))).symm
    ⟨rcoord c, hmem⟩, ?_⟩
  apply (rcoord).injective
  rw [rcoord_map_unitaryDivisionInclusion, MulEquiv.apply_symm_apply]

/-- The images of points of `G₀(𝔸_ℚ)` are fixed by the adelic twist. -/
theorem divisionRationalAdelicTwist_map_unitaryDivisionInclusion (u : AdelicGroupPoints ℚ G₀) :
    divisionRationalAdelicTwist D (jA u) =
      jA u := by
  apply (rcoord).injective
  rw [rcoord_divisionRationalAdelicTwist, rcoord_map_unitaryDivisionInclusion]
  exact ((D.rationalUnitaryAffinePointsEquiv (CommAlgCat.of ℚ (Adeles ℚ)) u).2).symm

/-- The component at `v` of the image of a point of `G₀(𝔸_ℚ)` is the image of its component. -/
theorem atPlace_map_unitaryDivisionInclusion (v : Place ℚ) (u : AdelicGroupPoints ℚ G₀) :
    atPlace ℚ GQ v (jA u) =
      (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
        (atPlace ℚ G₀ v u) :=
  atPlace_map (F := ℚ) (G := G₀) (unitaryDivisionInclusion D) v u

end Inclusion

section Correspondence

/-- **The adelic centralizer correspondence.** Let `a ∈ Aˣ` be unitary and regular,
`y ∈ G_ℚ(𝔸_ℚ)` with `y θ(y) = 1 ⊗ a`, and `y' ∈ G₀(𝔸_ℚ)` whose image in `G_ℚ(𝔸_ℚ)` is
`g⁻¹ (1 ⊗ a) g`. Conjugation by `g` identifies the twisted centralizer of `y` in `G_ℚ(𝔸_ℚ)`
with the centralizer of `y'` in `G₀(𝔸_ℚ)`, as topological groups. -/
def adelicFibreCentralizerEquiv {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) {y : AdelicGroupPoints ℚ GQ}
    (hy : y * divisionRationalAdelicTwist D y = divisionRationalAdelicPoint D a)
    {y' : AdelicGroupPoints ℚ G₀} {g : AdelicGroupPoints ℚ GQ}
    (hy' : jA y' = g⁻¹ * divisionRationalAdelicPoint D a * g) :
    twistedCentralizer (divisionRationalAdelicTwist D) y ≃ₜ*
      twistedCentralizer (MonoidHom.id (AdelicGroupPoints ℚ G₀)) y' :=
  fibreCentralizerConjEquiv (j := (jA).toMonoidHom)
    (divisionRationalAdelicTwist_twist D)
    (divisionRationalAdelicTwist_adelicPoint D ha)
    (commute_of_commute_divisionRationalAdelicPoint D hreg) hy
    (isClosedEmbedding_map ℚ G₀ GQ (unitaryDivisionInclusion D)).isEmbedding
    (exists_map_unitaryDivisionInclusion_eq_of_twist D)
    (divisionRationalAdelicTwist_map_unitaryDivisionInclusion D) hy'

/-- The image in `G_ℚ(𝔸_ℚ)` of the correspondent of `c` is `g⁻¹ c g`. -/
theorem adelicFibreCentralizerEquiv_apply {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) {y : AdelicGroupPoints ℚ GQ}
    (hy : y * divisionRationalAdelicTwist D y = divisionRationalAdelicPoint D a)
    {y' : AdelicGroupPoints ℚ G₀} {g : AdelicGroupPoints ℚ GQ}
    (hy' : jA y' = g⁻¹ * divisionRationalAdelicPoint D a * g)
    (c : twistedCentralizer (divisionRationalAdelicTwist D) y) :
    jA (adelicFibreCentralizerEquiv D ha hreg hy hy' c : AdelicGroupPoints ℚ G₀) =
      g⁻¹ * (c : AdelicGroupPoints ℚ GQ) * g :=
  fibreCentralizerConjEquiv_apply _ _ _ _ _ _ _ _ c

/-- The component at `v` of a point on the twisted norm fibre of `1 ⊗ a` lies on the local
fibre. -/
theorem atPlace_mul_divisionRationalLocalTwist {a : Aˣ} {y : AdelicGroupPoints ℚ GQ}
    (hy : y * divisionRationalAdelicTwist D y = divisionRationalAdelicPoint D a) (v : Place ℚ) :
    atPlace ℚ GQ v y * divisionRationalLocalTwist D v (atPlace ℚ GQ v y) =
      divisionRationalLocalPoint D v a := by
  rw [← atPlace_divisionRationalAdelicTwist, ← map_mul, hy, atPlace_divisionRationalAdelicPoint]

/-- The component at `v` of `y'` has image `g_v⁻¹ (1 ⊗ a) g_v`. -/
theorem affinePointsTarget_atPlace_eq_conj {a : Aˣ} {y' : AdelicGroupPoints ℚ G₀}
    {g : AdelicGroupPoints ℚ GQ} (hy' : jA y' = g⁻¹ * divisionRationalAdelicPoint D a * g)
    (v : Place ℚ) :
    (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
        (atPlace ℚ G₀ v y') =
      (atPlace ℚ GQ v g)⁻¹ * divisionRationalLocalPoint D v a * atPlace ℚ GQ v g := by
  rw [← atPlace_map_unitaryDivisionInclusion, hy', map_mul, map_mul, map_inv,
    atPlace_divisionRationalAdelicPoint]

omit [Algebra.IsCentral F A] in
/-- The component at `v` of a point of the adelic twisted centralizer of `y` lies in the local
twisted centralizer of `y_v`. -/
theorem atPlace_mem_twistedCentralizer {y c : AdelicGroupPoints ℚ GQ}
    (hc : c ∈ twistedCentralizer (divisionRationalAdelicTwist D) y) (v : Place ℚ) :
    atPlace ℚ GQ v c ∈
      twistedCentralizer (divisionRationalLocalTwist D v) (atPlace ℚ GQ v y) := by
  have h := congrArg (atPlace ℚ GQ v) ((mem_twistedCentralizer _ _ _).mp hc)
  rw [map_mul, map_mul, map_inv, atPlace_divisionRationalAdelicTwist] at h
  exact (mem_twistedCentralizer _ _ _).mpr h

/-- **Compatibility with the local correspondences.** The component at `v` of the correspondent
of `c` is the local correspondent of the component of `c` at `v`. -/
theorem atPlace_adelicFibreCentralizerEquiv {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) {y : AdelicGroupPoints ℚ GQ}
    (hy : y * divisionRationalAdelicTwist D y = divisionRationalAdelicPoint D a)
    {y' : AdelicGroupPoints ℚ G₀} {g : AdelicGroupPoints ℚ GQ}
    (hy' : jA y' = g⁻¹ * divisionRationalAdelicPoint D a * g)
    (c : twistedCentralizer (divisionRationalAdelicTwist D) y) (v : Place ℚ) :
    atPlace ℚ G₀ v (adelicFibreCentralizerEquiv D ha hreg hy hy' c : AdelicGroupPoints ℚ G₀) =
      (placeFibreCentralizerEquiv D ha hreg v (atPlace_mul_divisionRationalLocalTwist D hy v)
        (affinePointsTarget_atPlace_eq_conj D hy' v)
        ⟨atPlace ℚ GQ v c, atPlace_mem_twistedCentralizer D c.2 v⟩ :
          PlaceGroupPoints ℚ G₀ v) := by
  apply ((G₀).isClosedEmbedding_affinePointsTarget GQ (placeCompletion ℚ v)
    (unitaryDivisionInclusion D)).injective
  rw [placeFibreCentralizerEquiv_apply, ← atPlace_map_unitaryDivisionInclusion,
    adelicFibreCentralizerEquiv_apply, map_mul, map_mul, map_inv]

end Correspondence

section GoodLevels

/-- **Good levels.** If `g_v` lies in the good level of `G_ℚ(ℚ_v)`, the local correspondent of
`c` lies in the good level of `G₀(ℚ_v)` if and only if `c` lies in the good level of
`G_ℚ(ℚ_v)`. -/
theorem placeFibreCentralizerEquiv_mem_unitaryGoodLevels_iff {a : Aˣ}
    (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a) (v : Place ℚ)
    {y : PlaceGroupPoints ℚ GQ v}
    (hy : y * divisionRationalLocalTwist D v y = divisionRationalLocalPoint D v a)
    {y' : PlaceGroupPoints ℚ G₀ v} {g : PlaceGroupPoints ℚ GQ v}
    (hy' : (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v) y' =
      g⁻¹ * divisionRationalLocalPoint D v a * g)
    (hg : g ∈ divisionGoodLevels D v)
    (c : twistedCentralizer (divisionRationalLocalTwist D v) y) :
    (placeFibreCentralizerEquiv D ha hreg v hy hy' c : PlaceGroupPoints ℚ G₀ v) ∈
        unitaryGoodLevels D v ↔
      (c : PlaceGroupPoints ℚ GQ v) ∈ divisionGoodLevels D v := by
  rw [mem_unitaryGoodLevels, placeFibreCentralizerEquiv_apply]
  constructor
  · intro h
    have h' := mul_mem (mul_mem hg h) (inv_mem hg)
    rwa [show g * (g⁻¹ * (c : PlaceGroupPoints ℚ GQ v) * g) * g⁻¹ = c by group] at h'
  · intro h
    exact mul_mem (mul_mem (inv_mem hg) h) hg

end GoodLevels

end Langlands.Shimura.HarrisClozel
