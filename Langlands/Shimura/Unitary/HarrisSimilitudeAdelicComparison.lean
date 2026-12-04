import Langlands.Shimura.Unitary.SimilitudePointTopology
import Langlands.Shimura.Unitary.RealSplitting
import Langlands.Shimura.Unitary.HarrisArchimedeanPair
import Langlands.Shimura.Coefficients.Algebraic
import Langlands.Global.AdelicGroupProduct
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # The real and finite factors of the Harris similitude scheme -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open scoped Classical TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.Shimura

/-- An `F`-algebra `A` with `ℚ`-algebra structures on `F` and `A` is a scalar tower over `ℚ`,
since a ring hom out of `ℚ` is unique. -/
theorem isScalarTower_rat (F A : Type) [Field F] [Algebra ℚ F] [Ring A]
    [Algebra ℚ A] [Algebra F A] : IsScalarTower ℚ F A :=
  IsScalarTower.of_algebraMap_eq fun q => DFunLike.congr_fun
    (Subsingleton.elim (algebraMap ℚ A) ((algebraMap F A).comp (algebraMap ℚ F))) q

private def rationalInfiniteAdeleEquiv : InfiniteAdeleRing ℚ ≃ₐ[ℚ] ℝ :=
  ((RingEquiv.piUnique fun v : InfinitePlace ℚ => v.Completion).trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)).toRatAlgEquiv

private theorem continuous_rationalInfiniteAdeleEquiv : Continuous rationalInfiniteAdeleEquiv :=
  (InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).continuous.comp
    (Homeomorph.piUnique fun v : InfinitePlace ℚ => v.Completion).continuous

private theorem continuous_rationalInfiniteAdeleEquiv_symm :
    Continuous rationalInfiniteAdeleEquiv.symm :=
  (Homeomorph.piUnique fun v : InfinitePlace ℚ => v.Completion).symm.continuous.comp
    (InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).symm.continuous

namespace HarrisSignatureCharts

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {s : SecondKindInvolution E F A} {n : ℕ} {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts s n Φ) [Module.Finite ℚ A]

local notation "σ" => s.rationalInvolution
local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)

/-- The actual matrix charts identify the real group with the real scalar-extension points,
with the matrix and module topologies on the respective algebras. -/
def realSimilitudesHomeomorph : (σ).Points ℝ ≃ₜ* Gℝ := by
  letI : Module.Finite E A := Module.Finite.of_restrictScalars_finite ℚ E A
  letI : Fintype (E →+* ℝ) := Fintype.ofFinite _
  letI : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ (ℝ ⊗[ℚ] A)
  letI : ContinuousAdd (ℝ ⊗[ℚ] A) := IsModuleTopology.toContinuousAdd ℝ _
  letI : IsModuleTopology ℝ M := isModuleTopologyOfFiniteDimensional
  let b := Module.finBasis E A
  let e := C.realMatrixEquiv b
  have hf : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hb : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  refine ⟨C.realSimilitudesEquiv b, ?_, ?_⟩
  · apply Continuous.subtype_mk
    exact ((hf.units_map e.toMonoidHom).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  · apply Continuous.subtype_mk
    exact ((hb.units_map e.symm.toMonoidHom).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)

/-- The continuous real comparison carries the diagonal points to the action of the charts. -/
theorem realSimilitudesHomeomorph_diagonal (g : (σ).similitudes) :
    C.realSimilitudesHomeomorph ((σ).diagonalPoints ℝ g) = C.rationalMap g := by
  let : Module.Finite E A := Module.Finite.of_restrictScalars_finite ℚ E A
  exact DFunLike.congr_fun (C.realSimilitudesEquiv_diagonal (Module.finBasis E A)) g

end HarrisSignatureCharts

namespace CentralSimpleUnitaryData

open Global

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) [Module.Finite ℚ A]

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution

local instance realPointTopology : TopologicalSpace ((G).affinePoints (CommAlgCat.of ℚ ℝ)) :=
  (G).affinePointsTopologicalSpace (CommAlgCat.of ℚ ℝ)

private def realCoefficientHomeomorph : InfiniteAdelicGroupPoints ℚ G ≃ₜ*
    (G).affinePoints (CommAlgCat.of ℚ ℝ) := by
  let e := rationalInfiniteAdeleEquiv
  let f := CommAlgCat.ofHom e.toAlgHom
  let g := CommAlgCat.ofHom e.symm.toAlgHom
  have hfg : f ≫ g = 𝟙 _ := by ext a; exact e.symm_apply_apply a
  have hgf : g ≫ f = 𝟙 _ := by ext a; exact e.apply_symm_apply a
  refine ⟨{ toFun := (G).affinePointMap f
            invFun := (G).affinePointMap g
            left_inv := fun a => by
              change ((G).affinePointMap g).comp ((G).affinePointMap f) a = a
              rw [← (G).affinePointMap_comp, hfg, (G).affinePointMap_id]
              rfl
            right_inv := fun a => by
              change ((G).affinePointMap f).comp ((G).affinePointMap g) a = a
              rw [← (G).affinePointMap_comp, hgf, (G).affinePointMap_id]
              rfl
            map_mul' := ((G).affinePointMap f).map_mul },
    (G).continuous_affinePointMap f continuous_rationalInfiniteAdeleEquiv,
    (G).continuous_affinePointMap g continuous_rationalInfiniteAdeleEquiv_symm⟩

private def infiniteHomeomorph : InfiniteAdelicGroupPoints ℚ G ≃ₜ* Gℝ :=
  (realCoefficientHomeomorph D).trans
    ((AlgebraInvolution.SchemeModel.affinePointsHomeomorph D.rationalBasis σ).trans
      C.realSimilitudesHomeomorph)

/-- The finite-adelic scheme points are the finite-adelic similitudes. -/
def finiteHomeomorph : FiniteAdelicGroupPoints ℚ G ≃ₜ* Gf :=
  AlgebraInvolution.SchemeModel.affinePointsHomeomorph D.rationalBasis σ

/-- The full adelic scheme points identify with the actual real chart group and finite
similitudes. -/
def harrisAdelicHomeomorph : AdelicGroupPoints ℚ G ≃ₜ* (Gℝ × Gf) := by
  let h := AdelicGroupPoints.split ℚ G
  let e := infiniteHomeomorph D C
  let f := finiteHomeomorph D
  exact ⟨h.toMulEquiv.trans (e.toMulEquiv.prodCongr f.toMulEquiv),
    (e.continuous.prodMap f.continuous).comp h.continuous,
    h.symm.continuous.comp (e.symm.continuous.prodMap f.symm.continuous)⟩

/-- The rational-point equivalence gives the scheme point of an original rational similitude. -/
def harrisRationalPointEquiv : (σ).similitudes ≃* RationalGroupPoints ℚ G :=
  ((σ).similitudesEquiv ((σ).baseChange ℚ) (Algebra.TensorProduct.lid ℚ A).symm
    (fun a => by simp)).trans (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℚ)).symm

omit [Module.Finite ℚ A] in
private theorem rationalAffinePointsEquiv_harrisRationalPointEquiv (γ : (σ).similitudes) :
    D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℚ) (D.harrisRationalPointEquiv γ) =
      (σ).diagonalPoints ℚ γ := by
  rw [harrisRationalPointEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  exact Subtype.ext (Prod.ext (Units.ext (by simp; rfl)) (Units.ext rfl))

omit [Module.Finite ℚ A] in
private theorem rationalAffinePointsEquiv_rational (γ : (σ).similitudes) (S : Type)
    [CommRing S] [Algebra ℚ S] :
    D.rationalAffinePointsEquiv (CommAlgCat.of ℚ S)
      ((G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId ℚ S)) (D.harrisRationalPointEquiv γ)) =
      (σ).diagonalPoints S γ := by
  rw [GroupScheme.affinePointMap_apply, D.rationalAffinePointsEquiv_naturality,
    rationalAffinePointsEquiv_harrisRationalPointEquiv]
  exact (σ).pointsMap_diagonalPoints (Algebra.ofId ℚ S) γ

private theorem rationalCoefficientHom_unique (S : CommAlgCat ℚ)
    (f g : CommAlgCat.of ℚ ℚ ⟶ S) : f = g :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => (f.hom.commutes x).trans (g.hom.commutes x).symm)

/-- The adelic comparison sends the principal point of a rational similitude to its image under
the archimedean chart map and the finite-adelic diagonal map. -/
theorem harrisAdelicHomeomorph_rational (γ : (σ).similitudes) :
    D.harrisAdelicHomeomorph C (AdelicGroupPoints.rational ℚ G (D.harrisRationalPointEquiv γ)) =
      (C.rationalMap γ, (σ).finiteAdelicDiagonal γ) := by
  let x := D.harrisRationalPointEquiv γ
  let z := AdelicGroupPoints.rational ℚ G x
  let a := CommAlgCat.ofHom (Algebra.ofId ℚ (AdeleRing (𝓞 ℚ) ℚ))
  apply Prod.ext
  · change C.realSimilitudesHomeomorph (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℝ)
        ((G).affinePointMap (CommAlgCat.ofHom rationalInfiniteAdeleEquiv.toAlgHom)
          (AdelicGroupPoints.infinite ℚ G z))) = _
    rw [← C.realSimilitudesHomeomorph_diagonal]
    apply congrArg C.realSimilitudesHomeomorph
    rw [← rationalAffinePointsEquiv_rational D γ ℝ]
    apply congrArg (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℝ))
    let b := CommAlgCat.ofHom (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeles ℚ))
    let c := CommAlgCat.ofHom rationalInfiniteAdeleEquiv.toAlgHom
    change (((G).affinePointMap c).comp (((G).affinePointMap b).comp ((G).affinePointMap a))) x = _
    rw [← (G).affinePointMap_comp, ← (G).affinePointMap_comp]
    rw [rationalCoefficientHom_unique _ ((a ≫ b) ≫ c) (CommAlgCat.ofHom (Algebra.ofId ℚ ℝ))]
  · change D.rationalAffinePointsEquiv (CommAlgCat.of ℚ (FiniteAdeles ℚ))
        (AdelicGroupPoints.finite ℚ G z) = (σ).diagonalPoints (FiniteAdeles ℚ) γ
    refine Eq.trans ?_ (rationalAffinePointsEquiv_rational D γ (FiniteAdeles ℚ))
    apply congrArg (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ (FiniteAdeles ℚ)))
    let b := CommAlgCat.ofHom (AlgHom.snd ℚ (InfiniteAdeleRing ℚ) (FiniteAdeles ℚ))
    change (((G).affinePointMap b).comp ((G).affinePointMap a)) x = _
    rw [← (G).affinePointMap_comp]
    rw [rationalCoefficientHom_unique _ (a ≫ b)
      (CommAlgCat.ofHom (Algebra.ofId ℚ (FiniteAdeles ℚ)))]

/-- The finite coordinate of the comparison is evaluation at the finite-adelic factor. -/
theorem harrisAdelicHomeomorph_snd (z : AdelicGroupPoints ℚ G) :
    (D.harrisAdelicHomeomorph C z).2 = finiteHomeomorph D (AdelicGroupPoints.finite ℚ G z) := rfl

end CentralSimpleUnitaryData
end Langlands.Shimura
