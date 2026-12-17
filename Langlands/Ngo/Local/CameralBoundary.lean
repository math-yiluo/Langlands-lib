import Langlands.Ngo.Local.CameralNaturality
import Langlands.GroupScheme.Loop.NeutralCosets
import Langlands.GroupScheme.Torus.DiagonalizableAveraging

/-! # The image of the geometric boundary in cameral coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.IdentityComponent
open scoped CategoryTheory.MonObj CategoryTheory.Obj Langlands.GroupScheme.HenselianComponents

namespace Langlands.Ngo.Local

open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Multiplicative

universe u v t r w

/-- Regard a character over the residue field as a section of its diagonalizable group. -/
def centrePoint (K : Type v) [Field K] (M : Type v) [AddCommGroup M] :
    (Multiplicative M →* Kˣ) ≃*
      rationalPoints (Diagonalizable.groupScheme (CommRingCat.of K) M).toGrp := by
  let G : GroupScheme (Spec (CommRingCat.of K)) :=
    (Diagonalizable.groupScheme (CommRingCat.of K) M).toGrp
  let i : Over.mk (𝟙 (Spec (CommRingCat.of K))) ≅
      (algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K K)) :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ Spec.map _ = 𝟙 _
      rw [Category.id_comp, ← Spec.map_id]
      rfl)
  exact (Diagonalizable.Averaging.pointsEquiv (CommRingCat.of K) M K).symm.trans
    (G.points.mapIso i.op).groupIsoToMulEquiv

/-- The boundary formula on integral sections and evaluation on constant
central sections suffice to compute both images in cocharacter coinvariants. -/
def CameralBoundaryStatement : Prop :=
  ∀ {K : Type v} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{u,v,v}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    {C : Type v} [CommRing C] [Algebra (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L)
    (b : C →ₐ[PowerSeries K] integralClosure (PowerSeries K) L),
    letI := discResidue K
    ∀ (s : integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K)
      (hb : ∀ w ∈ π.range, ∀ a, s (b (ρ w a)) = s (b a)),
    CameralCentreFormula D θ π ρ y b s hb →
    let τ := characterAction D.datum
    let O := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (PowerSeries K)
    let F := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)
    let res := FixedWeil.map ρ τ (CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
      (Algebra.ofId (PowerSeries K) (LaurentSeries K)))
    let M := (cocharacterRep D π).Coinvariants
    ∀ (f : FixedWeil.points ρ τ F →* Multiplicative M),
    (∀ p, HasCameralClass D θ π (weilGenericEval ρ τ y p) (f p)) →
    ∀ (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
      [Smooth G.X.hom] [IsAffineHom G.X.hom],
    let A := CommAlgCat.of (CommRingCat.of K) K
    let S := (baseChange (Spec.algebraMap (PowerSeries K) K)).obj G
    let red := reductionComponent K G
    ∀ (l : (loop G).obj A →* FixedWeil.points ρ τ F)
      (sec : (Multiplicative (D.X ⧸ Q D) →* Kˣ) → rationalPoints G),
    Function.Surjective (red ∘ sec) →
    (∀ χ, l (sectionLoop G (sec χ)) = weilCentre D ρ F
      ((Units.map (algebraMap K (LaurentSeries K)).toMonoidHom).comp χ)) →
    ∀ {P₀ : Type w} [Group P₀] (δ : RationalComponentQuotient S →* P₀)
      (e : P₀ ≃* Multiplicative M),
    (∀ x, e (δ (red x)) = f (l (sectionLoop G x))) →
    ∀ m, (ofAdd m ∈ δ.range.map e.toMonoidHom ↔
      ∃ χ, f (res (weilCentre D ρ O χ)) = ofAdd m) ∧
      ((∃ x, f (l (sectionLoop G x)) = ofAdd m) ↔
        ∃ χ, f (res (weilCentre D ρ O χ)) = ofAdd m)

end Langlands.Ngo.Local
