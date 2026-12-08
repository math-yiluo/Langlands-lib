import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.LaurentBaseChange

/-! # Galois transport of the Laurent order -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme.MatrixRepresentation

set_option maxHeartbeats 350000
set_option maxRecDepth 1024

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {n : Type} [Fintype n] [DecidableEq n]

local notation "b" => algebraBaseMap k K
local notation "Gₖ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

local notation "LaurentTest" =>
  Functor.obj (Over.map (algebraBaseMap k K)) (Gm.relativeLaurent (CommRingCat.of K))

private abbrev laurentProjection
    (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gₖ) : LaurentTest ⟶ G.X :=
  baseChangePointsEquiv b G (Gm.relativeLaurent (CommRingCat.of K))
    (Gm.laurentPoint K ≫ χ.hom.hom)

private def galoisTransport
    (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gₖ) (σ : K ≃ₐ[k] K) :
    (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gₖ :=
  transportCocharacter b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G χ

private theorem laurentProjection_transport_left
    (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gₖ) (σ : K ≃ₐ[k] K) :
    (laurentProjection (galoisTransport χ σ)).left =
      (GaloisCocharacterDescent.conjugateTest k K σ).left ≫ (laurentProjection χ).left := by
  let T := Gm.relativeLaurent (CommRingCat.of K)
  let x : T ⟶ (Gm (Spec (CommRingCat.of K))).X := Gm.laurentPoint K
  change (x.left ≫ (galoisTransport χ σ).hom.hom.left) ≫ pullback.fst G.X.hom b =
    (GaloisCocharacterDescent.conjugateTest k K σ).left ≫
      ((x.left ≫ χ.hom.hom.left) ≫ pullback.fst G.X.hom b)
  calc
    _ = _ := transportCocharacter_points_left b (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) G χ T x
    _ = _ := by
      have h := GaloisCocharacterDescent.conjugateTest_universalPoint k K σ
      change (Gm.pointsEquiv _ ((Over.map (galoisBaseMap k K σ)).obj T)).symm
        (Gm.pointsEquiv _ T x) = GaloisCocharacterDescent.conjugateTest k K σ ≫ x at h
      rw [h]
      change (((GaloisCocharacterDescent.conjugateTest k K σ).left ≫ x.left) ≫
          χ.hom.hom.left) ≫ pullback.fst G.X.hom b = _
      exact (congrArg (fun f => f ≫ pullback.fst G.X.hom b)
        (Category.assoc (GaloisCocharacterDescent.conjugateTest k K σ).left
          x.left χ.hom.hom.left)).trans (Category.assoc _ _ _)

private def projectedOrbitCoeff
    (ρ : MatrixRepresentation G n) (v : n → k) (i : n) (d : ℤ)
    (x : LaurentTest ⟶ G.X) : K :=
  (ρ.affineAction (CommAlgCat.of (CommRingCat.of k) (LaurentPolynomial K))
    ((GaloisCocharacterDescent.laurentBaseIso k K).hom ≫ x)
    (fun j => algebraMap k (LaurentPolynomial K) (v j)) i).coeff d

private theorem projectedOrbitCoeff_conjugate
    (ρ : MatrixRepresentation G n) (v : n → k) (i : n) (d : ℤ)
    (σ : K ≃ₐ[k] K) (x : LaurentTest ⟶ G.X) :
    projectedOrbitCoeff ρ v i d
      ((descentTestIso b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ)
          (Gm.relativeLaurent (CommRingCat.of K))).hom ≫
        (Over.map b).map (GaloisCocharacterDescent.conjugateTest k K σ) ≫ x) =
      σ (projectedOrbitCoeff ρ v i d x) := by
  let c := GaloisCocharacterDescent.conjugateAlg k K σ
  let A := CommAlgCat.of (CommRingCat.of k) (LaurentPolynomial K)
  let y : Lie.AffinePoints G (LaurentPolynomial K) :=
    (GaloisCocharacterDescent.laurentBaseIso k K).hom ≫ x
  let v₀ (j : n) := algebraMap k (LaurentPolynomial K) (v j)
  have hv : (fun j => c (v₀ j)) = v₀ :=
    funext fun j => c.commutes (v j)
  have h := ρ.affineAction_naturality (CommAlgCat.ofHom c) y v₀
  change ρ.affineAction A (Lie.affineMap G c y) (fun j => c (v₀ j)) =
    (fun j => c (ρ.affineAction A y v₀ j)) at h
  rw [hv] at h
  unfold projectedOrbitCoeff
  rw [GaloisCocharacterDescent.conjugateValue]
  exact (congrArg (fun z : n → LaurentPolynomial K => (z i).coeff d) h).trans
    (LaurentGaloisDescent.coeff_conjugate k K σ _ d)

private theorem cocharacterOrbitVector_coeff_eq_projected
    (ρ : MatrixRepresentation G n) (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gₖ)
    (v : n → k) (i : n) (d : ℤ) :
    ((ρ.baseChange b).cocharacterOrbitVector χ (fun j => algebraMap k K (v j)) i).coeff d =
      projectedOrbitCoeff ρ v i d (laurentProjection χ) := by
  exact congrArg (fun z : n → LaurentPolynomial K => (z i).coeff d)
    (cocharacterOrbitVector_eq_universalValue ρ χ v)

private theorem cocharacterOrbitVector_coeff_of_projection
    (ρ : MatrixRepresentation G n) (χ χ' : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gₖ)
    (v : n → k) (σ : K ≃ₐ[k] K) (i : n) (d : ℤ)
    (hp : (laurentProjection χ').left =
      (GaloisCocharacterDescent.conjugateTest k K σ).left ≫ (laurentProjection χ).left) :
    ((ρ.baseChange b).cocharacterOrbitVector χ' (fun j => algebraMap k K (v j)) i).coeff d =
      σ (((ρ.baseChange b).cocharacterOrbitVector χ (fun j => algebraMap k K (v j)) i).coeff d) := by
  have h : laurentProjection χ' =
      (descentTestIso b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ)
          (Gm.relativeLaurent (CommRingCat.of K))).hom ≫
        (Over.map b).map (GaloisCocharacterDescent.conjugateTest k K σ) ≫
        laurentProjection χ := by
    apply Over.OverMorphism.ext
    change (laurentProjection χ').left =
      𝟙 _ ≫ (GaloisCocharacterDescent.conjugateTest k K σ).left ≫ (laurentProjection χ).left
    rw [Category.id_comp]
    exact hp
  exact (cocharacterOrbitVector_coeff_eq_projected ρ χ' v i d).trans
    ((congrArg (projectedOrbitCoeff ρ v i d) h).trans
      ((projectedOrbitCoeff_conjugate ρ v i d σ (laurentProjection χ)).trans
        (congrArg (fun z : K => σ z)
          (cocharacterOrbitVector_coeff_eq_projected ρ χ v i d).symm)))

/-- Transport a cocharacter by a coefficient automorphism. For a vector
defined over the ground field, each Laurent coefficient undergoes the
same automorphism. -/
theorem cocharacterOrbitVector_coeff_transport
    (ρ : MatrixRepresentation G n) (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gₖ)
    (v : n → k) (σ : K ≃ₐ[k] K) (i : n) (d : ℤ) :
    ((ρ.baseChange b).cocharacterOrbitVector
      (transportCocharacter b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G χ)
      (fun j => algebraMap k K (v j)) i).coeff d =
      σ (((ρ.baseChange b).cocharacterOrbitVector χ (fun j => algebraMap k K (v j)) i).coeff d) := by
  change ((ρ.baseChange b).cocharacterOrbitVector (galoisTransport χ σ)
    (fun j => algebraMap k K (v j)) i).coeff d = _
  exact cocharacterOrbitVector_coeff_of_projection ρ χ (galoisTransport χ σ) v σ i d
    (laurentProjection_transport_left χ σ)

/-- Galois transport preserves vanishing below any integer Laurent exponent
for an orbit vector defined over the ground field. -/
theorem cocharacterOrbitVector_order_iff_galoisTransport
    (ρ : MatrixRepresentation G n) (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gₖ)
    (v : n → k) (σ : K ≃ₐ[k] K) (m : ℤ) :
    (∀ i d, d < m →
      ((ρ.baseChange b).cocharacterOrbitVector
        (transportCocharacter b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G χ)
        (fun j => algebraMap k K (v j)) i).coeff d = 0) ↔
    (∀ i d, d < m →
      ((ρ.baseChange b).cocharacterOrbitVector χ (fun j => algebraMap k K (v j)) i).coeff d =
        0) := by
  simp only [cocharacterOrbitVector_coeff_transport, map_eq_zero_iff σ σ.injective]

end Langlands.GroupScheme.MatrixRepresentation
