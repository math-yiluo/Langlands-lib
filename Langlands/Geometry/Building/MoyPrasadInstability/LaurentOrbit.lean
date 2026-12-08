import Langlands.GroupScheme.MatrixRepresentation.SchemeAction
import Langlands.GroupScheme.SchemeActionOrbit
import Langlands.GroupScheme.AffineGmAttractingScheme
import Langlands.GroupScheme.Dynamic.Representability

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped Matrix

namespace Langlands.GroupScheme
namespace MatrixRepresentation

universe u

private theorem mem_closure_orbit_of_dense_curve
    {S : Scheme.{u}} {G : GroupScheme S} {X A U : Over S}
    (a : SchemeAction G X) (x : Over.mk (𝟙 S) ⟶ X)
    (j : U ⟶ A) (e : A ⟶ X) (g : U ⟶ G.X)
    (hd : DenseRange j.left) (he : j ≫ e = g ≫ a.orbitMap x) (t : A.left) :
    e.left t ∈ closure (a.orbit x) := by
  refine closure_mono ?_ (mem_closure_image e.left.continuous.continuousAt (hd t))
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  exact ⟨g.left y, by simpa only [Over.comp_left, Scheme.Hom.comp_apply] using
    (congrArg (fun m : U ⟶ X => m.left y) he).symm⟩

variable {K : Type u} [Field K]
variable {G : GroupScheme (Spec (CommRingCat.of K))} {n : Type} [Fintype n] [DecidableEq n]

local notation "K₀" => CommRingCat.of K
set_option quotPrecheck false in
local notation "Γₐ(" C ")" => (Corepresented.affineSectionsIso C).inv

private theorem affineSections_scalarMap (C : CommAlgCat.{u} K₀) (a : K) :
    Γₐ(C) (algebraMap K C a) = scalarMap ((algSpec K₀).obj (op C)) a :=
  Γₐ(C).hom.commutes a

/-- In the coordinates of an affine test algebra, the orbit morphism evaluates
by the matrix action on the scalar image of the vector. -/
private theorem orbitMap_affineCoordinates (ρ : MatrixRepresentation G n)
    (C : CommAlgCat.{u} K₀) (g : (algSpec K₀).obj (op C) ⟶ G.X) (v : n → K) :
    coefficientCoordinates (g ≫ ρ.schemeAction.orbitMap (constantCoefficientPoint v)) =
      fun i => Γₐ(C) (ρ.affineAction C g (fun j => algebraMap K C (v j)) i) := by
  rw [SchemeAction.comp_orbitMap, coefficientCoordinates_act, coefficientCoordinates_constant,
    pointMatrix_eq_affineMatrix, affineAction_apply]
  simp only [← affineSections_scalarMap C]
  funext i
  exact (Γₐ(C).hom.toRingHom.map_mulVec _ _ i).symm

open GmCoordinateAction

/-- If the Laurent orbit coordinates have strictly positive exponents, the
polynomial orbit curve passes through zero at the origin. -/
theorem zero_mem_closure_orbit_of_laurent_coefficients (ρ : MatrixRepresentation G n)
    (v : n → K) (g : (algSpec K₀).obj (op (laurentAlgebra (CommAlgCat.of K₀ K))) ⟶ G.X)
    (hcoeff : ∀ i (m : ℤ), m ≤ 0 →
      (ρ.affineAction _ g (fun i => LaurentPolynomial.C (v i)) i :
        LaurentPolynomial K).coeff m = 0) :
    (constantCoefficientPoint (R := K₀) (0 : n → K)).left (IsLocalRing.closedPoint K) ∈
      closure (ρ.schemeAction.orbit (constantCoefficientPoint v)) := by
  let C := CommAlgCat.of K₀ K
  let P := polynomialAlgebra C
  let L := laurentAlgebra C
  let w : n → LaurentPolynomial K := ρ.affineAction L g (fun i => LaurentPolynomial.C (v i))
  let p : n → Polynomial K := fun i => (w i).trunc
  let j := (algSpec K₀).map (polynomialInclusion C).op
  let e := coefficientPoint ((algSpec K₀).obj (op P)) (fun i => Γₐ(P) (p i))
  let z := constantCoefficientPoint (R := K₀) (0 : n → K)
  let s := (algSpec K₀).map (polynomialEvaluation C 0).op
  have hP (i : n) : Polynomial.toLaurent (p i) = w i :=
    AffineLine.toLaurent_trunc fun m hm => hcoeff i m hm.le
  have hzero (i : n) : (p i).eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← AffineLine.coeff_toLaurent_natCast, hP]
    exact hcoeff i 0 le_rfl
  have he : coefficientCoordinates e = fun i => Γₐ(P) (p i) :=
    coefficientCoordinates_coefficientPoint _ _
  have hcurve : j ≫ e = g ≫ ρ.schemeAction.orbitMap (constantCoefficientPoint v) := by
    apply coefficientCoordinates_injective
    rw [coefficientCoordinates_comp, orbitMap_affineCoordinates, he]
    funext i
    change (Γₐ(P) ≫ ((algΓ K₀).map j).unop) (p i) = Γₐ(L) (w i)
    rw [Corepresented.affineSectionsIso_inv_naturality, CommAlgCat.comp_apply]
    exact congrArg Γₐ(L) (hP i)
  have hzeroCurve : s ≫ e = toUnit _ ≫ z := by
    apply coefficientCoordinates_injective
    rw [coefficientCoordinates_comp, coefficientCoordinates_constant, he]
    funext i
    change (Γₐ(P) ≫ ((algΓ K₀).map s).unop) (p i) =
      scalarMap ((algSpec K₀).obj (op C)) (0 : K)
    rw [Corepresented.affineSectionsIso_inv_naturality, CommAlgCat.comp_apply,
      ← affineSections_scalarMap]
    change Γₐ(C) (Polynomial.aeval (0 : K) (p i)) = Γₐ(C) (0 : K)
    rw [← Polynomial.coeff_zero_eq_aeval_zero, Polynomial.coeff_zero_eq_eval_zero, hzero]
  have hD : IsDominant j.left := by
    change IsDominant (Spec.map
      (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial K →+* LaurentPolynomial K)))
    have : IsSchemeTheoreticallyDominant (Spec.map
        (CommRingCat.ofHom (Polynomial.toLaurent : Polynomial K →+* LaurentPolynomial K))) :=
      isSchemeTheoreticallyDominant_specMap Polynomial.toLaurent_injective
    infer_instance
  let t : ((algSpec K₀).obj (op C)).left := IsLocalRing.closedPoint K
  have hs : e.left (s.left t) = z.left (IsLocalRing.closedPoint K) := by
    have h := congrArg (fun f : (algSpec K₀).obj (op C) ⟶ _ => f.left t) hzeroCurve
    have ht : ((toUnit ((algSpec K₀).obj (op C))).left t : PrimeSpectrum K) =
        IsLocalRing.closedPoint K := @Subsingleton.elim (PrimeSpectrum K) _ _ _
    change e.left (s.left t) = z.left ((toUnit ((algSpec K₀).obj (op C))).left t) at h
    exact h.trans (congrArg (fun t : PrimeSpectrum K => z.left t) ht)
  rw [← hs]
  exact mem_closure_orbit_of_dense_curve _ _ j e g ((isDominant_iff _).1 hD) hcurve (s.left t)

end MatrixRepresentation
end Langlands.GroupScheme
