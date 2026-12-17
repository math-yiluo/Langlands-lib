import Langlands.Ngo.Hitchin.MonicRoot
import Langlands.Ngo.Hitchin.SpectralCover
import Langlands.Ngo.Hitchin.LineTwistProperty

/-! # The finite flat spectral cover and its rank -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Hitchin.Spectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {B Y T : Scheme.{u}} {n : ℕ}

/-- Global functions on the space of coefficients, in their natural order. -/
def coordinates (Y : Scheme.{u}) (n : ℕ) : Fin n → Γ((space Y n).left, ⊤) :=
  fun i => AffineSpace.coord Y (ULift.up i)

private lemma eval₂_polynomial {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Fin n → R) (t : S) :
    (polynomial n a).eval₂ f t = (polynomial n (f ∘ a)).eval t := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih =>
    rw [eval_succ, polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, ih]
    simp only [map_mul, map_pow, map_neg, map_one, Function.comp_apply]
    rfl

private lemma tuple_forgetRoot (x : T ⟶ (space Y (n+1)).left) :
    (x ≫ (forgetRoot Y n).left).appTop.hom ∘ coordinates Y (n+1) =
      coefficients (x.appTop.hom ∘ coordinates Y (n+1)) :=
  points_forgetRoot (Over.homMk x rfl :
    Over.mk (x ≫ (space Y (n+1)).hom) ⟶ space Y (n+1))

/-- The universal polynomial on the target of the incidence map. -/
def universalPolynomial (Y : Scheme.{u}) (n : ℕ) := polynomial (n+1) (coordinates Y (n+1))

/-- The last coordinate on the source represents a root of the universal polynomial. -/
theorem forgetRoot_presentation (Y : Scheme.{u}) (n : ℕ) :
    RootPresentation (forgetRoot Y n).left (universalPolynomial Y n) (root (coordinates Y (n+1))) where
  equation := by
    rw [universalPolynomial, eval₂_polynomial]
    have eq : (forgetRoot Y n).left.appTop.hom ∘ coordinates Y (n+1) =
        coefficients (coordinates Y (n+1)) := by
      have h := tuple_forgetRoot (Y := Y) (n := n) (𝟙 _)
      simpa [Function.comp_def] using h
    rw [eq]
    exact eval_coefficients _
  hom_ext {T} x y h e := by
    have c := (tuple_forgetRoot x).symm.trans ((congrArg
      (fun z : T ⟶ (space Y (n+1)).left => z.appTop.hom ∘ coordinates Y (n+1)) h).trans
        (tuple_forgetRoot y))
    have t : root (x.appTop.hom ∘ coordinates Y (n+1)) =
        root (y.appTop.hom ∘ coordinates Y (n+1)) := e
    have v := congrArg₂ insertRoot c t
    rw [insert_coefficients, insert_coefficients] at v
    apply AffineSpace.hom_ext
    · change x ≫ (space Y (n+1)).hom = y ≫ (space Y (n+1)).hom
      calc
        _ = (x ≫ (forgetRoot Y n).left) ≫ (space Y (n+1)).hom := by rw [Category.assoc, Over.w]
        _ = _ := by rw [h, Category.assoc, Over.w]
    · rintro ⟨i⟩
      exact congrFun v i
  lift {T} g t h := by
    rw [universalPolynomial, eval₂_polynomial] at h
    let Z := Over.mk (g ≫ (space Y (n+1)).hom)
    let b : Z ⟶ space Y (n+1) := Over.homMk g rfl
    let x := (points Z (n+1)).symm (insertRoot (points Z (n+1) b) t)
    have hx : points Z (n+1) x = insertRoot (points Z (n+1) b) t :=
      (points Z (n+1)).apply_symm_apply _
    have he : (polynomial (n+1) (points Z (n+1) b)).eval t = 0 := h
    have hx' : x ≫ forgetRoot Y n = b := by
      apply (points Z _).injective
      rw [points_forgetRoot, hx, coefficients_insert he]
    exact ⟨x.left, congrArg CommaMorphism.left hx', (congrArg root hx).trans (root_insert _ _)⟩

instance forgetRoot_finite (Y : Scheme.{u}) (n : ℕ) : IsFinite (forgetRoot Y n).left :=
  (forgetRoot_presentation Y n).finite (monic _)

instance forgetRoot_flat (Y : Scheme.{u}) (n : ℕ) : Flat (forgetRoot Y n).left :=
  (forgetRoot_presentation Y n).flat (monic _)

theorem forgetRoot_finrank (Y : Scheme.{u}) (n : ℕ) (y : (space Y (n+1)).left) :
    (forgetRoot Y n).left.finrank y = n + 1 := by
  let q : PrimeSpectrum Γ((space Y (n+1)).left, ⊤) := (space Y (n+1)).left.toSpecΓ y
  let := q.nontrivial
  exact ((forgetRoot_presentation Y n).finrank (monic _) y).trans (natDegree _)

instance forgetRoot_surjective (Y : Scheme.{u}) (n : ℕ) : Surjective (forgetRoot Y n).left := by
  apply (Scheme.Hom.one_le_finrank_iff_surjective _).mp
  intro y
  change 1 ≤ (forgetRoot Y n).left.finrank y
  rw [forgetRoot_finrank]
  exact Nat.succ_pos _

/-- A constant rank is unchanged by twisting an equivariant finite flat map. -/
theorem twisted_finrank {C C' : Over Y} {δ : Dilation C} {δ' : Dilation C'} {φ : C ⟶ C'}
    (h : δ.Equivariant δ' φ) (D : LineBundle Y) [IsFinite φ.left] [Flat φ.left]
    (r : ℕ) (hφ : ∀ y, φ.left.finrank y = r) (z : (twistedBundle δ' D).left) :
    (twistedMap h D).left.finrank z = r := by
  obtain ⟨Z, q, _, ⟨e⟩, y, rfl⟩ := exists_framed_neighborhood D (twistedBundle δ' D) z
  have s := IsPullback.of_hasPullback (twistedMap h D).left q.left
  have t := Dilation.Equivariant.isPullback_chart h (scalarTwist δ D) (scalarTwist δ' D) e q s
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ s y).symm.trans
    ((Scheme.Hom.finrank_of_isPullback _ _ _ _ t y).trans (hφ _))

theorem incidenceMap_finrank (D : LineBundle Y) (n : ℕ) (y : (coefficientBundle D (n+1)).left) :
    (incidenceMap D n).left.finrank y = n + 1 :=
  twisted_finrank (forgetRoot_equivariant Y n) D _ (forgetRoot_finrank Y n) y

variable (X : Over B) {S : Over B} {D : LineBundle X.left}
  (a : Parameter X (coefficientBundle D (n + 1)) S)

instance π_finite : IsFinite (π X a) :=
  MorphismProperty.of_isPullback (isPullback X a) inferInstance

instance π_flat : Flat (π X a) :=
  MorphismProperty.of_isPullback (isPullback X a) inferInstance

/-- Every spectral curve has the expected degree over the curve family. -/
theorem π_finrank (y : (family X S).left) : (π X a).finrank y = n + 1 :=
  (Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback X a) y).trans
    (incidenceMap_finrank D n _)

instance π_surjective : Surjective (π X a) :=
  MorphismProperty.of_isPullback (isPullback X a) inferInstance

end Langlands.Ngo.Hitchin.Spectral
