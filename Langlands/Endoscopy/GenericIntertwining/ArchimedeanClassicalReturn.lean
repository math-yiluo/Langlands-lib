import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalProof
import Langlands.LocalFactor.NonabelianRankOneScaling

/-! # Returning weights and reduced roots at the reciprocity lift of minus one -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open VirtualRepresentation LiftScalar ClassicalTits ClassicalWeight ClassicalFold
open ClassicalPinned ArchimedeanLift
open scoped Classical

namespace ArchimedeanClassical

variable {k : Kind} {n : ℕ} {L M N : Levi k n} {a b : Signed n}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}
  {A R : Path (Lattice n)} {G : Type} [Group G] [TopologicalSpace G]
  {w : G} {η : G →ₜ* ℂˣ}

/-- Evaluate the determinants on the returning weights and divide by the
two lambda factors attached to each returning reduced root. -/
def Parameter.returnValue (J : Parameter w η L P) (R : Path (Lattice n))
    (lam : Lattice n → ℂˣ) : ℂˣ :=
  (∏ z ∈ R.returning, (lam z)⁻¹ * (lam (-z))⁻¹) *
    ∏ β ∈ P.returning, (J.V β).val.determinantCharacter w

private theorem det_character (w : G) (χ : G →ₜ* ℂˣ) :
    (detAt w (ExactGrothendieckGroup.characterClass χ)).toMul = χ w := by
  change ExactGrothendieckGroup.determinantCharacter (fun V : FiniteRepresentation.{0,0,0} ℂ G =>
    V.IsContinuous) (ExactGrothendieckGroup.characterClass χ) w = _
  rw [ExactGrothendieckGroup.determinantCharacter_characterClass]
  rfl

private theorem split_det (J : Parameter w η L P)
    (hP : ClassicalWeight.Realizes L M N a b P x c) :
    (∏ β ∈ P.returning, (J.V β).val.determinantCharacter w) =
      (J.torus x.val).toMul * (detAt w (∑ β ∈ P.returning, ofRep (J.pinned β))).toMul := by
  have hw : (∑ β ∈ P.returning, (c β).val) = x.val := by
    rw [hP.defect_eq]
    refine (Finset.sum_congr rfl hP.weight).trans ?_
    refine Finset.sum_fiberwise_of_maps_to (g := restrict L) ?_ (fun α => α)
    intro α hα
    rw [← hP.image]
    exact Finset.mem_image_of_mem _ hα
  rw [← hw, map_sum J.torus, toMul_sum, map_sum (detAt w), toMul_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β hβ => ?_
  rw [detAt_ofRep, hP.weight β hβ, hP.full β hβ]
  apply Units.ext
  rw [Units.val_mul]
  exact leviDeterminant _ _ _ _ (J.levi β hβ)

theorem Parameter.returnValue_eq (J : Parameter w η L P) (hη : η ^ 2 = 1)
    (hL : L.Standard) (hf : Form L)
    (hP : ClassicalWeight.Realizes L M N a b P x c) (hR : ClassicalFold.Realizes L M N a b A R)
    (lam : Lattice n → ℂˣ)
    (hl : ∀ z ∈ R.returning, shape L (-z) = shape L z →
      lam z * lam (-z) = (detAt w ((shape L z).pinned η)).toMul) :
    J.returnValue R lam = (J.torus x.val).toMul := by
  obtain ⟨piece, hrow, hcol, heven⟩ := classicalPinned η hη L M N hL hf a b P x c A R hP hR
    (fun β => (J.pinned β).val) (fun β => (J.pinned β).property) J.basis
  have he : (∑ β ∈ P.returning, ofRep (J.pinned β)) =
      ∑ z ∈ R.returning, (shape L z).pinned η := by
    calc
      _ = ∑ β ∈ P.returning, ∑ z ∈ R.returning, piece β z := Finset.sum_congr rfl hrow
      _ = ∑ z ∈ R.returning, ∑ β ∈ P.returning, piece β z := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun z hz => (hcol z hz).symm
  have hp : (∏ z ∈ R.returning, (lam z)⁻¹ * (lam (-z))⁻¹) =
      (detAt w (∑ z ∈ R.returning, (shape L z).pinned η)).toMul⁻¹ := by
    rw [map_sum, toMul_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun z hz => ?_
    rw [← hl z hz (heven z hz), mul_inv]
  rw [returnValue, split_det J hP, he, hp, mul_left_comm, inv_mul_cancel, mul_one]

/-- The Langlands factor on a real reduced root, including the unitary case. -/
def realLambda (L : Levi k n) (t : ℝˣ) (r : NNReal) (hr : 0 < r) (z : Lattice n) : ℂˣ :=
  ((realRoot (shape L z)).rank t r hr).factor

theorem Parameter.complex_returnValue_eq
    (J : Parameter (-1 : ComplexWeil) 1 L P) (hL : L.Standard)
    (hs : ∀ α, L.galois.act α = α)
    (hP : ClassicalWeight.Realizes L M N a b P x c) (hR : ClassicalFold.Realizes L M N a b A R) :
    J.returnValue R (fun _ => 1) = (J.torus x.val).toMul := by
  refine J.returnValue_eq (by ext g; simp [pow_two]) hL (.inl hs) hP hR _ ?_
  intro z _ _
  cases shape L z <;> simp only [Shape.pinned, map_add, toMul_add, det_character] <;> simp

theorem Parameter.real_returnValue_eq
    (J : Parameter RealWeil.j component L P) (hL : L.Standard) (hf : Form L)
    (hP : ClassicalWeight.Realizes L M N a b P x c) (hR : ClassicalFold.Realizes L M N a b A R)
    (t : ℝˣ) (r : NNReal) (hr : 0 < r) :
    J.returnValue R (realLambda L t r hr) = (J.torus x.val).toMul := by
  have hη : component ^ 2 = 1 := by
    ext g
    have h : component g = if g.parity then -1 else 1 := rfl
    simp [pow_two, h]
    split <;> simp
  refine J.returnValue_eq hη hL hf hP hR _ ?_
  intro z _ hz
  have hj : component RealWeil.j = -1 := rfl
  rw [realLambda, realLambda, hz, ← sq]
  cases shape L z <;>
    simp only [realRoot, RealRoot.rank, RankOne.factor, Shape.pinned, map_add, toMul_add,
      det_character, hj, complexRealLambda_sq] <;> simp

end ArchimedeanClassical
end Langlands.Endoscopy.GenericIntertwining
