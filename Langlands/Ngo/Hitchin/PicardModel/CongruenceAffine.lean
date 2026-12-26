import Langlands.Ngo.Hitchin.PicardModel.CongruenceLift
import Langlands.GroupScheme.Dilatation.CongruenceAddition

/-! # A uniform congruence condition on an affine base -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme.Dilatation
open Langlands.AlgebraicGeometry.AffineClosedFactorizationLocus (coordinateIso)

namespace Langlands.Ngo.Hitchin.CongruenceLift
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

section
variable {S Z : Scheme.{u}} {T J K : Over S}

/-- Equality after restriction to the mark, tested by all diagrams over it. -/
def Agree (z : Z ⟶ S) (x y : T ⟶ K) : Prop :=
  ∀ ⦃D : Over S⦄ (g : D ⟶ T) (w : D.left ⟶ Z), w ≫ z = D.hom → g ≫ x = g ≫ y

/-- Bijectivity on all tests with image in the indicated set. -/
def BijectiveOn (V : Set S) (i : J ⟶ K) : Prop :=
  ∀ T : Over S, Set.range T.hom ⊆ V → Function.Bijective (fun p : T ⟶ J => p ≫ i)

/-- Unique lifting of points close to image points on flat affine tests. -/
def AffineLifting (z : Z ⟶ S) (i : J ⟶ K) : Prop :=
  ∀ (T : Over S) [IsAffine T.left] [Flat T.hom] (y : T ⟶ K) (e : T ⟶ J),
    Agree z y (e ≫ i) → ∃! p : T ⟶ J, p ≫ i = y
end

variable {R : Type u} [CommRing R] {r : R}
  {J K T : Over (Spec (CommRingCat.of R))} [IsAffine J.left] [IsAffine K.left]
  {i : J ⟶ K}

private theorem spec_inj {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] :
    Function.Injective (algebraSpecMap : (A →ₐ[R] B) → _) := fun _ _ h =>
  congrArg (fun f : op (CommAlgCat.of R B) ⟶ op (CommAlgCat.of R A) => f.unop.hom)
    (algSpec.fullyFaithful.map_injective h)

private theorem spec_surj {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] :
    Function.Surjective (algebraSpecMap : (A →ₐ[R] B) → _) := by
  intro x
  exact ⟨(algSpec.fullyFaithful.preimage x).unop.hom, algSpec.fullyFaithful.map_preimage x⟩

private theorem spec_comp {A : Type u} [CommRing A] [Algebra R A]
    (p : affineAlgebra J →ₐ[R] A) (i : J ⟶ K) :
    algebraSpecMap (p.comp (affineAlgebraMap i)) ≫ (coordinateIso _ K).inv =
      algebraSpecMap p ≫ (coordinateIso _ J).inv ≫ i := by
  apply (cancel_mono (coordinateIso _ K).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, Category.assoc,
    ← coordIso_naturality, Iso.inv_hom_id_assoc, algebraSpecMap_comp]

private theorem onOpen_of_bijective
    (h : BijectiveOn (PrimeSpectrum.basicOpen r).carrier i) : OnOpen r (affineAlgebraMap i) := by
  intro A _ _ hr
  have ha : Set.range (algebraSpec (R := R) A).hom ⊆ (PrimeSpectrum.basicOpen r).carrier := by
    rintro _ ⟨x, rfl⟩
    exact Ideal.notMem_of_isUnit (PrimeSpectrum.asIdeal (R := A) x) hr
  obtain ⟨hinj, hsurj⟩ := h _ ha
  constructor
  · intro p q hp
    apply spec_inj
    apply (cancel_mono (coordinateIso _ J).inv).mp
    apply hinj
    dsimp only
    rw [Category.assoc, Category.assoc, ← spec_comp, ← spec_comp]
    dsimp only at hp
    rw [hp]
  · intro y
    obtain ⟨p, hp⟩ := hsurj (algebraSpecMap y ≫ (coordinateIso _ K).inv)
    obtain ⟨q, hq⟩ := spec_surj (R := R) (A := affineAlgebra J) (B := A)
      (p ≫ (coordinateIso _ J).hom)
    refine ⟨q, ?_⟩
    dsimp only
    apply spec_inj
    apply (cancel_mono (coordinateIso _ K).inv).mp
    rw [spec_comp, hq, Category.assoc, Iso.hom_inv_id_assoc]
    exact hp

variable [IsAffine T.left]

private theorem agree_dvd {s : R} {x y : T ⟶ K}
    (h : Agree (quotientBase (Ideal.span {s})) x y) (a : affineAlgebra K) :
    algebraMap R (affineAlgebra T) s ∣ affineAlgebraMap x a - affineAlgebraMap y a := by
  let I := Ideal.span {s}
  let F := (Over.pullback (quotientBase I)).obj T
  have he := h (baseProjection (quotientBase I) T) F.hom rfl
  have he' := congrArg (fun f => (quotientTestIso I T).hom ≫ f ≫ (coordinateIso _ K).hom) he
  simp only [← Category.assoc, quotientTestIso_hom_projection] at he'
  rw [Category.assoc, Category.assoc, ← coordIso_naturality, Iso.inv_hom_id_assoc,
    Category.assoc, Category.assoc, ← coordIso_naturality, Iso.inv_hom_id_assoc,
    algebraSpecMap_comp, algebraSpecMap_comp] at he'
  have ha := DFunLike.congr_fun (spec_inj he') a
  have hb := Ideal.Quotient.eq.mp ha
  rw [show I = Ideal.span {s} from rfl, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at hb
  exact hb

private theorem scheme_unique {y : T ⟶ K}
    (h : ∃! p : affineAlgebra J →ₐ[R] affineAlgebra T,
      p.comp (affineAlgebraMap i) = affineAlgebraMap y) : ∃! p : T ⟶ J, p ≫ i = y := by
  obtain ⟨p, hp, hu⟩ := h
  refine ⟨(coordinateIso _ T).hom ≫
    algebraSpecMap (A := affineAlgebra J) (B := affineAlgebra T) p ≫
      (coordinateIso _ J).inv, ?_, ?_⟩
  · dsimp only
    rw [Category.assoc, Category.assoc, ← spec_comp, hp, ← Category.assoc,
      coordIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro q hq
    have h : affineAlgebraMap q = p := hu _ (by dsimp only; rw [← affineAlgebraMap_comp, hq])
    rw [← h, ← Category.assoc, coordIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

theorem affine_lift [IsDomain R] [Flat J.hom] [LocallyOfFiniteType J.hom]
    (hr : r ≠ 0) (hi : BijectiveOn (PrimeSpectrum.basicOpen r).carrier i) :
    ∃ n : ℕ, AffineLifting (quotientBase (Ideal.span {r ^ n})) i := by
  have := (affineAlgebra_flat_iff J).mpr inferInstance
  have := (affineAlgebra_finiteType_iff J).mpr inferInstance
  obtain ⟨n, hn⟩ := lift (A := affineAlgebra K) (B := affineAlgebra J)
    hr (onOpen_of_bijective hi)
  refine ⟨n, ?_⟩
  intro T _ _ y e hy
  have := (affineAlgebra_flat_iff T).mpr inferInstance
  apply scheme_unique
  apply hn (affineAlgebra T) (affineAlgebraMap y) (affineAlgebraMap e)
  have he := agree_dvd hy
  rw [affineAlgebraMap_comp] at he
  exact he

end Langlands.Ngo.Hitchin.CongruenceLift
