import Langlands.Endoscopy.Weighted.CurveOrbitCoordinates

/-! # Rational fixed points and ordinary matching for the curve -/

noncomputable section
universe u t w
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.Endoscopy.Weighted
open LangSubgroup LangSubgroup.IndexedOrbits LangSubgroup.OrbitFamily.GeometricQuotient

section
variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
    {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
    {Y : V → Type w} [∀ i, AddCommGroup (Y i)]
    (O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i))
    {A : FrobeniusCentralizer (family O).center} (P : (family O).LocalAction A)
    (h : ∀ i, P.F i = (O i).action.toMonoidHom)

include h in
theorem LangSubgroup.IndexedOrbits.finite_support (c : (family O).Members) :
    {i | (O i).value (c.val i) ≠ 0}.Finite := by
  have hz : ∀ᶠ i in cofinite, (O i).value (c.val i) = 0 := by
    filter_upwards [P.almost_zero ((family O).parameter c)] with i hi
    rw [← neg_eq_zero, ← readIndex_value O h]
    exact (congrArg (readIndex O h i) hi).trans (map_zero _)
  exact eventually_cofinite.mp hz
end

/-- Passage from the full fixed subgroup to the fixed subgroup of degree zero. -/
theorem FrobeniusCentralizer.fixed_comap {J W : Type u} [CommGroup J] [CommGroup W]
    (A : FrobeniusCentralizer J) (f : W →* J) (φ : J →* J)
    (he : f.range = (MonoidHom.id J / φ).ker) (h : A.frob = φ) :
    A.fixed = (A.zeroDegree.comap f).map f := by
  rw [Subgroup.map_comap_eq, he, inf_comm, FrobeniusCentralizer.fixed,
    FrobeniusCentralizer.boundary, h]

namespace CurveFrame.OrbitCoordinates
open FrameDiagram GroupScheme.GaloisPoint
attribute [local instance] UnframedPicardRepresentation.smooth
variable {k : Type u} [Field k] [Finite k] {X : Over (Spec (.of k))}
  [SmoothOfRelativeDimension 1 X.hom] {δ : ∀ x : Places X, Coordinate X x.val}
  {n : Places X → ℕ} {B : ∀ x, BranchChoice X x (n x)} {H : CommGroupScheme X.left}
  {G : Places X → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
  {J : Places X → Type u} [∀ i, CommGroup (J i)] {I : Places X → Type t}
  {Y : Places X → Type w} [∀ i, AddCommGroup (Y i)]
  {O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i)} (T : OrbitCoordinates X δ B H O)

local notation "O₀" => fun x => IndexedOrbits.cycle (O x) (n x)
local notation "R₀" => IndexedOrbits.family O₀
local notation "φ₀" => IndexedOrbits.frobenius O₀

variable [IsSeparated X.hom] [IsIntegral (geom X)] [NoetherianSpace (geom X)]
  [IsAffineHom H.X.hom] [Smooth H.X.hom]

private local instance smoothOverClosure : Smooth (familyGroup X H.toGrp (GeometricPicard.test k)).X.hom :=
  DynamicBaseSmoothConnected.smooth_baseChange (family X (GeometricPicard.test k)).hom

variable [GeometricallyConnected H.X.hom]
  (Q : UnframedPicardRepresentation X H)
  (ht : IsTorus ((baseChange (generic X).hom).obj (familyGroup X H.toGrp (GeometricPicard.test k))))

include T in
theorem finite_index_support (c : (R₀).Members) :
    {x | (O x).value (c.val x) ≠ 0}.Finite :=
  IndexedOrbits.finite_support O₀
    (localFrobenius X δ T.coordinates ⊤ le_top (by rw [top_sup_eq])
      (level_lang X δ T.coordinates)) T.localAction_eq c

/-- The ordinary sum on the original closed places. -/
def indexSum (c : (R₀).Members) : Additive (ComponentClasses k Q.group) :=
  ∑ᶠ x, T.contribution Q ht x ((O x).value (c.val x))

theorem matching_sum (c : (R₀).Members) (j : (R₀).center) :
    (R₀).parameter c / (φ₀ j)⁻¹ ∈ principal X δ T.coordinates ⊔
      (MonoidHom.id (R₀).center / φ₀).range ↔
        T.indexSum Q ht c = Additive.ofMul ((T.presentation Q ht).obstruction j) := by
  let s := T.finite_index_support c
  have hz' (x : Places X) (hx : x ∉ s.toFinset) : (O x).value (c.val x) = 0 := by
    by_contra h
    exact hx (s.mem_toFinset.mpr h)
  unfold indexSum
  rw [finsum_eq_sum_of_support_subset (s := s.toFinset)]
  · exact T.matching Q ht c s.toFinset hz' j
  · intro x hx
    by_contra he
    exact hx ((congrArg (T.contribution Q ht x) (hz' x he)).trans (map_zero _))

/-- The orbit table index at the geometric twist, expressed using the
ordinary indices with the degree kernel left arbitrary. -/
def indexEquiv (Z : Subgroup (R₀).center) (hz : principal X δ T.coordinates ≤ Z)
    (hf : Z ⊔ (MonoidHom.id (R₀).center / T.coordinates.action (frobChange X δ)).ker = ⊤)
    (j : (R₀).center) :
    (R₀).Index (centralizer X δ T.coordinates Z hz hf) (φ₀ j)⁻¹ ≃
      {c : (R₀).Members // T.indexSum Q ht c =
        Additive.ofMul ((T.presentation Q ht).obstruction j)} :=
  Equiv.subtypeEquivRight fun c => by
    have e : (MonoidHom.id (R₀).center / T.coordinates.action (frobChange X δ)).range =
        (MonoidHom.id (R₀).center / φ₀).range :=
      congrArg (fun f => (MonoidHom.id (R₀).center / f).range) T.action_eq
    exact (iff_of_eq (congrArg (fun U : Subgroup (R₀).center =>
      (R₀).parameter c / (φ₀ j)⁻¹ ∈ principal X δ T.coordinates ⊔ U) e)).trans
        (T.matching_sum Q ht c j)

end CurveFrame.OrbitCoordinates
end Langlands.Endoscopy.Weighted
