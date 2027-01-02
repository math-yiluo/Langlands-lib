import Langlands.Endoscopy.Weighted.CurveOrdinaryMatching
import Langlands.Endoscopy.Weighted.ExceptionalOrbitPlaces
import Langlands.Endoscopy.Weighted.RationalOrbitMass

/-! # Finite matching and degree hits on the curve -/

noncomputable section
universe u t w r s
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.Endoscopy.Weighted.CurveFrame.OrbitCoordinates
open LangSubgroup LangSubgroup.IndexedOrbits LangSubgroup.OrbitFamily.GeometricQuotient
open FrameDiagram GroupScheme.GaloisPoint
attribute [local instance] UnframedPicardRepresentation.smooth
variable {k : Type u} [Field k] [Finite k] {X : Over (Spec (.of k))}
  [SmoothOfRelativeDimension 1 X.hom] {δ : ∀ x : Places X, Coordinate X x.val}
  {n : Places X → ℕ} {B : ∀ x, BranchChoice X x (n x)} {H : CommGroupScheme X.left}
  {G : Places X → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
  {J : Places X → Type u} [∀ i, CommGroup (J i)] {I : Places X → Type t}
  {Y : Places X → Type w} [∀ i, AddCommGroup (Y i)]
  {O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i)} (T : OrbitCoordinates X δ B H O)
  [IsSeparated X.hom] [IsIntegral (geom X)] [NoetherianSpace (geom X)]
  [IsAffineHom H.X.hom] [Smooth H.X.hom]

private local instance smoothOverClosure : Smooth (familyGroup X H.toGrp (GeometricPicard.test k)).X.hom :=
  DynamicBaseSmoothConnected.smooth_baseChange (family X (GeometricPicard.test k)).hom

variable [GeometricallyConnected H.X.hom]
  (Q : UnframedPicardRepresentation X H)
  (ht : IsTorus ((baseChange (generic X).hom).obj (familyGroup X H.toGrp (GeometricPicard.test k))))
  (Z : ExceptionalSet (fun x => (O x).cycle (n x)))
local notation "O₀" => fun x => IndexedOrbits.cycle (O x) (n x)
local notation "R₀" => IndexedOrbits.family O₀
local notation "φ₀" => IndexedOrbits.frobenius O₀

/-- Finite tuples whose total ordinary component equals the obstruction of `j`. -/
abbrev Matches (j : (R₀).center) :=
  {c : ∀ x : Z.places, I x.val //
    (∑ x : Z.places, T.contribution Q ht x.val ((O x.val).value (c x))) =
      Additive.ofMul ((T.presentation Q ht).obstruction j)}

variable (N : Subgroup (IndexedOrbits.family (fun x => (O x).cycle (n x))).center)
  (hn : principal X δ T.coordinates ≤ N)
  (hf : N ⊔ (MonoidHom.id (IndexedOrbits.family (fun x => (O x).cycle (n x))).center /
    T.coordinates.action (frobChange X δ)).ker = ⊤)
  (j : (IndexedOrbits.family (fun x => (O x).cycle (n x))).center)
local notation "A₀" => centralizer X δ T.coordinates N hn hf

/-- Recover the matching tuple by extending through the identity cells. -/
def restrictIndex : (R₀).Index A₀ (φ₀ j)⁻¹ ≃ T.Matches Q ht Z j :=
  (T.indexEquiv Q ht N hn hf j).trans
    (Z.fibre (T.contribution Q ht) (Additive.ofMul ((T.presentation Q ht).obstruction j)))

theorem restrictIndex_apply (c : (R₀).Index A₀ (φ₀ j)⁻¹) (x : Z.places) :
    (T.restrictIndex Q ht Z N hn hf j c).val x = c.val.val x.val := rfl

/-- Degree cuts for the centralizer with degree kernel `N`. -/
abbrev Cut (Λ : Type r) := (R₀).DegreeCut A₀ Λ

variable {Λ : Type r} (D : T.Cut N hn hf Λ)

/-- Test degrees on the unique extension of the exceptional coordinates. -/
abbrev Degrees (c : T.Matches Q ht Z j) := ↥(D.hits (Z.restrict.symm c.val))

def degreeEquiv (c : (R₀).Index A₀ (φ₀ j)⁻¹) :
    ↥(D.hits c.val) ≃ T.Degrees Q ht Z N hn hf j D (T.restrictIndex Q ht Z N hn hf j c) := by
  change ↥(D.hits c.val) ≃ ↥(D.hits (Z.restrict.symm (Z.restrict c.val)))
  exact Equiv.subtypeEquivRight fun d => by rw [Equiv.symm_apply_apply]

/-- Matching and truncation can both be indexed over the finite set of places. -/
def restrictDegrees : (D.truncation (φ₀ j)⁻¹).Index ≃
    Σ c : T.Matches Q ht Z j, T.Degrees Q ht Z N hn hf j D c :=
  Equiv.sigmaCongr (T.restrictIndex Q ht Z N hn hf j) (T.degreeEquiv Q ht Z N hn hf j D)

variable (L : ∀ i, I i → Type s)

/-- Keep the local labels over each finite tuple and each accepted degree. -/
def restrictHits : D.LabelledHits (φ₀ j)⁻¹ Z.places L ≃
    Σ c : T.Matches Q ht Z j, T.Degrees Q ht Z N hn hf j D c ×
      (∀ i : Z.places, L i.val (c.val i)) := by
  refine (Equiv.sigmaAssoc (fun (c : (R₀).Index A₀ (φ₀ j)⁻¹) (_ : ↥(D.hits c.val)) =>
    ∀ i : Z.places, L i.val (c.val.val i.val))).trans ?_
  refine Equiv.sigmaCongr (T.restrictIndex Q ht Z N hn hf j) fun c => ?_
  exact (Equiv.sigmaEquivProd _ _).trans
    (Equiv.prodCongr (T.degreeEquiv Q ht Z N hn hf j D c) (Equiv.refl _))

variable [∀ i, Finite (I i)] [∀ c, Finite (T.Degrees Q ht Z N hn hf j D c)]

include Z Q ht in
theorem finite_truncation : Finite (D.truncation (φ₀ j)⁻¹).Index :=
  Finite.of_equiv _ (T.restrictDegrees Q ht Z N hn hf j D).symm

/-- Each matching tuple contributes its number of degrees times the
product of its local label counts. -/
theorem card_hits [∀ i b, Finite (L i b)] :
    Nat.card (D.LabelledHits (φ₀ j)⁻¹ Z.places L) =
      ∑ᶠ c : T.Matches Q ht Z j, Nat.card (T.Degrees Q ht Z N hn hf j D c) *
        ∏ i : Z.places, Nat.card (L i.val (c.val i)) := by
  let := Fintype.ofFinite (T.Matches Q ht Z j)
  rw [Nat.card_congr (T.restrictHits Q ht Z N hn hf j D L), Nat.card_sigma,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun c _ => by rw [Nat.card_prod, Nat.card_pi]

end Langlands.Endoscopy.Weighted.CurveFrame.OrbitCoordinates
