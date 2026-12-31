import Langlands.Endoscopy.Weighted.CurveCyclicLoops

/-! # Adelic orbit coordinates from the individual branch identifications -/

noncomputable section
universe u t w
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Endoscopy.Weighted.CurveFrame
open FrameDiagram CyclicTwists LangSubgroup LangSubgroup.IndexedOrbits
variable {k : Type u} [Field k] [Finite k] (X : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] (δ : ∀ x : Places X, Coordinate X x.val)
  {n : Places X → ℕ} (B : ∀ x, BranchChoice X x (n x)) (H : CommGroupScheme X.left)
  {G : Places X → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
  {J : Places X → Type u} [∀ i, CommGroup (J i)] {I : Places X → Type t}
  {Y : Places X → Type w} [∀ i, AddCommGroup (Y i)]
  (O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i))

/-- At each place identify the centralizer on one branch, compatibly with its
return map. The two integral models must agree outside finitely many places. -/
structure OrbitCoordinates where
  point : ∀ x, J x ≃* (Loop.loop (discGroup X δ x H.toGrp)).obj (B x).coeff
  frob : ∀ x a, (Loop.loop (discGroup X δ x H.toGrp)).map (B x).returnMap (point x a) =
    point x ((O x).action a)
  integral : ∀ᶠ x in cofinite, ∀ a, (O x).orbits.embed a ∈ (S x).integral ↔
    point x a ∈ Loop.integral (discGroup X δ x H.toGrp) (B x).coeff

namespace OrbitCoordinates
variable {X δ B H O} [IsAffineHom H.X.hom] (T : OrbitCoordinates X δ B H O)

local notation "H₀" => familyGroup X H.toGrp (GeometricPicard.test k)
local notation "U₀" => fun x => IndexedOrbits.cycle (O x) (n x)
local notation "R₀" => IndexedOrbits.family (fun x => IndexedOrbits.cycle (O x) (n x))

/-- Use the single branch coordinates on every factor and then descend through the chart. -/
def atPlace (x : Places X) : (Fin (n x + 1) → J x) ≃* (punct X δ x ⟶ (H₀).X) :=
  (MulEquiv.piCongrRight fun _ => T.point x).trans ((B x).chart δ H.toGrp).symm

theorem chart_atPlace (x : Places X) (a : Fin (n x+1) → J x) :
    (B x).chart δ H.toGrp (T.atPlace x a) = fun i => T.point x (a i) :=
  MulEquiv.apply_symm_apply _ _

variable [IsSeparated X.hom] [IsIntegral (geom X)] [NoetherianSpace (geom X)]

/-- The restricted orbit family has coordinates on the actual family of punctures. -/
def coordinates : (R₀).FrameCoordinates (frames X δ) H₀ where
  localEquiv := T.atPlace
  integral := by
    filter_upwards [T.integral] with x hx a
    change (∀ i, (O x).orbits.embed (a i) ∈ (S x).integral) ↔
      ∃ d : disc X δ x ⟶ (H₀).X, incl X δ x ≫ d = T.atPlace x a
    rw [← (B x).chart_integral δ H.toGrp, T.chart_atPlace]
    exact forall_congr' fun i => hx (a i)

theorem level_iff (x : Places X) (a : Fin (n x+1) → J x) :
    a ∈ T.coordinates.level x ↔ ∀ i, T.point x (a i) ∈
      Loop.integral (discGroup X δ x H.toGrp) (B x).coeff := by
  change (∃ d : disc X δ x ⟶ (H₀).X, incl X δ x ≫ d = T.atPlace x a) ↔ _
  rw [← (B x).chart_integral δ H.toGrp,T.chart_atPlace]

theorem localAction_eq (x : Places X) :
    T.coordinates.localAction (frobChange X δ) x = ((O x).cycle (n x)).action.toMonoidHom := by
  apply MonoidHom.ext
  intro a
  change (T.atPlace x).symm (Change.scalar H.toGrp ((frobChange X δ).puncture x) (T.atPlace x a)) = _
  apply (T.atPlace x).injective
  rw [MulEquiv.apply_symm_apply]
  apply ((B x).chart δ H.toGrp).injective
  rw [(B x).chart_frob δ H.toGrp,T.chart_atPlace,T.chart_atPlace]
  exact entries_rotate (n x) (e := (T.point x).toMonoidHom)
    (f := ((Loop.loop (discGroup X δ x H.toGrp)).map (B x).returnMap).hom)
    (F := (O x).action.toMonoidHom) (T.frob x) a

theorem action_eq : T.coordinates.action (frobChange X δ) = IndexedOrbits.frobenius U₀ := by
  ext1 a
  apply RestrictedProduct.ext
  intro x
  rw [T.coordinates.action_apply,T.localAction_eq]
  rfl

theorem principal_iff [Smooth (familyGroup X H.toGrp (GeometricPicard.test k)).X.hom]
    (a : (R₀).center) : a ∈ principal X δ T.coordinates ↔
    ∃ p : generic X ⟶ (H₀).X, ∀ x i, T.point x (a x i) =
      (B x).chart δ H.toGrp (branch X δ x ≫ p) i := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p,fun x i => ?_⟩
    have he := congrArg (fun z : (frames X δ).adelic H₀ => z.val x) hp
    change branch X δ x ≫ p = T.atPlace x (a x) at he
    rw [he,T.chart_atPlace]
  · rintro ⟨p,hp⟩
    refine ⟨p,Subtype.ext ?_⟩
    funext x
    change branch X δ x ≫ p = T.atPlace x (a x)
    apply ((B x).chart δ H.toGrp).injective
    rw [T.chart_atPlace]
    exact (funext (hp x)).symm

open OrbitFamily.GeometricQuotient GroupScheme.GaloisPoint
variable [Smooth H.X.hom] [GeometricallyConnected H.X.hom]
    (Q : UnframedPicardRepresentation X H)
    (ht : IsTorus ((baseChange (generic X).hom).obj
      (familyGroup X H.toGrp (GeometricPicard.test k))))

attribute [local instance] UnframedPicardRepresentation.smooth

private local instance geomSmooth : Smooth (familyGroup X H.toGrp (GeometricPicard.test k)).X.hom :=
  DynamicBaseSmoothConnected.smooth_baseChange (family X (GeometricPicard.test k)).hom

/-- The component maps use the full adelic group, before imposing any degree condition. -/
def presentation :=
  connectedQuotient X δ T.coordinates ⊤ le_top (by rw [top_sup_eq]) Q ht

/-- Map from the ordinary index of a single branch to the global Picard component classes. -/
def contribution (x : Places X) : Y x →+ Additive (ComponentClasses k Q.group) :=
  indexClass U₀ (P := localFrobenius X δ T.coordinates ⊤ le_top (by rw [top_sup_eq])
    (level_lang X δ T.coordinates)) T.localAction_eq (T.presentation Q ht) x

theorem contribution_first (x : Places X) (a : J x) :
    T.contribution Q ht x (((O x).compare (GroupTheory.twistClass (O x).action a)).toAdd) =
      Additive.ofMul ((T.presentation Q ht).obstruction ((R₀).single x (first (n x) a))) :=
  indexClass_first O n (L := localFrobenius X δ T.coordinates ⊤ le_top (by rw [top_sup_eq])
    (level_lang X δ T.coordinates)) T.localAction_eq (T.presentation Q ht) x a

/-- Test the principal coset of the twist by the ordinary values on the original places. -/
theorem matching (c : (R₀).Members) (Z : Finset (Places X))
    (hout : ∀ i, i ∉ Z → (O i).value (c.val i) = 0) (j : (R₀).center) :
    (R₀).parameter c / (IndexedOrbits.frobenius U₀ j)⁻¹ ∈
      principal X δ T.coordinates ⊔
        (MonoidHom.id (R₀).center / IndexedOrbits.frobenius U₀).range ↔
    ∑ i ∈ Z, T.contribution Q ht i ((O i).value (c.val i)) =
      Additive.ofMul ((T.presentation Q ht).obstruction j) := by
  rw [← T.action_eq]
  exact geometric_matching U₀ (P := localFrobenius X δ T.coordinates ⊤ le_top (by rw [top_sup_eq])
    (level_lang X δ T.coordinates)) T.localAction_eq (T.presentation Q ht) c Z hout j

end OrbitCoordinates
end Langlands.Endoscopy.Weighted.CurveFrame
