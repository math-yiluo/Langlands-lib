import Langlands.Endoscopy.TransferFactor.RootMapRigidity
import Langlands.Endoscopy.EllipticSL2.UpperNormalizer

/-! # Normalizing the pinning by the differential of the upper root map -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj MatrixGroups

namespace Langlands.Endoscopy.TransferFactor

universe u

variable {k : Type u} [Field k] [CharZero k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance : IsAffineHom (AdditiveGroup k).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

/-- The derivative on the unit tangent is nonzero as soon as the value
at one is nonidentity. -/
theorem rootDerivative_ne_zero {x : AdditiveGroup k ⟶ G} (hx : rootPoint x 1 ≠ 1) :
    Lie.targetMapLinear x k (Additive.ofMul
      (PolynomialPoint.vectorTangent (k := k) (A := k) (n := 1) (fun _ => 1))) ≠ 0 := by
  have hz : (0 : AdditiveGroup k ⟶ G).hom.hom = 1 := rfl
  intro he
  have h : x = 0 := by
    apply additiveGroup_hom_ext
    rw [hz, MonObj.comp_one]
    exact congrArg (fun z : Additive (G.lieKernel k) => z.toMul.val) he
  apply hx
  rw [h, rootPoint, hz, MonObj.comp_one]

omit [CharZero k] in
private theorem exists_trivialization {M : Type*} [AddCommGroup M] [Module k M]
    (e : k ≃ₗ[k] M) (m : M) (h : m ≠ 0) : ∃ e' : k ≃ₗ[k] M, e' 1 = m := by
  let u := Units.mk0 (e.symm m) (fun he => h (e.symm.injective (he.trans e.symm.map_zero.symm)))
  refine ⟨(LinearEquiv.smulOfUnit u).trans e, ?_⟩
  change e (e.symm m • (1 : k)) = _
  rw [smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]

/-- Replace the trivialization at one simple root to normalize a given
equivariant map, keeping the other simple root vectors. -/
theorem exists_rootPinning_normalizing
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G}
    {J : Type u} {P : RootDatum J (characterLattice T) (cocharacterLattice T)}
    {B : P.Base} (q : RootPinning i P B) (a : B.support)
    {x : AdditiveGroup k ⟶ G} (he : VectorGroup.IsTorusEquivariant i x (P.root a))
    (hx : rootPoint x 1 ≠ 1) :
    ∃ q' : RootPinning i P B,
      IsNormalizedRootHom i (P.root a) (q'.rootVector a).toMul x ∧
      ∀ j : B.support, j ≠ a → q'.rootVector j = q.rootVector j := by
  classical
  let v := Additive.ofMul
    (PolynomialPoint.vectorTangent (k := k) (A := k) (n := 1) (fun _ => 1))
  let m : weightSpace i (P.root a) :=
    ⟨Lie.targetMapLinear x k v, he.lie_range_le_weightSpace ⟨v, rfl⟩⟩
  have hm : m ≠ 0 := fun h => rootDerivative_ne_zero hx (congrArg Subtype.val h)
  obtain ⟨e, he'⟩ := exists_trivialization (q.trivialization a) m hm
  let q' : RootPinning i P B := ⟨Function.update q.trivialization a e⟩
  refine ⟨q', ⟨he, ?_⟩, ?_⟩
  · have heq : q'.rootVector a = m.val := by
      simp only [q', RootPinning.rootVector, Function.update_self, he']
    rw [heq]
    rfl
  · intro j hj
    simp only [q', RootPinning.rootVector, Function.update_of_ne hj]

end Langlands.Endoscopy.TransferFactor

namespace Langlands.Endoscopy.EllipticSL2

open TransferFactor Matrix.SpecialLinearGroup

variable {F K : Type} [Field F] [Field K] [CharZero K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (pin : GaloisPinningData F K G) (M : affinePoints G (CommAlgCat.of F K) →* SL(2, K))
  (t : Fˣ) (a : pin.toSplitPinning.base.support)

local notation "p" => pin.toSplitPinning
local notation "b" => basePoints F K G
local notation "tK" => algebraMap F K t

/-- Normalize the upper map by changing the pinning at the chosen simple root.
The result retains both supplied homomorphisms. -/
def normalizeUpperCoordinates
    (x y : AdditiveGroup K ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj G)
    (hd : ∀ v : Kˣ, M (b (pinnedCorootPoint pin a.val v ≫ (p).inclusion.hom.hom)) =
      diag2 (v : K) v.ne_zero)
    (hx : VectorGroup.IsTorusEquivariant (p).inclusion x ((p).rootDatum.root a))
    (hy : VectorGroup.IsTorusEquivariant (p).inclusion y (-(p).rootDatum.root a))
    (hu : (M (b (rootPoint x 1))).val = !![1, tK; 0, 1])
    (hl : (M (b (rootPoint y (-1)))).val = !![1, 0; -(tK)⁻¹, 1]) :
    Σ q : RootPinning (p).inclusion (p).rootDatum (p).base,
      UpperRootCoordinates {pin with pinning := q} M t a := by
  have hn : rootPoint x 1 ≠ 1 := by
    intro he
    rw [he, map_one, map_one] at hu
    have hz := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) hu.symm
    simp at hz
  let h := exists_rootPinning_normalizing (p).pinning a hx hn
  exact ⟨h.choose, ⟨hd, x, y, h.choose_spec.1, hy, hu, hl⟩⟩

/-- For given upper and lower equivariant maps with the required matrices,
there is a root pinning on the original based datum with these coordinates. -/
theorem exists_upperRootCoordinates
    (x y : AdditiveGroup K ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj G)
    (hd : ∀ v : Kˣ, M (b (pinnedCorootPoint pin a.val v ≫ (p).inclusion.hom.hom)) =
      diag2 (v : K) v.ne_zero)
    (hx : VectorGroup.IsTorusEquivariant (p).inclusion x ((p).rootDatum.root a))
    (hy : VectorGroup.IsTorusEquivariant (p).inclusion y (-(p).rootDatum.root a))
    (hu : (M (b (rootPoint x 1))).val = !![1, tK; 0, 1])
    (hl : (M (b (rootPoint y (-1)))).val = !![1, 0; -(tK)⁻¹, 1]) :
    ∃ q : RootPinning (p).inclusion (p).rootDatum (p).base,
      Nonempty (UpperRootCoordinates {pin with pinning := q} M t a) := by
  let r := normalizeUpperCoordinates pin M t a x y hd hx hy hu hl
  exact ⟨r.1, ⟨r.2⟩⟩

end Langlands.Endoscopy.EllipticSL2
