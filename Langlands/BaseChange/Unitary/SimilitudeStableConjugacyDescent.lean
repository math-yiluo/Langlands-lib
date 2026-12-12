import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
import Langlands.BaseChange.Unitary.SimilitudeStableConjugacyCoefficientExtension
import Langlands.AlgebraicGeometry.AlgebraicSpace.FieldSchemePoints
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints

/-! # Geometric similitude conjugacy under coefficient extension -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.AlgebraicGeometry.AlgebraicSpace.FieldSchemePoints
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.BaseChange.Unitary

section Fields

variable {k E : Type} [Field k] [Field E] [Algebra k E]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

local notation "coeff" A => CommAlgCat.of k A

private abbrev extendCoefficients (G : GroupScheme (Spec (CommRingCat.of k)))
    (A B : Type) [Field A] [Field B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] : G.affinePoints (coeff A) →* G.affinePoints (coeff B) :=
  G.affinePointMap (CommAlgCat.ofHom ((Algebra.ofId A B).restrictScalars k))

private theorem exists_conjugator_algebraicClosure [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (x y : G.affinePoints (coeff k))
    (h : ∃ c : G.affinePoints (coeff E),
      extendCoefficients G k E x * c = c * extendCoefficients G k E y) :
    ∃ c : G.affinePoints (coeff (AlgebraicClosure k)),
      geometricPointMap G x * c = c * geometricPointMap G y := by
  let r (Z : Over (Spec (CommRingCat.of k))) : Z ⟶ ringTest k k :=
    toUnit Z ≫ (ringTestSelfIso k).inv
  let a : G.X ⟶ G.X := (r G.X ≫ x) * 𝟙 G.X
  let b : G.X ⟶ G.X := 𝟙 G.X * (r G.X ≫ y)
  have eval_const (x : G.affinePoints (coeff k)) {F : Type} [Field F] [Algebra k F]
      (c : G.affinePoints (coeff F)) :
      (c ≫ r G.X) ≫ x = extendCoefficients G k F x := by
    rw [GroupScheme.affinePointMap_apply]
    congr 1
    let i : ringTest k F ⟶ ringTest k k :=
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
      ((Algebra.ofId k F).restrictScalars k)).op
    have he : c ≫ toUnit G.X = i ≫ (ringTestSelfIso k).hom :=
      toUnit_unique _ _
    simp only [r, ← Category.assoc, he]
    exact Category.assoc _ _ _ |>.trans
      ((congrArg (fun h => i ≫ h) (ringTestSelfIso k).hom_inv_id).trans (Category.comp_id i))
  have eval_a {F : Type} [Field F] [Algebra k F]
      (c : G.affinePoints (coeff F)) : c ≫ a = extendCoefficients G k F x * c := by
    change c ≫ ((r G.X ≫ x) * 𝟙 G.X) = _
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, eval_const]
  have eval_b {F : Type} [Field F] [Algebra k F]
      (c : G.affinePoints (coeff F)) : c ≫ b = c * extendCoefficients G k F y := by
    change c ≫ (𝟙 G.X * (r G.X ≫ y)) = _
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, eval_const]
  obtain ⟨c, hc⟩ := h
  let Z := equalizer a b
  let p := equalizer.lift c ((eval_a c).trans (hc.trans (eval_b c).symm))
  let _ : IsSeparated G.X.hom := IsSeparated.of_isAffineHom G.X.hom
  let _ : LocallyOfFiniteType Z.hom := by
    rw [← Over.w (equalizer.ι a b)]
    infer_instance
  obtain ⟨z, hz, _⟩ := exists_closed_specialization Z.hom (p.left (IsLocalRing.closedPoint E))
  let F := Z.left.residueField z
  let _ : Algebra k F :=
    Langlands.AlgebraicGeometry.AlgebraicSpace.FieldSchemePoints.residueFieldAlgebra Z.hom z
  let _ : FiniteDimensional k F :=
    Langlands.AlgebraicGeometry.AlgebraicSpace.FieldSchemePoints.residueField_finiteDimensional
      Z.hom z hz
  let q : (algSpec (CommRingCat.of k)).obj (Opposite.op (coeff F)) ⟶ Z :=
    Over.homMk (Z.left.fromSpecResidueField z) (Spec.map_preimage _).symm
  let e : F →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let d : G.affinePoints (coeff (AlgebraicClosure k)) :=
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom e).op ≫ q ≫ equalizer.ι a b
  refine ⟨d, ?_⟩
  calc
    geometricPointMap G x * d = d ≫ a := (eval_a d).symm
    _ = d ≫ b := by
      simpa only [d, Category.assoc] using
        congrArg (fun f => (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom e).op ≫ q ≫ f)
          (equalizer.condition a b)
    _ = d * geometricPointMap G y := eval_b d

/-- Extension to an algebraically closed field preserves and reflects ordinary
geometric conjugacy of rational points of an affine group of finite type. -/
private theorem similitudeStablyConjugate_affinePointMap_iff [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (x y : G.affinePoints (coeff k)) :
    SimilitudeStablyConjugate (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k E)) x)
        (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k E)) y) ↔
      SimilitudeStablyConjugate x y := by
  change SimilitudeStablyConjugate (extendCoefficients G k E x) (extendCoefficients G k E y) ↔
    SimilitudeStablyConjugate x y
  let f : AlgebraicClosure k →ₐ[k] AlgebraicClosure E := IsAlgClosed.lift
  let F := G.affinePointMap (CommAlgCat.ofHom f)
  have hmap (z : G.affinePoints (coeff k)) : F (geometricPointMap G z) =
      geometricPointMap G (extendCoefficients G k E z) := by
    simp only [F, geometricPointMap, ← MonoidHom.comp_apply, ← affinePointMap_comp]
    congr 2
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    exact f.commutes
  constructor
  · rintro ⟨c, -, hc⟩
    have he : geometricPointMap G (extendCoefficients G k E x) * c =
        c * geometricPointMap G (extendCoefficients G k E y) := by
      simpa only [MonoidHom.id_apply, mul_assoc, mul_inv_cancel_left] using
        congrArg (fun z => c * z) hc
    have ht (z : G.affinePoints (coeff k)) :
        geometricPointMap G (extendCoefficients G k E z) =
          extendCoefficients G k (AlgebraicClosure E) z := by
      simp only [extendCoefficients, geometricPointMap, ← MonoidHom.comp_apply,
        ← affinePointMap_comp]
      congr 2
    rw [ht, ht] at he
    obtain ⟨d, hd⟩ := exists_conjugator_algebraicClosure x y ⟨c, he⟩
    refine ⟨d, Subgroup.mem_top d, ?_⟩
    simp only [MonoidHom.id_apply, mul_assoc, hd, inv_mul_cancel_left]
  · rintro ⟨c, -, hc⟩
    refine ⟨F c, Subgroup.mem_top _, ?_⟩
    simp only [MonoidHom.id_apply] at hc ⊢
    simpa only [map_mul, map_inv, hmap] using congrArg F hc

end Fields

/-- The transporter argument proves geometric conjugacy is independent of the
coefficient extension. -/
theorem similitudeStableConjugacyCoefficientExtension :
    SimilitudeStableConjugacyCoefficientExtension := by
  intro k E _ _ _ G _ _ x y
  exact similitudeStablyConjugate_affinePointMap_iff (E := E) x y

private theorem map_similitudeOrderedNorm {X Y : Type} [Group X] [Group Y]
    (f : X →* Y) (θ : X →* X) (ψ : Y →* Y) (h : Function.Semiconj f θ ψ)
    (l : ℕ) (u : X) :
    f (similitudeOrderedNorm θ l u) = similitudeOrderedNorm ψ l (f u) := by
  have he : f ∘ (fun i : ℕ => (θ^[i]) u) = fun i => (ψ^[i]) (f u) :=
    funext fun i => (h.iterate_right i) u
  rw [similitudeOrderedNorm, similitudeOrderedNorm, map_list_prod, List.map_map, he]

section Norm

variable {k E : Type} [Field k] [Field E] [Algebra k E]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

/-- Stable norm matching of two rational points is preserved and reflected by
extension of the coefficient field. -/
theorem isSimilitudeStableNorm_affinePointMap_iff [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] (j : G ⟶ H) (τ : Aut H) (l : ℕ)
    (g : RationalGroupPoints k G) (y : RationalGroupPoints k H) :
    IsSimilitudeStableNorm j τ l
      (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k E)) g)
      (H.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k E)) y) ↔
    IsSimilitudeStableNorm j τ l g y := by
  let a := CommAlgCat.ofHom (Algebra.ofId k E)
  let θ := H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k k)
  let ψ := H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k E)
  have hθ : Function.Semiconj (H.affinePointMap a) θ ψ :=
    fun z => DFunLike.congr_fun (H.affinePointsTarget_naturality τ.asIso.hom a) z
  have hn := map_similitudeOrderedNorm (H.affinePointMap a) θ ψ hθ l y
  have hj := DFunLike.congr_fun (G.affinePointsTarget_naturality j a) g
  change SimilitudeStablyConjugate
    (similitudeOrderedNorm ψ l (H.affinePointMap a y))
    (G.affinePointsTarget j (CommAlgCat.of k E) (G.affinePointMap a g)) ↔ _
  change H.affinePointMap a (G.affinePointsTarget j (CommAlgCat.of k k) g) =
    G.affinePointsTarget j (CommAlgCat.of k E) (G.affinePointMap a g) at hj
  rw [← hn, ← hj]
  exact similitudeStablyConjugate_affinePointMap_iff _ _

end Norm

section Adelic

variable {k : Type} [Field k] [NumberField k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

private theorem atPlace_rational_eq (v : Place k) (g : RationalGroupPoints k G) :
    atPlace k G v (rational k G g) =
      G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k (placeCompletion k v))) g := by
  change ((G.affinePointMap (CommAlgCat.ofHom (adeleProjection k v))).comp
    (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k _)))) g = _
  rw [← affinePointMap_comp]
  congr 2
  apply CommAlgCat.hom_ext
  exact AlgHom.ext (adeleProjection k v).commutes

/-- Local stable conjugacy of rational parameters at all places agrees with
stable conjugacy over the global field. -/
theorem isSimilitudeAdelicStableClass_rational_iff [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (v : FinitePlace k) (g g' : RationalGroupPoints k G) :
    IsSimilitudeAdelicStableClass g (rational k G g') ↔ SimilitudeStablyConjugate g g' := by
  constructor
  · intro h
    have hv := h.2 v
    rw [atPlace_rational_eq, atPlace_rational_eq] at hv
    exact (similitudeStablyConjugate_affinePointMap_iff (E := FiniteCompletion k v) g g').1 hv
  · intro h
    constructor
    · intro w
      rw [atPlace_rational_eq, atPlace_rational_eq]
      exact (similitudeStablyConjugate_affinePointMap_iff (E := w.Completion) g g').2 h
    · intro w
      rw [atPlace_rational_eq, atPlace_rational_eq]
      exact (similitudeStablyConjugate_affinePointMap_iff (E := FiniteCompletion k w) g g').2 h

/-- Local stable norm matching at all places of a pair of rational points
agrees with stable norm matching over the global field. -/
theorem isSimilitudeAdelicNormClass_rational_iff [IsAffine G.X.left] [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] (v : FinitePlace k) (j : G ⟶ H) (τ : Aut H) (l : ℕ)
    (g : RationalGroupPoints k G) (y : RationalGroupPoints k H) :
    IsSimilitudeAdelicNormClass j τ l g (rational k H y) ↔
      IsSimilitudeStableNorm j τ l g y := by
  constructor
  · intro h
    have hv := h.2 v
    rw [atPlace_rational_eq, atPlace_rational_eq] at hv
    exact (isSimilitudeStableNorm_affinePointMap_iff (E := FiniteCompletion k v) j τ l g y).1 hv
  · intro h
    constructor
    · intro w
      rw [atPlace_rational_eq, atPlace_rational_eq]
      exact (isSimilitudeStableNorm_affinePointMap_iff (E := w.Completion) j τ l g y).2 h
    · intro w
      rw [atPlace_rational_eq, atPlace_rational_eq]
      exact (isSimilitudeStableNorm_affinePointMap_iff (E := FiniteCompletion k w) j τ l g y).2 h

end Adelic

end Langlands.BaseChange.Unitary
