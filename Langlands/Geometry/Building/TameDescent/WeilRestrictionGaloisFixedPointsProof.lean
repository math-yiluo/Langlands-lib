import Langlands.Geometry.Building.TameDescent.WeilRestriction
import Langlands.TraceFormula.AdelicGroupAutomorphism
import Langlands.GroupScheme.SubgroupFunctor.ZariskiLocality

/-!
# Galois fixed points of `R_{l/k}(G_l)`

Proof of `WeilRestrictionGaloisFixedPointsStatement`. The action is
`AffineWeil.unitGaloisAction` and the fixed-point inclusion is the unit `AffineWeil.unit`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

namespace WeilGaloisFixedPoints

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The unit `G → R_{l/k}(G_l)` is a monomorphism of schemes over `k`. -/
private theorem mono_unit : Mono (AffineWeil.unit k l G).hom.hom := by
  have := AffineWeil.isClosedImmersion_unit_of_field k l G
  exact Over.mono_of_mono_left _

/-! ### `k`-points -/

omit [FiniteDimensional k l] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The pullback comparison identifies the two descriptions of `G_l(l)` as affine points. -/
private theorem affinePointsBaseChangeMulEquiv_baseChangeCoeffEquiv
    (r : rationalPoints (baseChanged k l G)) :
    affinePointsBaseChangeMulEquiv k l l G (baseChangeCoeffEquiv k l G r) =
      rationalCoeffEquiv l (baseChanged k l G) r := by
  apply (affinePointsBaseChangeMulEquiv k l l G).symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left, affinePointsBaseChangeMulEquiv_symm_left,
    rationalCoeffEquiv_left]
  rfl

/-- The multiplication isomorphism `l ⊗[k] k → l`, as a map of `k`-algebras. -/
private abbrev ridHom : CommAlgCat.of k (l ⊗[k] k) ⟶ CommAlgCat.of k l :=
  CommAlgCat.ofHom ((Algebra.TensorProduct.rid k l l).toAlgHom.restrictScalars k)

/-- On `k`-points, the identification `R_{l/k}(G_l)(k) = G_l(l) = G(l)` is evaluation of the
corresponding `l ⊗[k] k`-valued point of `G` along `l ⊗[k] k ≅ l`. -/
private theorem baseChangeCoeffEquiv_rationalPointsEquiv
    (q : rationalPoints (AffineWeil.groupScheme k l (AffineWeil.unitBaseChange k l G))) :
    baseChangeCoeffEquiv k l G
        (AffineWeil.rationalPointsEquiv k l (AffineWeil.unitBaseChange k l G) q) =
      G.affinePointMap (ridHom k l)
        (AffineWeil.unitGroundPointsEquiv k l G (CommAlgCat.of k k)
          (rationalCoeffEquiv k _ q)) := by
  apply (affinePointsBaseChangeMulEquiv k l l G).injective
  rw [affinePointsBaseChangeMulEquiv_baseChangeCoeffEquiv]
  simp only [AffineWeil.rationalPointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  let p := AffineWeil.pointsEquiv k l (AffineWeil.unitBaseChange k l G) k
    (rationalCoeffEquiv k _ q)
  have h := affinePointsBaseChangeMulEquiv_naturality k l (l ⊗[k] k) l G
    (Algebra.TensorProduct.rid k l l).toAlgHom
    ((affinePointsBaseChangeMulEquiv k l (l ⊗[k] k) G).symm p)
  rw [MulEquiv.apply_symm_apply] at h
  exact h

omit [FiniteDimensional k l] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Evaluation along `l ⊗[k] k ≅ l` intertwines the two coefficient conjugations. -/
private theorem affinePointMap_ridHom_conjugate (σ : l ≃ₐ[k] l)
    (x : G.affinePoints (CommAlgCat.of k (l ⊗[k] k))) :
    G.affinePointMap (ridHom k l) (TensorGaloisPoint.conjugate k l k G σ x) =
      GaloisPoint.conjugate k l G σ (G.affinePointMap (ridHom k l) x) := by
  change Lie.affineMap G (ridHom k l).hom
      (Lie.affineMap G (TensorGaloisPoint.coefficientConjugate k l k σ) x) =
    Lie.affineMap G σ.toAlgHom (Lie.affineMap G (ridHom k l).hom x)
  have hrid : (ridHom k l).hom.comp (TensorGaloisPoint.coefficientConjugate k l k σ) =
      σ.toAlgHom.comp (ridHom k l).hom := by
    apply Algebra.TensorProduct.ext'
    intro c a
    change Algebra.TensorProduct.rid k l l
        (TensorGaloisPoint.coefficientConjugate k l k σ (c ⊗ₜ[k] a)) =
      σ (Algebra.TensorProduct.rid k l l (c ⊗ₜ[k] a))
    simp [Algebra.smul_def]
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, hrid]

omit [FiniteDimensional k l] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Evaluation along `l ⊗[k] k ≅ l` turns extension along `k → l ⊗[k] k` into extension of
`k`-points to `l`-points. -/
private theorem affinePointMap_ridHom_extend (x : G.affinePoints (CommAlgCat.of k k)) :
    G.affinePointMap (ridHom k l) (TensorGaloisPoint.extend k l k G x) =
      GaloisPoint.extend k l G x := by
  change Lie.affineMap G (ridHom k l).hom (Lie.affineMap G Algebra.TensorProduct.includeRight x) =
    Lie.affineMap G (Algebra.ofId k l) x
  have hrid : (ridHom k l).hom.comp Algebra.TensorProduct.includeRight = Algebra.ofId k l :=
    Subsingleton.elim _ _
  rw [← Lie.affineMap_comp, hrid]

/-- On `k`-points, `σ` acts on `R_{l/k}(G_l)(k) = G(l)` by conjugating coefficients. -/
theorem rationalPointsEquiv_unitGaloisAction (σ : l ≃ₐ[k] l)
    (q : rationalPoints (AffineWeil.groupScheme k l (AffineWeil.unitBaseChange k l G))) :
    AffineWeil.rationalPointsEquiv k l (AffineWeil.unitBaseChange k l G)
        (rationalPoints.map (AffineWeil.unitGaloisAction k l G σ) q) =
      rationalConjugate k l G σ
        (AffineWeil.rationalPointsEquiv k l (AffineWeil.unitBaseChange k l G) q) := by
  apply (baseChangeCoeffEquiv k l G).injective
  rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_rationalPointsEquiv,
    baseChangeCoeffEquiv_rationalPointsEquiv, rationalCoeffEquiv_map,
    AffineWeil.unitGaloisAction_groundPoints, affinePointMap_ridHom_conjugate]

/-- On `k`-points, the unit is the inclusion `G(k) → G(l)`. -/
theorem rationalPointsEquiv_unit (g : rationalPoints G) :
    AffineWeil.rationalPointsEquiv k l (AffineWeil.unitBaseChange k l G)
        (rationalPoints.map (AffineWeil.unit k l G) g) =
      rationalExtend k l G g := by
  apply (baseChangeCoeffEquiv k l G).injective
  rw [baseChangeCoeffEquiv_rationalExtend, baseChangeCoeffEquiv_rationalPointsEquiv,
    rationalCoeffEquiv_map, AffineWeil.unitGroundPointsEquiv_unit,
    affinePointMap_ridHom_extend]

variable [IsGalois k l]

/-- The unit is fixed by every coefficient conjugation. -/
theorem unit_comp_unitGaloisAction (σ : l ≃ₐ[k] l) :
    (AffineWeil.unit k l G).hom.hom ≫ (AffineWeil.unitGaloisAction k l G σ).hom.hom =
      (AffineWeil.unit k l G).hom.hom := by
  let A : CommAlgCat.{u} (CommRingCat.of k) := CommAlgCat.of k (AffineCoordinateRing k G.X)
  let u : G.affinePoints A := (affineSchemeOverIso k G.X).inv
  have hq := (AffineWeil.mem_range_unit_iff_galois_fixed k l G A
    (G.affinePointsTarget (AffineWeil.unit k l G) A u)).mp ⟨u, rfl⟩ σ
  simp only [affinePointsTarget_apply, Category.assoc] at hq
  exact (cancel_epi (affineSchemeOverIso k G.X).inv).mp hq

/-- A point of `R_{l/k}(G_l)` over an affine test scheme fixed by the Galois group factors
through the unit. -/
theorem exists_lift_of_isAffine (T : Over (Spec (CommRingCat.of k))) [IsAffine T.left]
    (h : T ⟶ (AffineWeil.groupScheme k l (AffineWeil.unitBaseChange k l G)).X)
    (hh : ∀ σ : l ≃ₐ[k] l, h ≫ (AffineWeil.unitGaloisAction k l G σ).hom.hom = h) :
    ∃ y : T ⟶ G.X, y ≫ (AffineWeil.unit k l G).hom.hom = h := by
  let e := affineSchemeOverIso k T
  let A : CommAlgCat.{u} (CommRingCat.of k) := CommAlgCat.of k (AffineCoordinateRing k T)
  let q : (AffineWeil.groupScheme k l (AffineWeil.unitBaseChange k l G)).affinePoints A :=
    e.inv ≫ h
  obtain ⟨p, hp⟩ := (AffineWeil.mem_range_unit_iff_galois_fixed k l G A q).mpr (fun σ => by
    change (e.inv ≫ h) ≫ _ = e.inv ≫ h
    rw [Category.assoc, hh σ])
  let p' : ringTest k (AffineCoordinateRing k T) ⟶ G.X := p
  have hp' : p' ≫ (AffineWeil.unit k l G).hom.hom = e.inv ≫ h := hp
  refine ⟨e.hom ≫ p', ?_⟩
  calc (e.hom ≫ p') ≫ (AffineWeil.unit k l G).hom.hom
      = e.hom ≫ (p' ≫ (AffineWeil.unit k l G).hom.hom) := Category.assoc _ _ _
    _ = e.hom ≫ (e.inv ≫ h) := by rw [hp']
    _ = h := e.hom_inv_id_assoc h

/-- A point of `R_{l/k}(G_l)` with values in any scheme over `k` fixed by the Galois group
factors through the unit. -/
theorem exists_lift (T : Over (Spec (CommRingCat.of k)))
    (h : T ⟶ (AffineWeil.groupScheme k l (AffineWeil.unitBaseChange k l G)).X)
    (hh : ∀ σ : l ≃ₐ[k] l, h ≫ (AffineWeil.unitGaloisAction k l G σ).hom.hom = h) :
    ∃ y : T ⟶ G.X, y ≫ (AffineWeil.unit k l G).hom.hom = h := by
  have hm : Mono (AffineWeil.unit k l G).hom.hom := mono_unit k l G
  have key := SubgroupFunctor.mem_range_iff_openCover (AffineWeil.unit k l G)
    T.left.affineCover h
  refine SubgroupFunctor.mem_range.mp (key.mpr fun j => ?_)
  have : IsAffine (SubgroupFunctor.coverObj T.left.affineCover j).left :=
    inferInstanceAs (IsAffine (Spec _))
  exact SubgroupFunctor.mem_range.mpr
    (exists_lift_of_isAffine k l G _ _ (fun σ => by rw [Category.assoc, hh σ]))

end WeilGaloisFixedPoints

open WeilGaloisFixedPoints in
/-- For a finite Galois extension `l/k`, the unit from an affine group scheme `G` locally of
finite type represents the fixed points of coefficient conjugation on `R_{l/k}(G_l)`.
The action and the unit induce coefficient conjugation and extension on `k`-points. -/
theorem weilRestrictionGaloisFixedPoints : WeilRestrictionGaloisFixedPointsStatement.{u} := by
  intro k l _ _ _ _ _ G _ _
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  refine ⟨Langlands.TraceFormula.AdelicGroupAutomorphism.unitGaloisAutHom k l G, AffineWeil.unit k l G, ?_, ?_, ?_⟩
  · refine ⟨mono_unit k l G, ?_⟩
    intro T h
    constructor
    · rintro ⟨y, rfl⟩ σ
      change (y ≫ (AffineWeil.unit k l G).hom.hom) ≫
        (AffineWeil.unitGaloisAction k l G σ).hom.hom = _
      rw [Category.assoc, unit_comp_unitGaloisAction]
    · exact exists_lift k l G T h
  · exact rationalPointsEquiv_unitGaloisAction k l G
  · exact rationalPointsEquiv_unit k l G

end Langlands.Geometry.Building
