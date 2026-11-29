import Langlands.BaseChange.RegularCentralizerAlgebraConjugacyProof
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.GroupScheme.Absolute.UnipotentPointsSolvable
import Langlands.GroupScheme.Rational.GeneralLinearMaximalTorusConjugacyFinitenessStatement
import Langlands.GroupScheme.Rational.GeneralLinearMaximalTorusRegularPointProof
import Langlands.LocalField.BoundedEtaleAlgebraRepresentativesProof
import Langlands.LocalField.FiniteSubextensionsBoundedDegreeProof

/-! # Rational conjugacy classes of maximal tori in `GL_n`

This module proves
`Langlands.GroupScheme.GeneralLinearMaximalTorusConjugacyFinitenessStatement` as
`Langlands.GroupScheme.generalLinearMaximalTorusConjugacyFiniteness`.

The theorem `generalLinearMaximalTorusConjugacyFiniteness_of_finite_extensions`
deduces the statement from
`Langlands.LocalField.FiniteSubextensionsBoundedDegreeStatement`, and the final
theorem applies the proof `Langlands.LocalField.finiteSubextensionsBoundedDegree`
of that statement. See the paired Markdown for the route. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open BaseChange _root_.Langlands.GroupScheme.GeneralLinear

universe u

private theorem commute_mapped_evaluation {F A : Type u} [Field F] [CommRing A]
    {n : ℕ} (f : F →+* A) (X : Matrix (Fin n) (Fin n) F)
    {Y : Matrix (Fin n) (Fin n) A} (h : Commute Y (f.mapMatrix X))
    (a : AdjoinRoot X.charpoly) :
    Commute Y (f.mapMatrix (charpolyRootEvaluation X a)) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [charpolyRootEvaluation_mk, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
  apply Commute.sum_right
  intro i _
  rw [map_mul, map_pow]
  apply Commute.mul_right _ (h.pow_right i)
  have hscalar : f.mapMatrix (algebraMap F (Matrix (Fin n) (Fin n) F) (p.coeff i)) =
      Matrix.scalar (Fin n) (f (p.coeff i)) := by
    ext j k
    simp [Matrix.algebraMap_matrix_apply, Matrix.scalar, Matrix.diagonal_apply,
      apply_ite f, RingHom.mapMatrix_apply]
  rw [hscalar]
  exact (Matrix.scalar_commute _ (fun c => Commute.all _ c) Y).symm

private theorem pointsEquiv_constantPoint_rational {R : CommRingCat.{u}} {n : ℕ}
    (x : rationalPoints (groupScheme (Fin n) R)) (U : Over (Spec R)) :
    pointsEquiv (Fin n) R U ((groupScheme (Fin n) R).constantPoint x U) =
      Matrix.GeneralLinearGroup.map (scalarMap U) (rationalPointsEquiv n R x) := by
  have he : MatrixRepresentation.basePoint (rationalPointsEquiv n R x) = x := by
    apply (pointsEquiv (Fin n) R (Over.mk (𝟙 (Spec R)))).injective
    rw [MatrixRepresentation.basePoint, MulEquiv.apply_symm_apply]
    change Matrix.GeneralLinearGroup.map (globalSectionsEquiv R).symm.toRingHom
      (glRingEquiv (globalSectionsEquiv R) (pointsEquiv (Fin n) R _ x)) = _
    rw [← glRingEquiv_eq_map, glRingEquiv_symm_apply_apply]
  rw [← he, MatrixRepresentation.pointsEquiv_constantPoint_basePoint, he]

private theorem commute_conjugated_iff {F A : Type u} [Field F] [CommRing A]
    {n : ℕ} (f : F →+* A) (x y q : Langlands.GeneralLinear n F)
    (e : AdjoinRoot x.val.charpoly ≃ₐ[F] AdjoinRoot y.val.charpoly)
    (he : ∀ a : AdjoinRoot x.val.charpoly,
      q.val * charpolyRootEvaluation x.val a * q⁻¹.val = charpolyRootEvaluation y.val (e a))
    (c : Langlands.GeneralLinear n A) :
    let map := Matrix.GeneralLinearGroup.map f
    Commute ((map q)⁻¹ * c * map q) (map x) ↔ Commute c (map y) := by
  dsimp only
  let qA := Matrix.GeneralLinearGroup.map f q
  let xA := Matrix.GeneralLinearGroup.map f x
  let yA := Matrix.GeneralLinearGroup.map f y
  change Commute (qA⁻¹ * c * qA) xA ↔ Commute c yA
  have map_val (a : Langlands.GeneralLinear n F) :
      (Matrix.GeneralLinearGroup.map f a).val = f.mapMatrix a.val := rfl
  have hforward :
      (qA * xA * qA⁻¹).val =
        f.mapMatrix (charpolyRootEvaluation y.val (e (AdjoinRoot.root x.val.charpoly))) := by
    have h := he (AdjoinRoot.root x.val.charpoly)
    rw [charpolyRootEvaluation_root] at h
    dsimp only [qA, xA]
    rw [← map_inv, ← map_mul, ← map_mul, map_val]
    exact congrArg f.mapMatrix h
  have hbackward :
      (qA⁻¹ * yA * qA).val =
        f.mapMatrix (charpolyRootEvaluation x.val (e.symm (AdjoinRoot.root y.val.charpoly))) := by
    let z := charpolyRootEvaluation x.val (e.symm (AdjoinRoot.root y.val.charpoly))
    have h : q.val * z * q⁻¹.val = y.val := by
      simpa only [AlgEquiv.apply_symm_apply, charpolyRootEvaluation_root] using
        he (e.symm (AdjoinRoot.root y.val.charpoly))
    have h' : (q⁻¹ * y * q).val = z := by
      rw [Units.val_mul, Units.val_mul, ← h]
      calc
        _ = (q⁻¹.val * q.val) * z * (q⁻¹.val * q.val) := by simp only [mul_assoc]
        _ = _ := by simp only [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one]
    dsimp only [qA, yA]
    rw [← map_inv, ← map_mul, ← map_mul, map_val]
    exact congrArg f.mapMatrix h'
  constructor
  · intro hc
    have hm : Commute (qA⁻¹ * c * qA).val (f.mapMatrix x.val) :=
      hc.map (Units.coeHom (Matrix (Fin n) (Fin n) A))
    have hc' := commute_mapped_evaluation f x.val hm
      (e.symm (AdjoinRoot.root y.val.charpoly))
    rw [← hbackward] at hc'
    have hc'' : Commute (qA⁻¹ * c * qA) (qA⁻¹ * yA * qA) := Units.ext hc'.eq
    exact (Commute.conj_iff qA⁻¹).mp (by simpa only [inv_inv] using hc'')
  · intro hc
    have hm : Commute c.val (f.mapMatrix y.val) :=
      hc.map (Units.coeHom (Matrix (Fin n) (Fin n) A))
    have hc' := commute_mapped_evaluation f y.val hm
      (e (AdjoinRoot.root x.val.charpoly))
    rw [← hforward] at hc'
    have hc'' : Commute c (qA * xA * qA⁻¹) := Units.ext hc'.eq
    have h := hc''.conj qA⁻¹
    have cancel : qA⁻¹ * (qA * xA * qA⁻¹) * qA = xA := by group
    simpa only [inv_inv, cancel] using h

private theorem subgroupConjugate_of_regularCentralizer {F : Type u} [Field F] {n : ℕ}
    {H K : GroupScheme (Spec (CommRingCat.of F))}
    (i : H ⟶ groupScheme (Fin n) (CommRingCat.of F))
    (j : K ⟶ groupScheme (Fin n) (CommRingCat.of F))
    (x y : rationalPoints (groupScheme (Fin n) (CommRingCat.of F)))
    (hi : ((groupScheme (Fin n) (CommRingCat.of F)).pointCentralizer x).IsRepresentedBy i)
    (hj : ((groupScheme (Fin n) (CommRingCat.of F)).pointCentralizer y).IsRepresentedBy j)
    (hx : (rationalPointsEquiv n (CommRingCat.of F) x).val.charpoly.Separable)
    (hy : (rationalPointsEquiv n (CommRingCat.of F) y).val.charpoly.Separable)
    (e : AdjoinRoot (rationalPointsEquiv n (CommRingCat.of F) x).val.charpoly ≃ₐ[F]
      AdjoinRoot (rationalPointsEquiv n (CommRingCat.of F) y).val.charpoly) :
    SubgroupConjugate i j := by
  let R := CommRingCat.of F
  let G := groupScheme (Fin n) R
  let X := rationalPointsEquiv n R x
  let Y := rationalPointsEquiv n R y
  obtain ⟨q, hq⟩ := regularCentralizerAlgebraConjugacy F n X.val Y.val hx hy e
  let g := (rationalPointsEquiv n R).symm q
  let conjugate := i ≫ (G.innerIso g).hom
  have hconj : (G.pointCentralizer y).IsRepresentedBy conjugate := by
    let : Mono i.hom.hom := hi.1
    refine ⟨?_, ?_⟩
    · change Mono (i ≫ (G.innerIso g).hom).hom.hom
      rw [Grp.comp_hom_hom]
      infer_instance
    · ext U c
      rw [MaximalTorusParameterExistence.mem_range_comp_innerIso_iff, hi.2,
        mem_pointCentralizer, mem_pointCentralizer]
      let φ := pointsEquiv (Fin n) R U
      change Commute ((G.constantPoint g U)⁻¹ * c * G.constantPoint g U)
        (G.constantPoint x U) ↔ Commute c (G.constantPoint y U)
      have commute_iff (a b : U ⟶ G.X) : Commute a b ↔ Commute (φ a) (φ b) :=
        ⟨fun h => h.map φ, fun h => φ.injective (by simpa only [map_mul] using h.eq)⟩
      rw [commute_iff, commute_iff, map_mul, map_mul, map_inv]
      simp only [φ, G, pointsEquiv_constantPoint_rational]
      rw [show rationalPointsEquiv n R g = q from MulEquiv.apply_symm_apply _ _]
      exact commute_conjugated_iff (scalarMap U) X Y q e hq (φ c)
  exact ⟨g, hconj.isoOfIsRepresentedBy hj, (hconj.isoOfIsRepresentedBy_hom_comp hj).symm⟩

private theorem hasFiniteMaximalTorusConjugacyClasses_generalLinear_of_finite_extensions
    (F : Type u) [Field F] [Infinite F] (n : ℕ)
    (hfinite : {E : IntermediateField F (AlgebraicClosure F) |
      FiniteDimensional F E ∧ Module.finrank F E ≤ n}.Finite) :
    HasFiniteMaximalTorusConjugacyClasses (groupScheme (Fin n) (CommRingCat.of F)) := by
  classical
  let R := CommRingCat.of F
  let G := groupScheme (Fin n) R
  let EmbeddedTorus := Σ T : CommGroupScheme (Spec R),
    { j : T.toGrp ⟶ G // IsMaximalTorus j }
  have hp (t : EmbeddedTorus) : ∃ x : rationalPoints G,
      (rationalPointsEquiv n R x).val.charpoly.Separable ∧
        (G.pointCentralizer x).IsRepresentedBy t.2.val := by
    obtain ⟨y, hy⟩ := generalLinearMaximalTorusRegularPoint F n t.1 t.2.val t.2.property
    exact ⟨rationalPoints.map t.2.val y, hy⟩
  choose x hx hcentralizer using hp
  let X (t : EmbeddedTorus) := (rationalPointsEquiv n R (x t)).val
  obtain ⟨k, models, rings, algebras, hmodels⟩ :=
    LocalField.boundedEtaleAlgebraRepresentatives.{u, u} F n hfinite
  let (i : Fin k) : CommRing (models i) := rings i
  let (i : Fin k) : Algebra F (models i) := algebras i
  have hl (t : EmbeddedTorus) : ∃ i, Nonempty (AdjoinRoot (X t).charpoly ≃ₐ[F] models i) := by
    obtain ⟨hetale, hdim, _⟩ := regularMatrixCentralizerAlgebra F n (X t) (hx t)
    let _ := hetale
    exact hmodels (AdjoinRoot (X t).charpoly) hdim.le
  choose label hlabel using hl
  choose representative hrepresentative using fun i : Set.range label => i.property
  let enumerate := (Fintype.equivFin (Set.range label)).symm
  let tori i := representative (enumerate i)
  refine ⟨_, fun i => (tori i).1, fun i => (tori i).2.val, fun i => (tori i).2.property, ?_⟩
  intro T i hi
  let t : EmbeddedTorus := ⟨T, i, hi⟩
  let a := enumerate.symm ⟨label t, ⟨t, rfl⟩⟩
  have ha : label (tori a) = label t := by
    change label (representative (enumerate a)) = _
    dsimp only [a]
    rw [Equiv.apply_symm_apply, hrepresentative]
  obtain ⟨e⟩ := hlabel t
  have he' : Nonempty (AdjoinRoot (X (tori a)).charpoly ≃ₐ[F] models (label t)) := by
    rw [← ha]
    exact hlabel (tori a)
  obtain ⟨e'⟩ := he'
  exact ⟨a, subgroupConjugate_of_regularCentralizer i (tori a).2.val (x t) (x (tori a))
    (hcentralizer t) (hcentralizer (tori a)) (hx t) (hx (tori a)) (e.trans e'.symm)⟩

/-- Finiteness of bounded-degree local extensions implies finiteness
of rational conjugacy classes of maximal tori in the general linear group. -/
theorem generalLinearMaximalTorusConjugacyFiniteness_of_finite_extensions
    (hfinite : LocalField.FiniteSubextensionsBoundedDegreeStatement.{u}) :
    GeneralLinearMaximalTorusConjugacyFinitenessStatement.{u} := by
  intro F _ _ _ _ _ n
  exact hasFiniteMaximalTorusConjugacyClasses_generalLinear_of_finite_extensions F n (hfinite F n)

/-- **Finitely many rational conjugacy classes of maximal tori in `GL_n`.** For every
characteristic-zero nonarchimedean local field `F` and every `n`, a finite family of
maximal tori of `GL_n` over `F` meets every conjugacy class under `GL_n(F)`
(Renard, § V.2.1, specialized to `GL_n`). -/
theorem generalLinearMaximalTorusConjugacyFiniteness :
    GeneralLinearMaximalTorusConjugacyFinitenessStatement.{u} :=
  generalLinearMaximalTorusConjugacyFiniteness_of_finite_extensions
    LocalField.finiteSubextensionsBoundedDegree

end Langlands.GroupScheme
