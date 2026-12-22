import Batteries.Tactic.OpenPrivate
import Langlands.Stabilization.Elliptic.StrongClassCompactFiniteness
import Langlands.TraceFormula.GeneralLinearEllipticClassFinitenessProof
import Langlands.Global.InfinitePlaceMatrixRealization
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.FlagCoreTorus
import Langlands.GroupScheme.LocalGroupIsoBaseChangeEquivalence
import Langlands.GroupScheme.Rational.ValuedRepresentationBaseChange
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # Finiteness of strong stable classes by characteristic polynomials -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme Global TraceFormula
open scoped CategoryTheory.MonObj Matrix TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace StrongClassCompact

open private finite_polynomials_of_coefficients continuous_charpolyCoefficients
  from Langlands.TraceFormula.GeneralLinearEllipticClassFinitenessProof

variable {F : Type} [Field F] {n : ℕ}

/-- Two polynomials agreeing after extension into separate tensor factors come
from a single polynomial over the ground field. -/
private theorem common_polynomial {A B : Type} [CommRing A] [Nontrivial A] [Algebra F A]
    [CommRing B] [Nontrivial B] [Algebra F B] (p : Polynomial A) (q : Polynomial B)
    (h : p.map (Algebra.TensorProduct.includeLeft : A →ₐ[F] A ⊗[F] B).toRingHom =
      q.map (Algebra.TensorProduct.includeRight : B →ₐ[F] A ⊗[F] B).toRingHom) :
    ∃ r : Polynomial F, r.map (algebraMap F A) = p ∧ r.map (algebraMap F B) = q := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : A) ≠ 0)
  have hq : q ∈ Polynomial.lifts (algebraMap F B) := by
    refine (Polynomial.lifts_iff_coeff_lifts q).2 fun i => ⟨φ (p.coeff i), ?_⟩
    have hc := congrArg (fun r => Polynomial.coeff r i) h
    simp only [Polynomial.coeff_map] at hc
    change p.coeff i ⊗ₜ[F] (1 : B) = (1 : A) ⊗ₜ[F] q.coeff i at hc
    have he := congrArg (fun v => TensorProduct.lid F B (φ.rTensor B v)) hc
    simpa only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hφ, one_smul,
      Algebra.smul_def, mul_one, map_one, one_mul] using he
  obtain ⟨r, hr⟩ := (Polynomial.mem_lifts q).mp hq
  refine ⟨r, ?_, hr⟩
  let incL : A →ₐ[F] A ⊗[F] B := Algebra.TensorProduct.includeLeft
  let incR : B →ₐ[F] A ⊗[F] B := Algebra.TensorProduct.includeRight
  have hi : Function.Injective incL.toRingHom :=
    Algebra.TensorProduct.includeLeft_injective (S := F) (algebraMap F B).injective
  apply Polynomial.map_injective incL.toRingHom hi
  change p.map incL.toRingHom = q.map incR.toRingHom at h
  rw [h, ← hr, Polynomial.map_map, Polynomial.map_map]
  congr 1
  exact RingHom.ext fun x => (incL.commutes x).trans (incR.commutes x).symm

private theorem charpoly_eq_of_isConj {A : Type} [CommRing A]
    {x y : GL (Fin n) A} (h : IsConj x y) : x.val.charpoly = y.val.charpoly := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  simpa only [Units.val_mul, Matrix.coe_units_inv] using (Matrix.charpoly_units_conj g x.val).symm

variable {J G : GroupScheme (Spec (CommRingCat.of F))}

private theorem charpoly_map (ρ : MatrixRepresentation G (Fin n))
    {A B : Type} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (f : A →ₐ[F] B) (x : Lie.AffinePoints G A) :
    (ρ.affineMatrix (CommAlgCat.of F B) (G.affinePointMap (CommAlgCat.ofHom f) x)).val.charpoly =
      (ρ.affineMatrix (CommAlgCat.of F A) x).val.charpoly.map f.toRingHom := by
  rw [GroupScheme.affinePointMap_apply, MatrixRepresentation.affineMatrix_naturality]
  exact Matrix.charpoly_map (ρ.affineMatrix (CommAlgCat.of F A) x).val f.toRingHom

local notation "K" => AlgebraicClosure F

/-- Only finitely many geometric characteristic polynomials can arise from a
compact set of adelic points. -/
private theorem finite_charpolys [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (ρ : MatrixRepresentation G (Fin n)) (C : Set (AdelicGroupPoints F G)) (hC : IsCompact C) :
    ∃ S : Set (Polynomial K), S.Finite ∧ ∀ y : Lie.AffinePoints G K,
      (∃ x ∈ C, x ∈ adelicLocus F G (ConjClasses.mk y)) →
      (ρ.affineMatrix (CommAlgCat.of F K) y).val.charpoly ∈ S := by
  have hP := finite_polynomials_of_coefficients F n
    ((hC.image (ρ.continuous_affineMatrix (CommAlgCat.of F (Adeles F)))).image
      (continuous_charpolyCoefficients n))
  refine ⟨_, hP.image (fun p => p.map (algebraMap F K)), ?_⟩
  rintro y ⟨x, hx, hxy⟩
  let incL : Adeles F →ₐ[F] GeometricAdeles F := Algebra.TensorProduct.includeLeft
  let incR : K →ₐ[F] GeometricAdeles F := Algebra.TensorProduct.includeRight
  have hc : IsConj (G.affinePointMap (CommAlgCat.ofHom incL) x)
      (G.affinePointMap (CommAlgCat.ofHom incR) y) := ConjClasses.mk_eq_mk_iff_isConj.mp hxy
  have he := charpoly_eq_of_isConj
    ((ρ.affineMatrix (CommAlgCat.of F (GeometricAdeles F))).map_isConj hc)
  rw [charpoly_map, charpoly_map] at he
  let : Nontrivial (Adeles F) :=
    (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F).nontrivial
  obtain ⟨r, hr, hr'⟩ := common_polynomial (F := F) _ _ he
  refine ⟨r, ⟨?_, _, ⟨x, hx, rfl⟩, ?_⟩, hr'⟩
  · rw [← Polynomial.natDegree_map (algebraMap F K), hr']
    simp
  · funext i
    exact congrArg (fun p => Polynomial.coeff p i) hr.symm

section Diagonal

variable {k : Type} [Field k]

/-- A finite list of characteristic polynomials bounds the possible matrices
which are diagonal in a fixed basis. -/
private theorem finite_diagonal (P : GL (Fin n) k) {S : Set (Polynomial k)} (hS : S.Finite) :
    {M : Matrix (Fin n) (Fin n) k | M.charpoly ∈ S ∧
      ∃ d, M = P.val * Matrix.diagonal d * (P⁻¹).val}.Finite := by
  classical
  let R := ⋃ p ∈ S, (↑(p.roots.toFinset) : Set k)
  have hR : R.Finite := hS.biUnion fun p _ => p.roots.toFinset.finite_toSet
  let : Finite R := hR
  let f : (Fin n → R) → Matrix (Fin n) (Fin n) k :=
    fun d => P.val * Matrix.diagonal (fun i => (d i).val) * (P⁻¹).val
  refine (Set.finite_range f).subset ?_
  rintro M ⟨hM, d, rfl⟩
  rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj] at hM
  have hd (i : Fin n) : d i ∈ R := by
    apply Set.mem_biUnion hM
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots
      (Matrix.diagonal d).charpoly_monic.ne_zero, ← Polynomial.dvd_iff_isRoot,
      Matrix.charpoly_diagonal]
    exact Finset.dvd_prod_of_mem (fun j => Polynomial.X - Polynomial.C (d j))
      (Finset.mem_univ i)
  exact ⟨fun i => ⟨d i, hd i⟩, rfl⟩

/-- Every point coming from a maximal torus has a conjugate whose matrix is
diagonal in one and the same basis. -/
private theorem simultaneous_representatives [IsAlgClosed k]
    {H : GroupScheme (Spec (CommRingCat.of k))} (hH : IsConnectedReductive H)
    (σ : MatrixRepresentation H (Fin n)) :
    ∃ P : GL (Fin n) k, ∀ (T : CommGroupScheme (Spec (CommRingCat.of k))) (j : T.toGrp ⟶ H),
      IsMaximalTorus j → ∀ t : rationalPoints T.toGrp, ∃ y : rationalPoints H,
        IsConj (t ≫ j.hom.hom) y ∧
          ∃ d, (σ.rationalMatrix y).val = P.val * Matrix.diagonal d * (P⁻¹).val := by
  let := hH.smooth
  let := hH.isAffineHom
  let := hH.connectedSpace
  obtain ⟨T₀, j₀, hj₀⟩ := maximalTorusExistence k H
  obtain ⟨I, hI, P, wt, τ, hdiag, hτ⟩ :=
    FlagCore.exists_torusDiagonal torusFiniteGaloisSplitting hj₀ σ
  refine ⟨P, ?_⟩
  intro T j hj t
  obtain ⟨g, φ, hg⟩ := maximalTorusConjugacy k H T T₀ j j₀ hj hj₀
  have hm : t ≫ (j ≫ (H.innerIso g).hom).hom.hom ∈ Set.range τ := by
    rw [hτ, hg]
    exact ⟨t ≫ (CommGroupScheme.groupHom φ.hom).hom.hom, Category.assoc _ _ _⟩
  obtain ⟨s, hs⟩ := hm
  refine ⟨τ s, ?_, _, hdiag s⟩
  rw [hs, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  exact isConj_iff.mpr ⟨_, rfl⟩

end Diagonal

local notation "Ω" => Functor.obj (algSpec (CommRingCat.of F)) (op (CommAlgCat.of F K))

/-- The matrix of a point over the new base agrees with the affine matrix of
its projection to the original group. -/
private theorem matrix_projection (ρ : MatrixRepresentation G (Fin n))
    (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)) :
    (ρ.baseChange (algebraBaseMap F K)).rationalMatrix y =
      ρ.affineMatrix (CommAlgCat.of F K) (LocalGroupIso.coverPointsEquiv G (𝟙 Ω) y) := by
  let a := 𝟙 Ω
  let T := LocalGroupIso.coverTest a
  let u := LocalGroupIso.coverTestIso a
  let x := LocalGroupIso.coverPointsEquiv G a y
  have hx : u.hom ≫ x = baseChangePointsEquiv (Ω).hom G T y := by
    exact u.hom_inv_id_assoc (baseChangePointsEquiv (Ω).hom G T y)
  change Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
    ((ρ.baseChange (Ω).hom).pointMatrix T y) = ρ.affineMatrix _ x
  rw [MatrixRepresentation.pointMatrix_baseChange, ← hx,
    MatrixRepresentation.pointMatrix_naturality, MatrixRepresentation.pointMatrix_eq_affineMatrix]
  apply Units.ext
  ext i j
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    ((𝟙 (Spec (CommRingCat.of K)) : Spec (CommRingCat.of K) ⟶ _).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ((ρ.affineMatrix (CommAlgCat.of F K) x).val i j))) = _
  rw [Scheme.Hom.id_appTop]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of K)) _

private theorem twist_projection (e : InnerIdentification J G)
    (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj J)) :
    LocalGroupIso.coverPointsEquiv G (𝟙 Ω) (y ≫ e.ψ.toBaseChangeIso.hom.hom.hom) =
      e.ψ.toFun (𝟙 Ω) (LocalGroupIso.coverPointsEquiv J (𝟙 Ω) y) := by
  have he := LocalGroupIso.ofBaseChangeIso_toBaseChangeIso e.ψ
  conv_rhs => rw [← he]
  change _ = LocalGroupIso.coverPointsEquiv G (𝟙 Ω)
    ((LocalGroupIso.coverPointsEquiv J (𝟙 Ω)).symm
      (LocalGroupIso.coverPointsEquiv J (𝟙 Ω) y) ≫ e.ψ.toBaseChangeIso.hom.hom.hom)
  rw [MulEquiv.symm_apply_apply]

/-- The geometric twisting transports the fixed-basis property to the matrices
of representatives in the target group. -/
private theorem diagonal_representatives [NumberField F] (e : InnerIdentification J G)
    (hJ : IsConnectedReductive J) (ρ : MatrixRepresentation G (Fin n)) :
    ∃ P : GL (Fin n) K, ∀ z : StrongClass F J, ∃ x : Lie.AffinePoints J K,
      ConjClasses.mk x = z.val ∧ ∃ d,
        (ρ.affineMatrix (CommAlgCat.of F K) (e.ψ.toFun (𝟙 Ω) x)).val =
          P.val * Matrix.diagonal d * (P⁻¹).val := by
  let := hJ.smooth
  let := hJ.isAffineHom
  let σ := (ρ.baseChange (algebraBaseMap F K)).restrict e.ψ.toBaseChangeIso.hom
  obtain ⟨P, hP⟩ := simultaneous_representatives hJ.baseChange_toAlgebraicClosure σ
  refine ⟨P, ?_⟩
  intro z
  let T := z.rep.a.torus
  let j : T.toGrp ⟶ J := z.rep.a.inclusion
  have hj : IsMaximalTorus j := z.rep.a.isMaximal
  have hjK := (maximalTorusBaseChange F K J T j hj.1 hj.2.1).mp hj
  let t := extendSection F T.toGrp K z.rep.t
  let t' := (LocalGroupIso.coverPointsEquiv T.toGrp (𝟙 Ω)).symm t
  obtain ⟨y, hy, d, hd⟩ := hP _ _ hjK t'
  refine ⟨LocalGroupIso.coverPointsEquiv J (𝟙 Ω) y, ?_, d, ?_⟩
  · have hc := (LocalGroupIso.coverPointsEquiv J (𝟙 Ω)).toMonoidHom.map_isConj hy
    have ht : LocalGroupIso.coverPointsEquiv J (𝟙 Ω)
        (t' ≫ ((GroupScheme.baseChange (Ω).hom).map j).hom.hom) =
        extendSection F J K z.rep.element := by
      rw [LocalGroupIso.coverPointsEquiv_comp, show LocalGroupIso.coverPointsEquiv T.toGrp
        (𝟙 Ω) t' = t from MulEquiv.apply_symm_apply _ _]
      exact Category.assoc _ _ _
    change IsConj (LocalGroupIso.coverPointsEquiv J (𝟙 Ω)
        (t' ≫ ((GroupScheme.baseChange (Ω).hom).map j).hom.hom)) _ at hc
    rw [ht] at hc
    exact (ConjClasses.mk_eq_mk_iff_isConj.mpr hc.symm).trans z.property.choose_spec
  · unfold σ at hd
    rw [MatrixRepresentation.rationalMatrix_restrict, matrix_projection, twist_projection] at hd
    exact hd

end StrongClassCompact

open StrongClassCompact in
/-- A compact adelic set meets the geometric adelic loci of only finitely many
strongly regular elliptic stable classes. -/
theorem strongClassCompactFiniteness : StrongClassCompactFinitenessStatement := by
  intro F _ _ J G _ _ e hJ hG C hC
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F G hG.isAffineHom inferInstance
  obtain ⟨S, hS, hpoly⟩ := finite_charpolys ρ C hC
  obtain ⟨P, hP⟩ := diagonal_representatives e hJ ρ
  let ψ := e.ψ.toFun (𝟙 _)
  let m := ρ.affineMatrix (CommAlgCat.of F (AlgebraicClosure F))
  let f := fun x => (m (ψ x)).val
  have hf : Function.Injective f := by
    let : Mono ρ.hom.hom.left := hρ.mono
    let : Mono ρ.hom.hom := Over.mono_of_mono_left _
    intro x y h
    apply ψ.injective
    apply (cancel_mono ρ.hom.hom).mp
    exact (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
      (CommAlgCat.of F (AlgebraicClosure F))).injective (Units.ext h)
  have hfin := (finite_diagonal P hS).preimage hf.injOn
  apply Set.Finite.of_finite_image (f := fun z : StrongClass F J => z.val) _
    (fun _ _ _ _ h => Subtype.ext h)
  refine (hfin.image ConjClasses.mk).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, hd⟩ := hP z
  refine ⟨x, ⟨hpoly (ψ x) ?_, hd⟩, hx⟩
  have he : ConjClasses.mk (ψ x) = e.image z :=
    congrArg (ConjClasses.map ψ.toMonoidHom) (hx.trans z.property.choose_spec.symm)
  rwa [he]

end Langlands.Stabilization.Elliptic
