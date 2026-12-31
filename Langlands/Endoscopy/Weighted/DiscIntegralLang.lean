import Langlands.Endoscopy.Weighted.CyclicDiscLoops
import Langlands.GroupScheme.Dynamic.BaseConnectedProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.LangGroupScheme
import Langlands.GroupScheme.Lie.AdicLangLifting
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.Ngo.Hitchin.DiscCompletion

/-! # The Lang equation for positive loops of a smooth affine model -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

namespace Langlands.Endoscopy.Weighted.CyclicDisc

section Lift
variable {R : CommRingCat.{u}} [IsLocalRing R] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- Use a concrete residue algebra in the adic Lang lifting criterion. -/
theorem liftLang (q : A →ₐ[R] B) (hq : Function.Surjective q) {π : A}
    (hπ : RingHom.ker q = Ideal.span {π}) [IsAdicComplete (Ideal.span {π}) A]
    (s : A →ₐ[R] A) (hs : s π = π) (t : B →ₐ[R] B) (ht : ∀ x, t (q x) = q (s x))
    (hl : LangSurjective (Lie.affineMap G t)) (ha : Function.Surjective (fun b => t b - b)) :
    LangSurjective (Lie.affineMap G s) := by
  let I := RingHom.ker q
  let e : (A ⧸ I) ≃ₐ[R] B := Ideal.quotientKerAlgEquivOfSurjective hq
  let f := e.symm.toAlgHom.comp (t.comp e.toAlgHom)
  have : IsAdicComplete I A := by unfold I; rw [hπ]; infer_instance
  apply Lie.langSurjective_of_adic_principal I G hπ s hs f
  · ext x
    change e.symm (t (q x)) = Ideal.Quotient.mk I (s x)
    rw [ht]
    exact e.symm_apply_apply (Ideal.Quotient.mk I (s x))
  · intro a
    obtain ⟨b,hb⟩ := hl (Lie.affineMap G e.toAlgHom a)
    refine ⟨Lie.affineMap G e.symm.toAlgHom b,?_⟩
    have he (z : Lie.AffinePoints G B) :
        Lie.affineMap G f (Lie.affineMap G e.symm.toAlgHom z) =
          Lie.affineMap G e.symm.toAlgHom (Lie.affineMap G t z) := by
      have hf : f.comp e.symm.toAlgHom = e.symm.toAlgHom.comp t := by
        ext x
        change e.symm (t (e (e.symm x))) = _
        rw [e.apply_symm_apply]
        rfl
      rw [← Lie.affineMap_comp,hf,Lie.affineMap_comp]
    rw [he,← map_inv,← map_mul,hb,← Lie.affineMap_comp]
    have hid : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id R (A ⧸ I) := by
      ext x
      exact e.symm_apply_apply x
    rw [hid,Lie.affineMap_id]
  · intro b
    obtain ⟨x,hx⟩ := ha (e b)
    refine ⟨e.symm x,e.injective ?_⟩
    change e (e.symm (t (e (e.symm x))) - e.symm x) = e b
    rw [map_sub,e.apply_symm_apply,e.apply_symm_apply]
    exact hx

end Lift

variable (K Ω : Type u) [Field K] [Finite K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- The special fibre at the origin of the formal disc. -/
abbrev origin (G : GroupScheme (Spec (.of (PowerSeries (CommRingCat.of K))))) :=
  (baseChange (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K))))).obj G

omit [Finite K] in
private theorem additive_lang [Fintype K] :
    Function.Surjective (fun b : Ω => FiniteField.frobeniusAlgHom K Ω b - b) := by
  intro b
  let f : Polynomial Ω := Polynomial.X ^ Fintype.card K - Polynomial.X - Polynomial.C b
  have hf : 0 < f.natDegree := by
    unfold f
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_X_pow]
      exact Fintype.card_pos
    · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
      exact Fintype.one_lt_card
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root f
    (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hf))
  exact ⟨y,sub_eq_zero.mp (by simpa [f,Polynomial.IsRoot] using hy)⟩

variable (G : GroupScheme (Spec (.of (PowerSeries (CommRingCat.of K)))))
    [Smooth G.X.hom] [IsAffineHom G.X.hom] [ConnectedSpace (origin K G).X.left]

omit [Finite K] in
theorem arithmetic_lang [Fintype K] :
    LangSurjective ((positive G).map (CommAlgCat.ofHom (FiniteField.frobeniusAlgHom K Ω))) := by
  let : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
  let : Algebra (PowerSeries K) Ω :=
    ((algebraMap K Ω).comp PowerSeries.constantCoeff).toAlgebra
  let : IsScalarTower (PowerSeries K) K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let q : PowerSeries Ω →ₐ[PowerSeries K] Ω :=
    { __ := PowerSeries.constantCoeff
      commutes' := fun a => by
        change PowerSeries.constantCoeff (PowerSeries.map (algebraMap K Ω) a) =
          algebraMap K Ω (PowerSeries.constantCoeff a)
        simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map] }
  have hq : Function.Surjective q := PowerSeries.constantCoeff_surj
  have hπ : RingHom.ker q = Ideal.span {PowerSeries.X} := by
    ext a
    rw [RingHom.mem_ker,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
    rfl
  let t := FiniteField.frobeniusAlgHom K Ω
  let s := discMap (k := CommRingCat.of K) (CommAlgCat.ofHom t)
  have hs : s PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
  have ht (x : PowerSeries Ω) : (t.restrictScalars (PowerSeries K)) (q x) = q (s x) := by
    change t (PowerSeries.constantCoeff x) =
      PowerSeries.constantCoeff (PowerSeries.map t.toRingHom x)
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map]
    rfl
  apply liftLang G q hq hπ s hs (t.restrictScalars (PowerSeries K)) ht _ (additive_lang K Ω)
  let j := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K)))
  let : Smooth (origin K G).X.hom := DynamicBaseSmoothConnected.smooth_baseChange j
  let : IsAffineHom (origin K G).X.hom := DynamicBaseSmoothConnected.isAffineHom_baseChange j
  let e := Lie.affineBaseChangeEquiv (PowerSeries K) K G Ω
  intro a
  obtain ⟨g,hg⟩ := FiniteFieldTorsorPoint.exists_eq_inv_mul_frobenius (origin K G) Ω (e.symm a)
  rw [FiniteFieldTorsorPoint.ringTestMap_eq_algSpec_map] at hg
  let g' : Lie.AffinePoints (origin K G) Ω := g
  have he : e.symm a = g'⁻¹ * Lie.affineMap (origin K G) t g' := hg
  refine ⟨e g',?_⟩
  rw [← Lie.affineBaseChangeEquiv_naturality,← map_inv,← map_mul]
  exact (congrArg e he.symm).trans (e.apply_symm_apply a)

variable [Algebra.IsAlgebraic K Ω]

/-- Geometric Frobenius has a surjective Lang map on positive loops. -/
theorem residue_lang : LangSurjective ((positive G).map (residueFrob K Ω)) := by
  let := Fintype.ofFinite K
  let f := CommAlgCat.ofHom (FiniteField.frobeniusAlgHom K Ω)
  have hf : f ≫ residueFrob K Ω = 𝟙 _ := by
    ext x
    change FiniteField.geometricFrobenius K Ω (x ^ Fintype.card K) = x
    rw [FiniteField.geometricFrobenius_eq_iff,Fintype.card_eq_nat_card]
  intro a
  obtain ⟨b,hb⟩ := arithmetic_lang K Ω G a⁻¹
  refine ⟨(positive G).map f b,?_⟩
  have h := congrArg (positive G).map hf
  rw [(positive G).map_comp,(positive G).map_id] at h
  have he : (positive G).map (residueFrob K Ω) ((positive G).map f b) = b :=
    ConcreteCategory.congr_hom h b
  rw [he]
  simpa only [mul_inv_rev,inv_inv] using congrArg Inv.inv hb

end Langlands.Endoscopy.Weighted.CyclicDisc
