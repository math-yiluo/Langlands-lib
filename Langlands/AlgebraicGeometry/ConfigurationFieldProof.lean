import Langlands.AlgebraicGeometry.ConfigurationField
import Langlands.AlgebraicGeometry.IncidenceProjectionProof
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # A field of definition for a tuple on a smooth curve -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order
open scoped ENat

universe u

namespace Langlands.AlgebraicGeometry

/-- Form the relative power one factor at a time and record the point and its projections. -/
private theorem tuple_on_relative_power {B X S : Scheme.{u}} (f : X ⟶ B)
    [SmoothOfRelativeDimension 1 f] (s : S ⟶ B) (n : ℕ) (x : Fin n → (S ⟶ X))
    (hx : ∀ i, x i ≫ f = s) :
    ∃ (C : Scheme.{u}) (π : C ⟶ B) (_ : SmoothOfRelativeDimension n π)
      (v : S ⟶ C) (p : Fin n → (C ⟶ X)),
      v ≫ π = s ∧ (∀ i, p i ≫ f = π) ∧ ∀ i, v ≫ p i = x i := by
  induction n with
  | zero =>
    exact ⟨B, 𝟙 B, inferInstance, s, Fin.elim0, Category.comp_id _,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨C, π, hπ, v, p, hv, hp, hvp⟩ := ih (fun i => x i.succ) (fun i => hx i.succ)
    let w := pullback.lift v (x 0) (hv.trans (hx 0).symm)
    refine ⟨pullback π f, pullback.snd π f ≫ f,
      inferInstanceAs (SmoothOfRelativeDimension (n + 1) (pullback.snd π f ≫ f)),
      w, Fin.cons (pullback.snd π f) (fun i => pullback.fst π f ≫ p i), ?_, ?_, ?_⟩
    · simp only [w, pullback.lift_snd_assoc, hx]
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rw [Fin.cons_succ, Category.assoc, hp, pullback.condition]
    · intro i
      cases i using Fin.cases with
      | zero => exact pullback.lift_snd ..
      | succ i => simp only [w, Fin.cons_succ, pullback.lift_fst_assoc, hvp]

/-- Factor a geometric point through the spectrum of an algebraic closure of its residue field. -/
private theorem factor_geometric_point {C : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (v : Spec (.of Ω) ⟶ C) :
    ∃ (c : C) (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (φ : K →+* Ω)
      (j : Spec (.of K) ⟶ Spec (C.residueField c)),
      IsIntegralHom j ∧ Spec.map (CommRingCat.ofHom φ) ≫ j ≫ C.fromSpecResidueField c = v := by
  obtain ⟨⟨c, r⟩, hr⟩ := (Scheme.SpecToEquivOfField Ω C).symm.surjective v
  change Spec.map r ≫ C.fromSpecResidueField c = v at hr
  let alg := r.hom.toAlgebra
  let K := AlgebraicClosure (C.residueField c)
  let φ : K →ₐ[C.residueField c] Ω := IsAlgClosed.lift
  let ι : C.residueField c ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (algebraMap (C.residueField c) K)
  refine ⟨c, K, inferInstance, inferInstance, φ.toRingHom, Spec.map ι, ?_, ?_⟩
  · apply IsIntegralHom.SpecMap_iff.mpr
    exact (algebraMap_isIntegral_iff (R := C.residueField c) (A := K)).mpr inferInstance
  · have hι : ι ≫ CommRingCat.ofHom φ.toRingHom = r := by
      ext a
      exact φ.commutes a
    rw [← Spec.map_comp_assoc, hι, hr]

/-- The geometric fibre of the projection to the relative power is integral over the
ordinary fibre, by base change of `j`. Apply the incidence bound with identity evaluation. -/
private theorem coheight_of_configuration
    {A B C S : Scheme.{u}} [IsLocallyNoetherian A] (a : A ⟶ B) (n : ℕ) (π : C ⟶ B)
    [SmoothOfRelativeDimension n π] (c : C) (j : S ⟶ Spec (C.residueField c)) [IsIntegralHom j]
    (z : (pullback a (j ≫ C.fromSpecResidueField c ≫ π) : Scheme)) :
    coheight z ≤ coheight (pullback.fst a (j ≫ C.fromSpecResidueField c ≫ π) z) + (n : ℕ∞) := by
  let p := pullback.fst a π
  let q := pullback.snd a π
  let t := j ≫ C.fromSpecResidueField c ≫ π
  have hf : IsPullback (q.fiberι c ≫ p) (q.fiberToSpecResidueField c) a
      (C.fromSpecResidueField c ≫ π) :=
    (IsPullback.of_hasPullback q (C.fromSpecResidueField c)).paste_horiz
      (IsPullback.of_hasPullback a π)
  let g := hf.lift (pullback.fst a t) (pullback.snd a t ≫ j)
    (by rw [pullback.condition, Category.assoc])
  have hg : IsPullback g (pullback.snd a t) (q.fiberToSpecResidueField c) j :=
    (IsPullback.of_hasPullback a t).of_right' hf
  have : IsIntegralHom g := MorphismProperty.of_isPullback hg.flip inferInstance
  have hproj : g ≫ q.fiberι c ≫ p = pullback.fst a t := hf.lift_fst ..
  have h := incidenceProjection A _ C n p q c _ _ g (𝟙 _) z
  change coheight z ≤ coheight (pullback.fst a t z) + (n : ℕ∞)
  rw [← hproj]
  exact h.1.trans h.2.1

/-- Descend the marked points to an algebraically closed field, with a coheight
bound given by the number of points. -/
theorem configurationField : ConfigurationFieldStatement.{u} := by
  intro B X A f hf a hA Ω hΩ haΩ s n x hinj hx
  obtain ⟨C, π, hπ, v, p, hv, hp, hvp⟩ := tuple_on_relative_power f s n x hx
  obtain ⟨c, K, hK, haK, φ, j, hj, hφ⟩ := factor_geometric_point v
  let y := fun i => j ≫ C.fromSpecResidueField c ≫ p i
  have hy (i : Fin n) : Spec.map (CommRingCat.ofHom φ) ≫ y i = x i := by
    rw [← hvp, ← hφ, Category.assoc, Category.assoc]
  refine ⟨K, hK, haK, φ, j ≫ C.fromSpecResidueField c ≫ π, y, ?_, ?_, ?_, hy,
    coheight_of_configuration a n π c j⟩
  · rw [← hv, ← hφ, Category.assoc, Category.assoc]
  · intro i k hik
    apply hinj
    rw [← hy, ← hy k, hik]
  · intro i
    simp only [y, Category.assoc, hp]

end Langlands.AlgebraicGeometry
