import Langlands.Ngo.Counting.PeriodicPoints
import Langlands.Ngo.Counting.PeriodicFieldProof

/-! # Coefficient descent for affine group points -/

namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj
open IntermediateField Function Endoscopy.TwistedConjugacy GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology

universe u

section Coefficients

variable {F K E : Type u} [Field F] [Field K] [Algebra F K] [Field E] [Algebra F E]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

private lemma map_coordinates (j : K →ₐ[F] E) (p : G.affinePoints (CommAlgCat.of F K))
    (a : AffineCoordinateRing F G.X) :
    coordinates F G E (G.affinePointMap (CommAlgCat.ofHom j) p) a =
      j (coordinates F G K p a) := by
  rw [coordinates_apply, coordinates_apply]
  exact G.affinePointEvaluation_map (CommAlgCat.ofHom j) p a

private lemma injective_map (j : K →ₐ[F] E) :
    Injective (G.affinePointMap (CommAlgCat.ofHom j)) := by
  intro p q h
  apply (coordinates F G K).injective
  ext a
  have he := congrArg (fun x => coordinates F G E x a) h
  rw [map_coordinates, map_coordinates] at he
  exact j.injective he

private lemma lift_point (j : K →ₐ[F] E) (x : G.affinePoints (CommAlgCat.of F E))
    (h : ∀ a, ∃ k, j k = coordinates F G E x a) :
    ∃ p : G.affinePoints (CommAlgCat.of F K), G.affinePointMap (CommAlgCat.ofHom j) p = x := by
  let e := AlgEquiv.ofInjective j j.injective
  let f := (coordinates F G E x).codRestrict j.range h
  refine ⟨(coordinates F G K).symm (e.symm.toAlgHom.comp f), ?_⟩
  apply (coordinates F G E).injective
  ext a
  rw [map_coordinates, Equiv.apply_symm_apply]
  exact congrArg Subtype.val (e.apply_symm_apply (f a))

private lemma fixed_point_equiv (I : Subgroup Gal(K/F)) :
    let U := fixedField I
    let A := fixedGroup I (G.affinePoints (CommAlgCat.of F K))
    ∃ e : G.affinePoints (CommAlgCat.of F U) ≃* A,
      ∀ p, (e p).val = G.affinePointMap (CommAlgCat.ofHom U.val) p := by
  intro U A
  let i := G.affinePointMap (CommAlgCat.ofHom U.val)
  have hi (p) : i p ∈ A := by
    intro g
    apply (coordinates F G K).injective
    ext a
    change coordinates F G K (conjugate F K G g.val (i p)) a = _
    rw [coordinates_conjugate, map_coordinates]
    exact (mem_fixedField_iff I _).mp (coordinates F G U p a).property g.val g.property
  let e := i.codRestrict A hi
  have hinj : Injective e := fun _ _ he => injective_map G U.val (congrArg Subtype.val he)
  have hsurj : Surjective e := by
    intro x
    have h (a : AffineCoordinateRing F G.X) : coordinates F G K x.val a ∈ U := by
      rw [mem_fixedField_iff]
      intro g hg
      rw [← coordinates_conjugate]
      exact congrArg (fun p => coordinates F G K p a) (x.property ⟨g, hg⟩)
    obtain ⟨p, hp⟩ := lift_point G U.val x.val (fun a => ⟨⟨_, h a⟩, rfl⟩)
    exact ⟨p, Subtype.ext hp⟩
  exact ⟨MulEquiv.ofBijective e ⟨hinj, hsurj⟩, fun _ => rfl⟩

end Coefficients

/-- Descent to the fixed field gives the unique coefficient comparison.
Periodicity can then be tested on individual coordinates. -/
theorem periodicPoints : PeriodicPointsStatement.{u} := by
  intro F K _ _ _ _ I _ Fr hFr U E _ _ j σ hj hfix G _ A R s
  obtain ⟨e, he⟩ := fixed_point_equiv G I
  let g := G.affinePointMap (CommAlgCat.ofHom j)
  let J : A →* R := g.comp e.symm.toMonoidHom
  have hp (a : A) : G.affinePointMap (CommAlgCat.ofHom U.val) (e.symm a) = a.val :=
    (he (e.symm a)).symm.trans (congrArg Subtype.val (e.apply_symm_apply a))
  refine ⟨J, ⟨fun a => ⟨e.symm a, hp a, rfl⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact (injective_map G j).comp e.symm.injective
  · intro x n hn hx
    have h (a : AffineCoordinateRing F G.X) : ∃ u, j u = coordinates F G E x a := by
      have hs (m : ℕ) : coordinates F G E (s^[m] x) a = σ^[m] (coordinates F G E x a) := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [iterate_succ_apply', iterate_succ_apply', ← ih]
          exact coordinates_conjugate F E G σ _ a
      have hx' : IsPeriodicPt σ n (coordinates F G E x a) :=
        (hs n).symm.trans (congrArg (fun p => coordinates F G E p a) hx)
      obtain ⟨u, hu, _⟩ := (periodicField F K I Fr hFr E j σ hj hfix n hn _).mp hx'
      exact ⟨u, hu⟩
    obtain ⟨p, hp'⟩ := lift_point G j x h
    refine ⟨e p, ?_⟩
    change g (e.symm (e p)) = x
    rw [e.symm_apply_apply]
    exact hp'
  · intro ρ hρ a
    have hc (x : A) (b : AffineCoordinateRing F G.X) :
        (coordinates F G U (e.symm x) b).val = coordinates F G K x.val b :=
      (map_coordinates G U.val (e.symm x) b).symm.trans
        (congrArg (fun p => coordinates F G K p b) (hp x))
    apply (coordinates F G E).injective
    ext b
    change coordinates F G E (g (e.symm (ρ a))) b =
      coordinates F G E (conjugate F E G σ (g (e.symm a))) b
    rw [coordinates_conjugate, map_coordinates, map_coordinates, ← hj]
    apply congrArg j
    apply Subtype.ext
    rw [hc, hρ]
    refine (coordinates_conjugate F K G Fr a.val b).trans ?_
    rw [← hc]
    exact (Fr.restrictNormal_commutes U _).symm
  · intro J' hJ'
    apply MonoidHom.ext
    intro a
    obtain ⟨p, h, h'⟩ := hJ'.1 a
    have hpa := injective_map G U.val (h.trans (hp a).symm)
    rw [← h', hpa]
    rfl

end Langlands.Ngo.Counting
