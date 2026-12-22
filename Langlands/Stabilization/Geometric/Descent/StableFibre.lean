import Langlands.GroupScheme.GeometricConjugacyInjection
import Langlands.GroupScheme.GaloisPointRationalTower
import Langlands.GroupScheme.GaloisPointTransitivity
import Langlands.Stabilization.Geometric.Descent.RationalClasses
import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizer
import Langlands.Stabilization.Geometric.Descent.StableConjugacy
import Mathlib.Algebra.BigOperators.Finprod

/-! # Semisimple stable lifts to a fixed global component -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme hiding geometricPoint
open GroupScheme.GaloisPointComparison GroupScheme.GaloisPoint
open TwistedElliptic (Geom geometricPoint)

section Field

variable {F K : Type u} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
    {C : Component F} {B : Component K} (l : ComponentLocalization C B)

private theorem comparison (x : C.points) :
    coefficientBaseChangeEquiv F K (AlgebraicClosure K) C.G
      (geomMap l.iso.inv (geometricPoint (l.onPoints x))) =
      extend F (AlgebraicClosure K) C.G (rationalCoeffEquiv F C.G x) := by
  let := C.reductive.isAffineHom
  have : IsAffine C.G.X.left := isAffine_of_isAffineHom C.G.X.hom
  have he : rationalPoints.map l.iso.inv (l.onPoints x) = rationalExtend F K C.G x := by
    change (rationalExtend F K C.G x ≫ l.iso.hom.hom.hom) ≫ l.iso.inv.hom.hom = _
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  rw [← geometricPoint_map, he, geometricPoint, coefficientBaseChangeEquiv_extend,
    coefficientBaseChangeEquiv_rationalCoeffEquiv, baseChangeCoeffEquiv_rationalExtend,
    relativeExtend_extend]

/-- A single extension field detects geometric conjugacy of rational representatives
through the specified component isomorphism. -/
theorem geometric_conjugacy_of_local {x y : C.points}
    (h : IsConj (geometricPoint (l.onPoints x)) (geometricPoint (l.onPoints y))) :
    IsConj (geometricPoint x) (geometricPoint y) := by
  let := C.reductive.smooth
  let e : AlgebraicClosure F →ₐ[F] AlgebraicClosure K := IsAlgClosed.lift
  have hh := (coefficientBaseChangeEquiv F K (AlgebraicClosure K) C.G).toMonoidHom.map_isConj
    ((geomMap l.iso.inv).map_isConj h)
  simp only [MulEquiv.coe_toMonoidHom, comparison] at hh
  have hmap (z : C.points) : C.G.affinePointMap (CommAlgCat.ofHom e) (geometricPoint z) =
      extend F (AlgebraicClosure K) C.G (rationalCoeffEquiv F C.G z) := by
    unfold geometricPoint extend
    rw [← MonoidHom.comp_apply, ← affinePointMap_comp]
    have he : CommAlgCat.ofHom (Algebra.ofId F (AlgebraicClosure F)) ≫ CommAlgCat.ofHom e =
        CommAlgCat.ofHom (Algebra.ofId F (AlgebraicClosure K)) := by
      ext
    rw [he]
  apply ConjClasses.mk_eq_mk_iff_isConj.mp
  apply conjClassesMap_injective_of_isAlgClosed F C.G (AlgebraicClosure F)
    (CommAlgCat.of F (AlgebraicClosure K)) (CommAlgCat.ofHom e)
  change ConjClasses.mk (C.G.affinePointMap (CommAlgCat.ofHom e) (geometricPoint x)) =
    ConjClasses.mk (C.G.affinePointMap (CommAlgCat.ofHom e) (geometricPoint y))
  rw [hmap, hmap]
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr hh

end Field

variable {F : Type u} [Field F] [NumberField F] (Q : GlobalKGroup F)
    (S : Finset (Place F)) (i : Q.Index) (x : Q.ComponentPoints S (Q.indices S i))

/-- A representative of a stable semisimple lift must match at every place of `S`. -/
def StableLiftAt (s : (Q.component i).points) : Prop :=
  (Q.component i).Semisimple s ∧ ∀ v : S,
    StableConjugate ((Q.localGroup v.val).component (Q.indices S i v)).reductive
      (Q.rationalAt S i s v) (x v)

/-- The outer indices of (1.9) in a fixed component, recorded by the sets of
rational points stably conjugate to matching semisimple representatives. -/
abbrev StableFibre := {d : Set (Q.component i).points // ∃ s, StableLiftAt Q S i x s ∧
  d = {t | StableConjugate (Q.component i).reductive s t}}

variable {Q S i x}

theorem StableLiftAt.geometric (hS : S.Nonempty) {s t : (Q.component i).points}
    (hs : StableLiftAt Q S i x s) (ht : StableLiftAt Q S i x t) :
    IsConj (geometricPoint s) (geometricPoint t) := by
  obtain ⟨v, hv⟩ := hS
  exact geometric_conjugacy_of_local ((Q.localization v).component i)
    ((hs.2 ⟨v, hv⟩).geometric.trans (ht.2 ⟨v, hv⟩).geometric.symm)

theorem stableFibre_subsingleton_of_connected (hS : S.Nonempty)
    (hc : ∀ a, StableLiftAt Q S i x a →
      IsConnectedReductive (fullCentralizer (Q.component i).reductive a).group) :
    Subsingleton (StableFibre Q S i x) := by
  constructor
  rintro ⟨_, s, hs, rfl⟩ ⟨_, t, ht, rfl⟩
  have hst := StableLiftAt.geometric hS hs ht
  apply Subtype.ext
  ext z
  simp only [Set.mem_ofPred_eq, stableConjugate_iff_isConj _ s z (hc s hs),
    stableConjugate_iff_isConj _ t z (hc t ht)]
  exact ⟨hst.symm.trans, hst.trans⟩

/-- Uniqueness of the lift in the simply connected derived case, conditional
only on the semisimple centralizer theorem. -/
theorem stableFibre_subsingleton (hss : SemisimpleCentralizerStatement.{u})
    (hS : S.Nonempty) (hQ : Q.toMultipleGroup.SimplyConnectedDerived) :
    Subsingleton (StableFibre Q S i x) :=
  stableFibre_subsingleton_of_connected hS fun a ha =>
    (hss F _ (Q.component i).reductive a ((Component.semisimple_iff _ _).mp ha.1)).2 (hQ i)

theorem stableFibre_isEmpty_iff : IsEmpty (StableFibre Q S i x) ↔ ¬ ∃ s, StableLiftAt Q S i x s := by
  constructor
  · rintro h ⟨s, hs⟩
    exact h.false ⟨_, s, hs, rfl⟩
  · intro h
    exact ⟨fun d => h (by obtain ⟨s, hs, _⟩ := d.property; exact ⟨s, hs⟩)⟩

theorem stableFibre_sum_of_no_lift (hn : ¬ ∃ s, StableLiftAt Q S i x s)
    (f : StableFibre Q S i x → ℂ) : ∑ᶠ d, f d = 0 := by
  have := stableFibre_isEmpty_iff.mpr hn
  exact finsum_of_isEmpty f

theorem stableFibre_sum_of_lift (hss : SemisimpleCentralizerStatement.{u})
    (hS : S.Nonempty) (hQ : Q.toMultipleGroup.SimplyConnectedDerived)
    (f : StableFibre Q S i x → ℂ) (d : StableFibre Q S i x) : ∑ᶠ b, f b = f d :=
  finsum_eq_single f d fun b hb =>
    (hb ((stableFibre_subsingleton hss hS hQ).elim b d)).elim

end Langlands.Stabilization.Geometric.Descent
