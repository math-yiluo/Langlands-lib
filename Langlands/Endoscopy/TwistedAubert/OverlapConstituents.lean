import Langlands.Endoscopy.TwistedAubert.SupportOverlap
import Langlands.Representation.Filtration.QuasicuspidalVanishingProof
import Langlands.Representation.Filtration.SubquotientAlgebraProof
import Langlands.Representation.Smooth.RenardIrreducibleExistenceProof

/-! # Separation of intersections by irreducible subquotients -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.SupportExchange
open CategoryTheory SmoothRep

universe u v w
variable {H : Type w} [Group H] [TopologicalSpace H]
    {W A B : SmoothRep.{0,w,v} ℂ H}

/-- Two smooth representations have disjoint irreducible supports. -/
def Separated (A B : SmoothRep.{0,w,v} ℂ H) : Prop :=
  ∀ X : SmoothRep.{0,w,v} ℂ H, X.IsIrreducible → IsSubquotient X A → IsSubquotient X B → False

/-- Quotienting the common source by the sum of the kernels gives a
subquotient of each target. If the supports are disjoint this quotient vanishes. -/
theorem Separated.split (h : Separated A B) (f : W ⟶ A) (g : W ⟶ B) (x : W) :
    ∃ y : W, hom f y = 0 ∧ hom g (x-y) = 0 := by
  let S := (hom f).ker ⊔ (hom g).ker
  let Q := quotient W S
  let q : W ⟶ Q := mkQ W S
  have hk : S ≤ (hom q).ker := fun z hz => (Submodule.Quotient.mk_eq_zero _).mpr hz
  have hA := isSubquotient_of_ker_le f q (mkQ_surjective W S) (le_sup_left.trans hk)
  have hB := isSubquotient_of_ker_le g q (mkQ_surjective W S) (le_sup_right.trans hk)
  have hQ : Subsingleton Q := by
    by_contra! hnt
    obtain ⟨X,hX,hx⟩ := RenardIrreducibleExistence.exists_irreducible_subquotient Q
    exact h X hX (smoothSubquotientTransitivity ℂ H A Q X hx hA)
      (smoothSubquotientTransitivity ℂ H B Q X hx hB)
  have hx : x ∈ S.toSubmodule := (Submodule.Quotient.mk_eq_zero _).mp (hQ.elim (hom q x) 0)
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (show x ∈ (hom f).ker.toSubmodule ⊔
    (hom g).ker.toSubmodule from hx)
  exact ⟨y,hy,by rw [← he,add_sub_cancel_left]; exact hz⟩

variable {G : Type u} [Group G] {R : Rep.{v} ℂ G} {k : ℕ}
    {F : ObjectRepFiltration R k} {T : Module.End ℂ R} {i j : Fin k}

/-- Test the two grades on any pair of actions of a common group that are
intertwined by the operator on the ambient space. -/
theorem VanishingOverlap.of_separated (a b : H →* G) (hs : IsSmooth (R.ρ.comp a))
    (ht : ∀ h v, T (R.ρ (a h) v) = R.ρ (b h) (T v))
    (hi : IsSmooth ((F.gradedRepresentation i).ρ.comp a))
    (hj : IsSmooth ((F.gradedRepresentation j).ρ.comp b))
    (h : Separated (SmoothRep.of _ hi) (SmoothRep.of _ hj)) : VanishingOverlap F T i j := by
  let S : Subrepresentation (R.ρ.comp a) :=
    { toSubmodule := upper F i ⊓ (upper F j).comap T
      apply_mem_toSubmodule := by
        intro g x hx
        refine ⟨(F.subrepresentation i.succ).apply_mem_toSubmodule (a g) hx.1,?_⟩
        change T (R.ρ (a g) x) ∈ upper F j
        rw [ht]
        exact (F.subrepresentation j.succ).apply_mem_toSubmodule (b g) hx.2 }
  let I := subrepresentation (SmoothRep.of _ hs) S
  let p : I →ₗ[ℂ] upper F i := S.toSubmodule.subtype.codRestrict _ (fun z => z.property.1)
  let q : I →ₗ[ℂ] upper F j :=
    (T.comp S.toSubmodule.subtype).codRestrict _ (fun z => z.property.2)
  let f : I ⟶ SmoothRep.of _ hi := ofHom
    { toLinearMap := (F.gradedProjection i).hom.toLinearMap.comp p
      isIntertwining' := fun g => LinearMap.ext fun x =>
        (F.gradedProjection i).hom.isIntertwining _ _ (a g) (p x) }
  let g : I ⟶ SmoothRep.of _ hj := ofHom
    { toLinearMap := (F.gradedProjection j).hom.toLinearMap.comp q
      isIntertwining' := fun g => LinearMap.ext fun x => by
        have he : q (I.representation g x) = (F.subrepresentation j.succ).toRepresentation
            (b g) (q x) := Subtype.ext (ht g x.val)
        change (F.gradedProjection j).hom (q (I.representation g x)) = _
        rw [he]
        exact (F.gradedProjection j).hom.isIntertwining _ _ (b g) (q x) }
  intro x hx ht'
  let z : I := ⟨x,hx,ht'⟩
  obtain ⟨y,hy,hy'⟩ := h.split f g z
  exact ⟨y.val,(F.gradedProjection_eq_zero_iff i (p y)).mp hy,
    (F.gradedProjection_eq_zero_iff j (q (z-y))).mp hy'⟩

end Langlands.Endoscopy.TwistedAubert.SupportExchange
