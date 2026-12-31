import Langlands.Endoscopy.MW.WeylParametersProof

/-! # The rational Weyl group of a twisted Levi and pullback representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Endoscopy.Archimedean

open MW MW.LeviSpace

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

/-- The endomorphism Weyl set with its coset multiplication. -/
def RationalLeviWeyl (A : LeviSpace θ) := ↥(A.weyl A)

namespace RationalLeviWeyl

variable {A : LeviSpace θ}

/-- Underlying coset in the group of rational points. -/
def cosets (s : RationalLeviWeyl A) : Set (rationalPoints G) := (show ↥(A.weyl A) from s).val

theorem mem_weyl (s : RationalLeviWeyl A) : s.cosets ∈ A.weyl A :=
  (show ↥(A.weyl A) from s).property

theorem ext {s t : RationalLeviWeyl A} (h : s.cosets = t.cosets) : s = t :=
  Subtype.ext h

instance : Group (RationalLeviWeyl A) where
  mul s t := ⟨s.cosets * t.cosets, weyl_mul t.mem_weyl s.mem_weyl⟩
  one := ⟨↑A.points, by rw [← A.coset_one]; exact (A.coset_mem A 1).mpr A.transports_one⟩
  inv s := ⟨s.cosets⁻¹, by
    obtain ⟨g,hg,he⟩ := s.mem_weyl
    exact ⟨g⁻¹,hg.inv,by rw [he, hg.coset_inv]⟩⟩
  mul_assoc s t v := ext (mul_assoc s.cosets t.cosets v.cosets)
  one_mul s := by
    apply ext
    change (↑A.points : Set (rationalPoints G)) * s.cosets = s.cosets
    obtain ⟨_,hg,he⟩ := s.mem_weyl
    rw [he, hg.left_id]
  mul_one s := by
    apply ext
    change s.cosets * (↑A.points : Set (rationalPoints G)) = s.cosets
    obtain ⟨_,hg,he⟩ := s.mem_weyl
    rw [he, hg.right_id]
  inv_mul_cancel s := by
    apply ext
    change s.cosets⁻¹ * s.cosets = ↑A.points
    obtain ⟨_,hg,he⟩ := s.mem_weyl
    rw [he, hg.inv_mul]

instance : Finite (RationalLeviWeyl A) := (A.weyl_finite A).to_subtype

/-- Pullback uses a point of the inverse coset. -/
def IsSection (r : RationalLeviWeyl A → rationalPoints G) : Prop :=
  ∀ s, A.Transports A (r s) ∧ (s⁻¹).cosets = A.coset (r s)

end RationalLeviWeyl

open RationalLeviWeyl

/-- Representatives for pullback act consistently on larger Levis. Their
transporter cosets compose and are independent of the section. -/
def RationalLeviWeylStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} (A : LeviSpace θ),
    (∃ r : RationalLeviWeyl A → rationalPoints G, IsSection r) ∧
    ∀ r : RationalLeviWeyl A → rationalPoints G, IsSection r →
      r 1 ∈ A.points ∧
      (∀ s t, r (s * t) * (r t * r s)⁻¹ ∈ A.points) ∧
      ∀ B : LeviSpace θ, A.points ≤ B.points →
        B.Transports B (r 1) ∧ B.coset (r 1) = ↑B.points ∧
        (∀ (q : RationalLeviWeyl A → rationalPoints G), IsSection q →
          ∀ s, B.coset (r s) = B.coset (q s) ∧
            ∀ D : LeviSpace θ, B.Transports D (r s) ↔ B.Transports D (q s)) ∧
        ∀ (D E : LeviSpace θ) s t, B.Transports D (r s) → D.Transports E (r t) →
          B.Transports E (r (s * t)) ∧ B.coset (r (s * t)) = D.coset (r t) * B.coset (r s)

end Langlands.Endoscopy.Archimedean
