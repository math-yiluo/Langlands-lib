import Langlands.Endoscopy.Rigid.Global.DivisorTransition

/-! # Localization of rigid cocharacters

The orbit sum in Kaletha, *Global rigid inner forms*, §3.7, Lemma 3.7.2.
Only the distinguished coefficient can lie outside the smaller group on the
orbit in question, so the translator at that point is normalized to one.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CocharacterData

open Finsupp

universe u v w w'

variable {Γ : Type u} [Group Γ] {Y : Type v} [AddCommGroup Y]
  {X : Type w} [MulAction Γ X] {X' : Type w'} [MulAction Γ X'] (C : CocharacterData Γ Y)

/-- Augmentation of the smaller group by the stabilizer of a chosen lift. -/
def augmentationAt (a : X) : Submodule ℤ Y :=
  Submodule.span ℤ {d | ∃ (σ : Γ) (y : Y), σ • a = a ∧ y ∈ C.inner ∧ d = C.act σ y - y}

/-- Local cocharacters before taking torsion. -/
abbrev LocalPlus (a : X) := Y ⧸ C.augmentationAt a

/-- Torsion in the local cocharacter quotient. -/
abbrev LocalTor (a : X) := ↥(Submodule.torsion ℤ (C.LocalPlus a))

theorem mk_act_eq {a : X} {σ : Γ} (hσ : σ • a = a) {y : Y} (hy : y ∈ C.inner) :
    (C.augmentationAt a).mkQ (C.act σ y) = (C.augmentationAt a).mkQ y := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨σ, y, hσ, hy, rfl⟩

theorem transport_eq {a x : X} {σ τ : Γ} (hσ : σ • x = a) (hτ : τ • x = a)
    {y : Y} (hy : y ∈ C.inner) :
    (C.augmentationAt a).mkQ (C.act σ y) = (C.augmentationAt a).mkQ (C.act τ y) := by
  have he : (σ * τ⁻¹) • a = a := by rw [mul_smul, ← hτ, inv_smul_smul, hσ, hτ]
  have h := C.mk_act_eq he (C.stable τ _ hy)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right] at h
  exact h

/-- A choice of transporters toward a fixed position, normalized there.
The values outside its orbit do not enter the sum. -/
structure Transporters (Γ : Type u) [Group Γ] {X : Type w} [MulAction Γ X] (a : X) where
  toGroup : X → Γ
  one : toGroup a = 1
  hit : ∀ x, (∃ σ : Γ, σ • x = a) → toGroup x • x = a

namespace Transporters

open Classical in
/-- One choice, using the identity at the distinguished position. -/
def choose (Γ : Type u) [Group Γ] {X : Type w} [MulAction Γ X] (a : X) : Transporters Γ a where
  toGroup x := if x = a then 1 else if h : ∃ σ : Γ, σ • x = a then h.choose else 1
  one := ite_eq_left rfl
  hit x h := by
    by_cases hx : x = a
    · subst x
      simp
    · rw [ite_eq_right hx, dite_eq_left h]
      exact h.choose_spec

end Transporters

variable {a : X}

open Classical in
/-- Contribution of the coefficient at `x` to the localization at `a`. -/
def term (r : Transporters Γ a) (x : X) : Y →ₗ[ℤ] C.LocalPlus a :=
  if ∃ σ : Γ, σ • x = a then (C.augmentationAt a).mkQ.comp (C.act (r.toGroup x)) else 0

theorem term_self (r : Transporters Γ a) (y : Y) :
    C.term r a y = (C.augmentationAt a).mkQ y := by
  rw [term, ite_eq_left (show ∃ σ : Γ, σ • a = a from ⟨1, one_smul _ _⟩),
    LinearMap.comp_apply, r.one, map_one]
  rfl

theorem term_of_hit (r : Transporters Γ a) {x : X} {σ : Γ} (h : σ • x = a)
    {y : Y} (hy : y ∈ C.inner) : C.term r x y = (C.augmentationAt a).mkQ (C.act σ y) := by
  have hx : ∃ τ : Γ, τ • x = a := ⟨σ, h⟩
  rw [term, ite_eq_left hx, LinearMap.comp_apply]
  exact C.transport_eq (r.hit x hx) h hy

theorem term_of_miss (r : Transporters Γ a) {x : X} (h : ¬∃ σ : Γ, σ • x = a) (y : Y) :
    C.term r x y = 0 := by rw [term, ite_eq_right h, LinearMap.zero_apply]

theorem term_smul (r : Transporters Γ a) (σ : Γ) (x : X) {y : Y} (hy : y ∈ C.inner) :
    C.term r (σ • x) (C.act σ y) = C.term r x y := by
  by_cases hx : ∃ τ : Γ, τ • x = a
  · obtain ⟨τ, hτ⟩ := hx
    have he : (τ * σ⁻¹) • σ • x = a := by rw [mul_smul, inv_smul_smul, hτ]
    rw [C.term_of_hit r he (C.stable σ y hy), C.term_of_hit r hτ hy,
      ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
  · have he : ¬∃ τ : Γ, τ • σ • x = a := by
      rintro ⟨τ, hτ⟩
      exact hx ⟨τ * σ, by rw [mul_smul, hτ]⟩
    rw [C.term_of_miss r he, C.term_of_miss r hx]

/-- Localization on the ambient quotient of divisors. -/
def orbitSum (r : Transporters Γ a) : ((X →₀ Y) ⧸ C.relations X) →ₗ[ℤ] C.LocalPlus a :=
  (C.relations X).liftQ (lsum ℤ (C.term r)) (by
    apply Submodule.span_le.mpr
    rintro d ⟨σ, x, y, hy, hd⟩
    have h (z : X) : lsum ℤ (C.term r) (C.delta σ z y) = 0 := by
      rw [delta_apply, map_sub, lsum_single, lsum_single, C.term_smul r σ z hy, sub_self]
    change lsum ℤ (C.term r) d = 0
    rcases hd with ⟨z, rfl⟩ | ⟨_, rfl⟩
    · rw [map_sub, h, h, sub_zero]
    · exact h x)

variable {D : Set X}

/-- The chosen lift is the only distinguished position on its orbit. -/
def IsSeparated (Γ : Type u) [Group Γ] {X : Type w} [MulAction Γ X] (D : Set X) (a : X) : Prop :=
  ∀ x ∈ D, ∀ σ : Γ, σ • x = a → x = a

/-- The cocharacter map at a position. -/
def localize (D : Set X) (r : Transporters Γ a) : C.plus D →ₗ[ℤ] C.LocalPlus a :=
  (C.orbitSum r).comp (C.plus D).subtype

theorem localize_class (r : Transporters Γ a) (f : X →₀ Y) (hf : f ∈ C.numerator D) :
    C.localize D r (C.divisorClass D f hf) = ∑ x ∈ f.support, C.term r x (f x) := rfl

theorem localize_eq (ha : IsSeparated Γ D a) (r r' : Transporters Γ a) :
    C.localize D r = C.localize D r' := by
  apply LinearMap.ext
  rintro ⟨_, f, hf, rfl⟩
  change C.localize D r (C.divisorClass D f hf) = C.localize D r' (C.divisorClass D f hf)
  rw [localize_class, localize_class]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ∃ σ : Γ, σ • x = a
  · obtain ⟨σ, hσ⟩ := hx
    by_cases hd : x ∈ D
    · rw [ha x hd σ hσ, term_self, term_self]
    · rw [C.term_of_hit r hσ (hf.2 x hd), C.term_of_hit r' hσ (hf.2 x hd)]
  · rw [term_of_miss _ _ hx, term_of_miss _ _ hx]

/-- Localization on torsion with a fixed normalized choice of transporters. -/
def localizeTor (D : Set X) (a : X) : C.PlusTor D →ₗ[ℤ] C.LocalTor a :=
  onTorsion (C.localize D (Transporters.choose Γ a))

variable {C} {s : X → X'} {D' : Set X'}

theorem RespectsAction.augmentationAt_le (hs : C.RespectsAction s) (a : X) :
    C.augmentationAt a ≤ C.augmentationAt (s a) := by
  apply Submodule.span_le.mpr
  rintro d ⟨σ, y, hσ, hy, rfl⟩
  obtain ⟨κ, hk, he⟩ := hs σ a
  refine Submodule.subset_span ⟨κ * σ, y, by rw [mul_smul, he, hσ], hy, ?_⟩
  rw [map_mul, hk, one_mul]

/-- Comparison of stabilizer quotients induced by the identity on coefficients. -/
def localTransition (hs : C.RespectsAction s) (a : X) :
    C.LocalPlus a →ₗ[ℤ] C.LocalPlus (s a) :=
  (C.augmentationAt a).mapQ (C.augmentationAt (s a)) LinearMap.id
    (fun _ h => hs.augmentationAt_le a h)

theorem localize_shriek (hs : C.RespectsAction s) (hd : Set.MapsTo s D D')
    (ha : IsSeparated Γ D a)
    (href : ∀ x, (∃ σ : Γ, σ • s x = s a) → ∃ σ : Γ, σ • x = a)
    (r : Transporters Γ a) (r' : Transporters Γ (s a)) :
    (C.localize D' r').comp (shriek hs hd) = (localTransition hs a).comp (C.localize D r) := by
  apply LinearMap.ext
  rintro ⟨_, f, hf, rfl⟩
  change lsum ℤ (C.term r') (lmapDomain Y ℤ s f) =
    localTransition hs a (lsum ℤ (C.term r) f)
  have hsum : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
  rw [← hsum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lmapDomain_apply, mapDomain_single, lsum_single, lsum_single]
  by_cases hx : ∃ σ : Γ, σ • x = a
  · obtain ⟨σ, hσ⟩ := hx
    by_cases hD : x ∈ D
    · rw [ha x hD σ hσ, term_self, term_self]
      rfl
    · obtain ⟨κ, hk, he⟩ := hs σ x
      have he' : (κ * σ) • s x = s a := by rw [mul_smul, he, hσ]
      rw [C.term_of_hit r' he' (hf.2 x hD), C.term_of_hit r hσ (hf.2 x hD),
        map_mul, hk, one_mul]
      rfl
  · rw [C.term_of_miss r' (mt (href x) hx), C.term_of_miss r hx, map_zero]

end Langlands.Endoscopy.Rigid.Global.CocharacterData
