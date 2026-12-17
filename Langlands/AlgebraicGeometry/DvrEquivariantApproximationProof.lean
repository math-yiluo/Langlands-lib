import Langlands.AlgebraicGeometry.DvrEquivariantApproximation
import Langlands.AlgebraicGeometry.LocalFiniteFlatIsoProof
import Langlands.AlgebraicGeometry.DvrFiniteFlatLiftingProof

/-! # Equivariant approximation for finite flat families over a complete DVR: proof

`dvrEquivariantApproximation` proves `DvrEquivariantApproximationStatement`. It applies
`of_lifting`, which deduces the statement from `DvrFiniteFlatLiftingStatement` and
`LocalFiniteFlatIsoStatement`, to the Library proofs of these two statements. The lift of the
canonical comparison on a thickening of the perturbed cover gives a map over the base,
which is an isomorphism because it is the canonical comparison on the closed fibre.
Uniqueness of lifts, applied to the product of the acting scheme with the perturbed
cover, makes it equivariant, and base change along an arbitrary map gives the
compatible comparisons over every further base. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace Langlands.AlgebraicGeometry.DvrEquivariantApproximation

open AdicAffinePoints

/-! ### Thickenings -/

/-- A map factoring through a thickening factors through every larger thickening. -/
theorem factorsModPow_mono {R : Type u} [CommRing R] (I : Ideal R) {j k : ℕ} (hjk : j ≤ k)
    {Z : Scheme.{u}} {r : Z ⟶ Spec (CommRingCat.of R)} (h : FactorsModPow I j r) :
    FactorsModPow I k r := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    obtain ⟨β, hβ⟩ := ih
    exact ⟨β ≫ transition I k, by rw [Category.assoc, transition_quotientMap, hβ]⟩

/-! ### Restriction of covers -/

section Restrict

variable {T C B D : Scheme.{u}} {π : T ⟶ C}

@[reassoc (attr := simp)]
theorem restrictCover_fst (a : B ⟶ C) (r : D ⟶ B) :
    restrictCover π a r ≫ pullback.fst a π = pullback.fst (r ≫ a) π ≫ r :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem restrictCover_snd (a : B ⟶ C) (r : D ⟶ B) :
    restrictCover π a r ≫ pullback.snd a π = pullback.snd (r ≫ a) π :=
  pullback.lift_snd _ _ _

end Restrict

/-! ### The operation on points -/

section Action

variable {S W T C B Z : Scheme.{u}} {w : W ⟶ S} {π : T ⟶ C} {c : C ⟶ S}
  (μ : pullback w (π ≫ c) ⟶ T) (hμ : μ ≫ π = pullback.snd _ _ ≫ π)

@[reassoc (attr := simp)]
theorem actOnFiber_fst {a : B ⟶ C} (g : Z ⟶ W) (x : Z ⟶ pullback a π)
    (h : g ≫ w = (x ≫ pullback.snd a π) ≫ π ≫ c) :
    actOnFiber μ hμ g x h ≫ pullback.fst a π = x ≫ pullback.fst a π :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem actOnFiber_snd {a : B ⟶ C} (g : Z ⟶ W) (x : Z ⟶ pullback a π)
    (h : g ≫ w = (x ≫ pullback.snd a π) ≫ π ≫ c) :
    actOnFiber μ hμ g x h ≫ pullback.snd a π =
      pullback.lift g (x ≫ pullback.snd a π) h ≫ μ :=
  pullback.lift_snd _ _ _

/-- The operation applied to a pair of points depends only on the two points. -/
theorem lift_comp_eq {g g' : Z ⟶ W} {t t' : Z ⟶ T} (hg : g = g') (ht : t = t')
    (h : g ≫ w = t ≫ π ≫ c) (h' : g' ≫ w = t' ≫ π ≫ c) :
    pullback.lift g t h ≫ μ = pullback.lift g' t' h' ≫ μ := by
  subst hg ht
  rfl

/-- Precomposition with the operation on a pair of points. -/
theorem comp_lift_comp {Z' : Scheme.{u}} (s : Z' ⟶ Z) (g : Z ⟶ W) (t : Z ⟶ T)
    (h : g ≫ w = t ≫ π ≫ c) :
    s ≫ pullback.lift g t h ≫ μ =
      pullback.lift (s ≫ g) (s ≫ t) (by simp only [Category.assoc, h]) ≫ μ := by
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- The operation on points is natural in the test scheme. -/
@[reassoc]
theorem comp_actOnFiber {a : B ⟶ C} {Z' : Scheme.{u}} (s : Z' ⟶ Z) (g : Z ⟶ W)
    (x : Z ⟶ pullback a π) (h : g ≫ w = (x ≫ pullback.snd a π) ≫ π ≫ c) :
    s ≫ actOnFiber μ hμ g x h =
      actOnFiber μ hμ (s ≫ g) (s ≫ x) (by simp only [Category.assoc] at h ⊢; rw [h]) := by
  apply pullback.hom_ext
  · simp
  · rw [Category.assoc, actOnFiber_snd, actOnFiber_snd, comp_lift_comp]
    exact lift_comp_eq μ rfl (Category.assoc _ _ _).symm _ _

/-- The operation commutes with the restriction of covers. -/
@[reassoc]
theorem actOnFiber_restrictCover {D : Scheme.{u}} {a : B ⟶ C} (r : D ⟶ B) (g : Z ⟶ W)
    (x : Z ⟶ pullback (r ≫ a) π) (h : g ≫ w = (x ≫ pullback.snd _ π) ≫ π ≫ c) :
    actOnFiber μ hμ g x h ≫ restrictCover π a r =
      actOnFiber μ hμ g (x ≫ restrictCover π a r)
        (by simpa [restrictCover] using h) := by
  apply pullback.hom_ext
  · simp
  · rw [Category.assoc, restrictCover_snd, actOnFiber_snd, actOnFiber_snd]
    exact lift_comp_eq μ rfl (by simp) _ _

end Action

/-! ### Base change of comparisons -/

section BaseChange

variable {T C B D : Scheme.{u}} {π : T ⟶ C}

/-- The base change along `r : D ⟶ B` of a morphism over `B` between two covers. -/
def baseChangeHom {a₁ a₂ : B ⟶ C} (φ : pullback a₁ π ⟶ pullback a₂ π)
    (hφ : φ ≫ pullback.fst a₂ π = pullback.fst a₁ π) (r : D ⟶ B) :
    pullback (r ≫ a₁) π ⟶ pullback (r ≫ a₂) π :=
  pullback.lift (pullback.fst _ _) (restrictCover π a₁ r ≫ φ ≫ pullback.snd a₂ π) (by
    rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hφ,
      restrictCover_fst_assoc])

variable {a₁ a₂ : B ⟶ C} (φ : pullback a₁ π ⟶ pullback a₂ π)
  (hφ : φ ≫ pullback.fst a₂ π = pullback.fst a₁ π) (r : D ⟶ B)

@[reassoc (attr := simp)]
theorem baseChangeHom_fst :
    baseChangeHom φ hφ r ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem baseChangeHom_snd :
    baseChangeHom φ hφ r ≫ pullback.snd _ _ = restrictCover π a₁ r ≫ φ ≫ pullback.snd a₂ π :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem baseChangeHom_restrictCover :
    baseChangeHom φ hφ r ≫ restrictCover π a₂ r = restrictCover π a₁ r ≫ φ := by
  apply pullback.hom_ext
  · simp [hφ]
  · simp

/-- The base change along `r : D ⟶ B` of an isomorphism over `B` between two covers. -/
def baseChangeIso (e : pullback a₁ π ≅ pullback a₂ π)
    (he : e.hom ≫ pullback.fst a₂ π = pullback.fst a₁ π) (r : D ⟶ B) :
    pullback (r ≫ a₁) π ≅ pullback (r ≫ a₂) π where
  hom := baseChangeHom e.hom he r
  inv := baseChangeHom e.inv (by rw [← he, e.inv_hom_id_assoc]) r
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · simp [baseChangeHom_restrictCover_assoc]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp
    · simp [baseChangeHom_restrictCover_assoc]

@[simp]
theorem baseChangeIso_hom (e : pullback a₁ π ≅ pullback a₂ π)
    (he : e.hom ≫ pullback.fst a₂ π = pullback.fst a₁ π) :
    (baseChangeIso e he r).hom = baseChangeHom e.hom he r :=
  rfl

/-- Base change preserves equivariance. -/
theorem intertwines_baseChangeHom {S W : Scheme.{u}} {w : W ⟶ S} {c : C ⟶ S}
    (μ : pullback w (π ≫ c) ⟶ T) (hμ : μ ≫ π = pullback.snd _ _ ≫ π)
    (hint : IntertwinesFiberAction μ hμ φ) :
    IntertwinesFiberAction μ hμ (baseChangeHom φ hφ r) := by
  intro Z g x h h'
  have h₁ : g ≫ w = ((x ≫ restrictCover π a₁ r) ≫ pullback.snd a₁ π) ≫ π ≫ c := by
    simpa using h
  have h₁' : g ≫ w =
      (((x ≫ restrictCover π a₁ r) ≫ φ) ≫ pullback.snd a₂ π) ≫ π ≫ c := by
    simpa using h'
  have key := hint Z g (x ≫ restrictCover π a₁ r) h₁ h₁'
  apply pullback.hom_ext
  · simp
  · rw [Category.assoc, baseChangeHom_snd, actOnFiber_restrictCover_assoc, reassoc_of% key,
      actOnFiber_snd, actOnFiber_snd]
    exact lift_comp_eq μ rfl (by simp) _ _

/-- Base change preserves the properties of an equivariant comparison. -/
theorem isAdicCoverIso_baseChangeIso {R : Type u} [CommRing R] (I : Ideal R) (m : ℕ)
    {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of R)} {c : C ⟶ Spec (CommRingCat.of R)}
    (μ : pullback w (π ≫ c) ⟶ T) (hμ : μ ≫ π = pullback.snd _ _ ≫ π)
    (b : B ⟶ Spec (CommRingCat.of R)) (e : pullback a₁ π ≅ pullback a₂ π)
    (he : IsAdicCoverIso I m μ hμ b e) :
    IsAdicCoverIso I m μ hμ (r ≫ b) (baseChangeIso e he.1 r) := by
  refine ⟨baseChangeHom_fst e.hom he.1 r, intertwines_baseChangeHom e.hom he.1 r μ hμ he.2.1, ?_⟩
  intro j hj Z x hx
  have := he.2.2 j hj Z (x ≫ restrictCover π a₁ r) (by simpa using hx)
  simpa using this

end BaseChange

/-! ### The comparison obtained from a lift -/

section Comparison

variable {R : Type u} [CommRing R] {T C B : Scheme.{u}} {π : T ⟶ C}
  {a : Spec (CommRingCat.of R) ⟶ C} {b : B ⟶ Spec (CommRingCat.of R)} {a' : B ⟶ C}

/-- Two maps over the base that agree on all tests over the `n`-th thickening are equal,
given the uniqueness part of the lifting property at precisions `n` and `N`. -/
theorem eq_of_lifting (I : Ideal R) {n N : ℕ} {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of R)}
    (hlift : ∀ F : pullback (quotientMap I N) q ⟶ X, F ≫ p = pullback.snd _ q ≫ q →
      ∃! g : Y ⟶ X, g ≫ p = q ∧ ∀ (Z : Scheme.{u}) (z : Z ⟶ pullback (quotientMap I N) q),
        FactorsModPow I n (z ≫ pullback.snd _ q ≫ q) → z ≫ pullback.snd _ q ≫ g = z ≫ F)
    {G₁ G₂ : Y ⟶ X} (h₁ : G₁ ≫ p = q) (h₂ : G₂ ≫ p = q)
    (h : ∀ (Z : Scheme.{u}) (z : Z ⟶ Y), FactorsModPow I n (z ≫ q) → z ≫ G₁ = z ≫ G₂) :
    G₁ = G₂ := by
  obtain ⟨g, -, hg⟩ := hlift (pullback.snd _ q ≫ G₁) (by rw [Category.assoc, h₁])
  have e₁ := hg G₁ ⟨h₁, fun _ _ _ => rfl⟩
  have e₂ := hg G₂ ⟨h₂, fun Z z hz => by
    have := h Z (z ≫ pullback.snd _ q) (by rw [Category.assoc]; exact hz)
    simpa only [Category.assoc] using this.symm⟩
  rw [e₁, e₂]

/-- The canonical comparison on the `N`-th thickening of the cover with parameter `a'`,
when `a'` agrees with `b ≫ a` there. -/
def canonicalMap (I : Ideal R) (N : ℕ)
    (ha' : ∀ (Z : Scheme.{u}) (z : Z ⟶ B), FactorsModPow I N (z ≫ b) → z ≫ a' = z ≫ b ≫ a) :
    pullback (quotientMap I N) (pullback.fst a' π ≫ b) ⟶ pullback a π :=
  pullback.lift (pullback.snd _ _ ≫ pullback.fst a' π ≫ b)
    (pullback.snd _ _ ≫ pullback.snd a' π) (by
      have := ha' _ (pullback.snd (quotientMap I N) (pullback.fst a' π ≫ b) ≫
        pullback.fst a' π) ⟨pullback.fst _ _, pullback.condition.trans (Category.assoc _ _ _).symm⟩
      simp only [Category.assoc] at this ⊢
      rw [← pullback.condition (f := a') (g := π), this])

@[reassoc (attr := simp)]
theorem canonicalMap_fst (I : Ideal R) (N : ℕ)
    (ha' : ∀ (Z : Scheme.{u}) (z : Z ⟶ B), FactorsModPow I N (z ≫ b) → z ≫ a' = z ≫ b ≫ a) :
    canonicalMap (π := π) I N ha' ≫ pullback.fst a π =
      pullback.snd _ _ ≫ pullback.fst a' π ≫ b :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem canonicalMap_snd (I : Ideal R) (N : ℕ)
    (ha' : ∀ (Z : Scheme.{u}) (z : Z ⟶ B), FactorsModPow I N (z ≫ b) → z ≫ a' = z ≫ b ≫ a) :
    canonicalMap (π := π) I N ha' ≫ pullback.snd a π =
      pullback.snd _ _ ≫ pullback.snd a' π :=
  pullback.lift_snd _ _ _

/-- A map agreeing with the canonical comparison on tests over the `n`-th thickening
preserves the coordinate in `T` of every point over that thickening. -/
theorem snd_of_agree (I : Ideal R) {n N : ℕ} (hnN : n ≤ N)
    (ha' : ∀ (Z : Scheme.{u}) (z : Z ⟶ B), FactorsModPow I N (z ≫ b) → z ≫ a' = z ≫ b ≫ a)
    (g : pullback a' π ⟶ pullback a π)
    (hg : ∀ (Z : Scheme.{u}) (z : Z ⟶ pullback (quotientMap I N) (pullback.fst a' π ≫ b)),
      FactorsModPow I n (z ≫ pullback.snd _ _ ≫ pullback.fst a' π ≫ b) →
      z ≫ pullback.snd _ _ ≫ g = z ≫ canonicalMap I N ha')
    (Z : Scheme.{u}) (y : Z ⟶ pullback a' π)
    (hy : FactorsModPow I n (y ≫ pullback.fst a' π ≫ b)) :
    y ≫ g ≫ pullback.snd a π = y ≫ pullback.snd a' π := by
  obtain ⟨β, hβ⟩ := factorsModPow_mono I hnN hy
  have := hg Z (pullback.lift β y hβ) (by simpa using hy)
  have := congrArg (· ≫ pullback.snd a π) this
  simpa using this

/-- The comparison over `B` defined by a map `g` from the cover with parameter `a'` to
the cover with parameter `a`. -/
def comparison (g : pullback a' π ⟶ pullback a π)
    (hg : g ≫ pullback.fst a π = pullback.fst a' π ≫ b) :
    pullback a' π ⟶ pullback (b ≫ a) π :=
  pullback.lift (pullback.fst _ _) (g ≫ pullback.snd a π) (by
    rw [Category.assoc, ← pullback.condition, reassoc_of% hg])

variable (g : pullback a' π ⟶ pullback a π) (hg : g ≫ pullback.fst a π = pullback.fst a' π ≫ b)

@[reassoc (attr := simp)]
theorem comparison_fst : comparison g hg ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem comparison_snd : comparison g hg ≫ pullback.snd _ _ = g ≫ pullback.snd a π :=
  pullback.lift_snd _ _ _

/-- The comparison is an isomorphism: by `LocalFiniteFlatIsoStatement` it suffices that
it is bijective on points over the closed fibre, where it is the canonical comparison. -/
theorem isIso_comparison [IsLocalRing R] [IsNoetherianRing R]
    (hI : LocalFiniteFlatIsoStatement.{u}) [IsFinite π] [Flat π] [IsFinite b] [Flat b]
    {n N : ℕ}
    (ha' : ∀ (Z : Scheme.{u}) (z : Z ⟶ B), FactorsModPow (maximalIdeal R) N (z ≫ b) →
      z ≫ a' = z ≫ b ≫ a)
    (hcan : ∀ (Z : Scheme.{u}) (y : Z ⟶ pullback a' π),
      FactorsModPow (maximalIdeal R) n (y ≫ pullback.fst a' π ≫ b) →
      y ≫ g ≫ pullback.snd a π = y ≫ pullback.snd a' π) :
    IsIso (comparison g hg) := by
  refine hI R (pullback (b ≫ a) π) (pullback a' π) (pullback.fst _ _ ≫ b)
    (pullback.fst _ _ ≫ b) (comparison g hg) (by simp) inferInstance inferInstance
    inferInstance inferInstance ?_
  intro Z β x hx
  have h0 : FactorsModPow (maximalIdeal R) 0 (x ≫ pullback.fst _ _ ≫ b) := ⟨β, hx.symm⟩
  have hx' := ha' Z (x ≫ pullback.fst _ _)
    (by simpa using factorsModPow_mono _ (Nat.zero_le N) h0)
  refine ⟨pullback.lift (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) ?_, ?_, ?_⟩
  · rw [hx']
    simp only [Category.assoc]
    rw [pullback.condition]
  · apply pullback.hom_ext
    · simp
    · have h0n := factorsModPow_mono _ (Nat.zero_le n) h0
      rw [Category.assoc, comparison_snd, hcan Z _ (by simpa using h0n)]
      simp
  · intro y hy
    have h1 : y ≫ pullback.fst a' π = x ≫ pullback.fst _ _ := by
      rw [← hy]
      simp
    apply pullback.hom_ext
    · simpa using h1
    · rw [pullback.lift_snd, ← hcan Z y (by
        rw [reassoc_of% h1]; exact factorsModPow_mono _ (Nat.zero_le n) h0), ← hy]
      simp

/-- The comparison is equivariant, by uniqueness of lifts from the product of the acting
scheme with the cover. -/
theorem intertwines_comparison (I : Ideal R) {n : ℕ} {W : Scheme.{u}}
    {w : W ⟶ Spec (CommRingCat.of R)} {c : C ⟶ Spec (CommRingCat.of R)}
    (μ : pullback w (π ≫ c) ⟶ T) (hμ : μ ≫ π = pullback.snd _ _ ≫ π)
    (hac : a ≫ c = 𝟙 _) (hcb : a' ≫ c = b)
    (hcan : ∀ (Z : Scheme.{u}) (y : Z ⟶ pullback a' π),
      FactorsModPow I n (y ≫ pullback.fst a' π ≫ b) →
      y ≫ g ≫ pullback.snd a π = y ≫ pullback.snd a' π)
    (huniq : ∀ G₁ G₂ : pullback w (pullback.fst a' π ≫ b) ⟶ pullback a π,
      G₁ ≫ pullback.fst a π = pullback.snd _ _ ≫ pullback.fst a' π ≫ b →
      G₂ ≫ pullback.fst a π = pullback.snd _ _ ≫ pullback.fst a' π ≫ b →
      (∀ (Z : Scheme.{u}) (z : Z ⟶ pullback w (pullback.fst a' π ≫ b)),
        FactorsModPow I n (z ≫ pullback.snd _ _ ≫ pullback.fst a' π ≫ b) →
        z ≫ G₁ = z ≫ G₂) → G₁ = G₂) :
    IntertwinesFiberAction μ hμ (comparison g hg) := by
  have hq : pullback.snd a' π ≫ π ≫ c = pullback.fst a' π ≫ b := by
    rw [← pullback.condition_assoc, hcb]
  have hp : pullback.snd a π ≫ π ≫ c = pullback.fst a π := by
    rw [← pullback.condition_assoc, hac, Category.comp_id]
  have h₀ : pullback.fst w (pullback.fst a' π ≫ b) ≫ w =
      (pullback.snd w (pullback.fst a' π ≫ b) ≫ pullback.snd a' π) ≫ π ≫ c := by
    rw [pullback.condition, Category.assoc, hq]
  have h₀' : pullback.fst w (pullback.fst a' π ≫ b) ≫ w =
      ((pullback.snd w (pullback.fst a' π ≫ b) ≫ g) ≫ pullback.snd a π) ≫ π ≫ c := by
    rw [pullback.condition, Category.assoc, Category.assoc, hp, hg]
  have key : actOnFiber μ hμ _ _ h₀ ≫ g = actOnFiber μ hμ _ _ h₀' := by
    apply huniq
    · simp [hg]
    · simp [hg]
    · intro Z z hz
      rw [← Category.assoc, comp_actOnFiber, comp_actOnFiber]
      apply pullback.hom_ext
      · simp [hg]
      · rw [Category.assoc, hcan Z _ (by simpa using hz), actOnFiber_snd, actOnFiber_snd]
        refine lift_comp_eq μ rfl ?_ _ _
        have := hcan Z (z ≫ pullback.snd _ _) (by simpa using hz)
        simp only [Category.assoc] at this ⊢
        exact this.symm
  intro Z g₁ x h h'
  have ht : g₁ ≫ w = x ≫ pullback.fst a' π ≫ b := by
    rw [h, Category.assoc, hq]
  have key' : actOnFiber μ hμ g₁ x h ≫ g = actOnFiber μ hμ g₁ (x ≫ g)
      (by simpa only [Category.assoc, hp, hg] using ht) := by
    have := congrArg (pullback.lift g₁ x ht ≫ ·) key
    simpa only [comp_actOnFiber, comp_actOnFiber_assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_snd_assoc] using this
  apply pullback.hom_ext
  · simp
  · rw [Category.assoc, comparison_snd, reassoc_of% key', actOnFiber_snd, actOnFiber_snd]
    exact lift_comp_eq μ rfl (by simp) _ _

end Comparison

/-! ### The approximation theorem -/

/-- `DvrEquivariantApproximationStatement` follows from the uniform lifting property
`DvrFiniteFlatLiftingStatement` and the closed-fibre criterion
`LocalFiniteFlatIsoStatement`. The bound `N` is the precision of the lifting property
for the cover with parameter `a`. -/
theorem of_lifting (hL : DvrFiniteFlatLiftingStatement.{u})
    (hI : LocalFiniteFlatIsoStatement.{u}) : DvrEquivariantApproximationStatement.{u} := by
  intro R K _ _ _ _ _ _ _ W T C w π c μ hμ a hw hw' hπ hπ' hac het m
  obtain ⟨n, N, hmn, hnN, hlift⟩ :=
    hL R K (pullback a π) (pullback.fst a π) inferInstance inferInstance het m
  refine ⟨N, lt_of_le_of_lt hmn hnN, fun B b a' hb hb' hcb ha' => ?_⟩
  obtain ⟨g, ⟨hg, hgF⟩, -⟩ := hlift (pullback a' π) (pullback.fst a' π ≫ b) inferInstance
    inferInstance (canonicalMap (maximalIdeal R) N ha') (canonicalMap_fst _ _ _)
  have hcan := snd_of_agree (maximalIdeal R) hnN.le ha' g hgF
  have : IsIso (comparison g hg) := isIso_comparison g hg hI ha' hcan
  have he : IsAdicCoverIso (maximalIdeal R) m μ hμ b (asIso (comparison g hg)) := by
    refine ⟨comparison_fst g hg, intertwines_comparison g hg (maximalIdeal R) μ hμ hac hcb
      hcan (fun G₁ G₂ h₁ h₂ h => eq_of_lifting (maximalIdeal R)
        (hlift _ (pullback.snd w (pullback.fst a' π ≫ b) ≫ pullback.fst a' π ≫ b)
          inferInstance inferInstance) h₁ h₂ h), ?_⟩
    intro j hj Z x hx
    rw [asIso_hom, comparison_snd]
    exact hcan Z x (factorsModPow_mono _ (hj.trans hmn) hx)
  exact ⟨asIso (comparison g hg), he, fun D r => ⟨baseChangeIso _ he.1 r,
    isAdicCoverIso_baseChangeIso r (maximalIdeal R) m μ hμ b _ he,
    baseChangeHom_restrictCover _ he.1 r⟩⟩

/-- Equivariant approximation for finite flat families over a complete discrete valuation
ring. -/
theorem dvrEquivariantApproximation : DvrEquivariantApproximationStatement.{u} :=
  of_lifting dvrFiniteFlatLifting LocalFiniteFlatIso.localFiniteFlatIso

end Langlands.AlgebraicGeometry.DvrEquivariantApproximation
