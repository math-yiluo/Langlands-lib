import Langlands.Ngo.Nonstandard.PointedFiltration
import Langlands.Ngo.Support.SupportSplitting
import Langlands.Ngo.Nonstandard.SupportRestriction
import Mathlib.CategoryTheory.Preadditive.Schur

/-! # Projectors onto the summands with a fixed support -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 30000] adicDerived

section Projectors
variable {E : Type*} [Category* E] [Abelian E] {A B : E}

/-- Every subobject of the given object splits. -/
def SplitSubobjects (A : E) : Prop := ∀ (B : E) (i : B ⟶ A), Mono i → IsSplitMono i

omit [Abelian E] in
theorem SplitSubobjects.of_mono (h : SplitSubobjects A) (i : B ⟶ A) [Mono i] :
    SplitSubobjects B := by
  intro L j hj
  have := h _ (j ≫ i) inferInstance
  exact ⟨⟨⟨i ≫ retraction (j ≫ i), by rw [← Category.assoc, IsSplitMono.id]⟩⟩⟩

private theorem zero_or_simple_quotient (len : LengthInduction E) (A : E) :
    IsZero A ∨ ∃ (T : E) (p : A ⟶ T), Simple T ∧ Epi p := by
  refine len (fun X => IsZero X ∨ ∃ (T : E) (p : X ⟶ T), Simple T ∧ Epi p)
    (fun _ h => Or.inl h) (fun X h => Or.inr ⟨X, 𝟙 _, h, inferInstance⟩) ?_ ?_ A
  · rintro X Y e (hx | ⟨T, p, ht, hp⟩)
    · exact .inl (hx.of_iso e.symm)
    · exact .inr ⟨T, e.inv ≫ p, ht, inferInstance⟩
  · rintro S hs h₁ (hz | ⟨T, p, ht, hp⟩)
    · have := hs.isIso_f_iff.mpr hz
      rcases h₁ with h | ⟨T, p, ht, hp⟩
      · exact .inl (h.of_iso (asIso S.f).symm)
      · exact .inr ⟨T, inv S.f ≫ p, ht, inferInstance⟩
    · have := hs.epi_g
      exact .inr ⟨T, S.g ≫ p, ht, inferInstance⟩

/-- It suffices to split the inclusions equipped with a simple quotient. -/
theorem splitSubobjects_of_simple_quotients (len : LengthInduction E)
    (h : ∀ (L T : E) (i : L ⟶ A) (p : L ⟶ T), Mono i → Epi p → Simple T → IsSplitMono i) :
    SplitSubobjects A := by
  intro L i hi
  rcases zero_or_simple_quotient len L with hz | ⟨T, p, ht, hp⟩
  · exact ⟨⟨⟨0, hz.eq_of_src _ _⟩⟩⟩
  · exact h L T i p hi hp ht

private theorem split_induction (len : LengthInduction E) (P : E → Prop)
    (hz : ∀ X, IsZero X → P X) (hs : ∀ X, Simple X → P X)
    (hi : ∀ X Y, (X ≅ Y) → P X → P Y)
    (he : ∀ S : ShortComplex E, S.Splitting → P S.X₁ → P S.X₃ → P S.X₂)
    (h : SplitSubobjects A) : P A := by
  refine len (fun X => SplitSubobjects X → P X) (fun X hX _ => hz X hX)
    (fun X hX _ => hs X hX) (fun X Y e k hY => hi X Y e (k (hY.of_mono e.hom))) ?_ A h
  intro S exactS h₁ h₃ h₂
  have := exactS.mono_f
  have := h₂ _ S.f inferInstance
  let s := ShortComplex.Splitting.ofExactOfRetraction S exactS.exact
    (retraction S.f) (IsSplitMono.id _) exactS.epi_g
  have : Mono s.s := mono_of_mono_fac s.s_g
  exact he S s (h₁ (h₂.of_mono S.f)) (h₃ (h₂.of_mono s.s))

/-- Maps from simple objects jointly detect equality on a split object of
finite length. -/
theorem SplitSubobjects.hom_ext (h : SplitSubobjects A) (len : LengthInduction E)
    {f g : A ⟶ B} (eq : ∀ (T : E) (_ : Simple T) (i : T ⟶ A), i ≫ f = i ≫ g) : f = g := by
  refine split_induction len (fun X => ∀ (a b : X ⟶ B),
    (∀ (T : E) (_ : Simple T) (i : T ⟶ X), i ≫ a = i ≫ b) → a = b)
    (fun _ hx a b _ => hx.eq_of_src a b) ?_ ?_ ?_ h f g eq
  · intro X hx a b e
    simpa using e X hx (𝟙 _)
  · intro X Y u hx a b e
    apply (cancel_epi u.hom).mp
    exact hx _ _ fun T ht i => by simpa only [Category.assoc] using e T ht (i ≫ u.hom)
  · intro S s h₁ h₃ a b e
    have h₁' := h₁ (S.f ≫ a) (S.f ≫ b) fun T ht i => by
      simpa only [Category.assoc] using e T ht (i ≫ S.f)
    have h₃' := h₃ (s.s ≫ a) (s.s ≫ b) fun T ht i => by
      simpa only [Category.assoc] using e T ht (i ≫ s.s)
    calc
      a = (s.r ≫ S.f + S.g ≫ s.s) ≫ a := by rw [s.id, Category.id_comp]
      _ = (s.r ≫ S.f + S.g ≫ s.s) ≫ b := by
        simp only [Preadditive.add_comp, Category.assoc, h₁', h₃']
      _ = b := by rw [s.id, Category.id_comp]

section
variable {D : Type*} [Category* D] [HasZeroMorphisms D] {X : D}

/-- The action of the projector on maps from simples, with the chosen
class of simple objects described by a predicate. -/
def ProjectsSimples (P : D → Prop) (e : X ⟶ X) : Prop :=
  ∀ (T : D) (_ : Simple T) (i : T ⟶ X), (P T → i ≫ e = i) ∧ (¬ P T → i ≫ e = 0)

end

variable {P : E → Prop}

/-- Construct a projector by splitting successive extensions. -/
theorem SplitSubobjects.exists_projector (h : SplitSubobjects A) (len : LengthInduction E)
    (iso : ∀ {X Y}, (X ≅ Y) → (P X ↔ P Y)) : ∃ e : A ⟶ A, ProjectsSimples P e := by
  refine split_induction len (fun X => ∃ e : X ⟶ X, ProjectsSimples P e) ?_ ?_ ?_ ?_ h
  · intro X hz
    exact ⟨0, fun T ht i => ⟨fun _ => hz.eq_of_tgt _ _, fun _ => comp_zero⟩⟩
  · intro X hx
    by_cases hp : P X
    · refine ⟨𝟙 _, fun T ht i => ⟨fun _ => Category.comp_id _, fun hn => ?_⟩⟩
      rw [Category.comp_id]
      by_contra hnz
      have := mono_of_nonzero_from_simple hnz
      have := isIso_of_mono_of_nonzero hnz
      exact hn ((iso (asIso i)).mpr hp)
    · refine ⟨0, fun T ht i => ⟨fun hy => ?_, fun _ => comp_zero⟩⟩
      rw [comp_zero, eq_comm]
      by_contra hnz
      have := mono_of_nonzero_from_simple hnz
      have := isIso_of_mono_of_nonzero hnz
      exact hp ((iso (asIso i)).mp hy)
  · rintro X Y u ⟨e, he⟩
    refine ⟨u.inv ≫ e ≫ u.hom, fun T ht i => ?_⟩
    rw [← Category.assoc, ← Category.assoc]
    exact ⟨fun hp => by rw [(he T ht _).1 hp]; simp, fun hp => by rw [(he T ht _).2 hp, zero_comp]⟩
  · rintro S s ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨s.r ≫ e ≫ S.f + S.g ≫ f ≫ s.s, fun T ht i => ?_⟩
    simp only [Preadditive.comp_add, ← Category.assoc]
    constructor
    · intro hp
      rw [(he T ht _).1 hp, (hf T ht _).1 hp, Category.assoc, Category.assoc,
        ← Preadditive.comp_add, s.id, Category.comp_id]
    · intro hp
      rw [(he T ht _).2 hp, (hf T ht _).2 hp, zero_comp, zero_comp, add_zero]

/-- These projectors commute with every map between the objects. -/
theorem ProjectsSimples.naturality {e : A ⟶ A} {f : B ⟶ B} (he : ProjectsSimples P e)
    (hf : ProjectsSimples P f) (len : LengthInduction E) (h : SplitSubobjects A) (g : A ⟶ B) :
    e ≫ g = g ≫ f := by
  apply h.hom_ext len
  intro T ht i
  rw [← Category.assoc, ← Category.assoc]
  by_cases hp : P T
  · rw [(he T ht i).1 hp, (hf T ht _).1 hp]
  · rw [(he T ht i).2 hp, (hf T ht _).2 hp, zero_comp]

/-- The simple test implies idempotence. -/
theorem ProjectsSimples.idempotent {e : A ⟶ A} (he : ProjectsSimples P e)
    (len : LengthInduction E) (h : SplitSubobjects A) : e ≫ e = e := by
  apply h.hom_ext len
  intro T ht i
  rw [← Category.assoc]
  by_cases hp : P T
  · rw [(he T ht i).1 hp, (he T ht i).1 hp]
  · rw [(he T ht i).2 hp, zero_comp]

/-- Split the idempotent by taking the kernel of its difference from the identity. -/
theorem SplitSubobjects.exists_summand (h : SplitSubobjects A) (len : LengthInduction E)
    (iso : ∀ {X Y}, (X ≅ Y) → (P X ↔ P Y)) :
    ∃ (B : E) (r : Retract B A), ProjectsSimples P (r.r ≫ r.i) := by
  obtain ⟨e, he⟩ := h.exists_projector len iso
  let i := kernel.ι (e - 𝟙 A)
  have hi : i ≫ e = i := by
    have hi' : i ≫ (e - 𝟙 A) = 0 := kernel.condition _
    rwa [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hi'
  let p := kernel.lift (e - 𝟙 A) e (by
    rw [Preadditive.comp_sub, Category.comp_id, he.idempotent len h, sub_self])
  have hp : p ≫ i = e := kernel.lift_ι _ _ _
  have hip : i ≫ p = 𝟙 _ := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hp, hi, Category.id_comp]
  exact ⟨_, ⟨i, p, hip⟩, show ProjectsSimples P (p ≫ i) from hp.symm ▸ he⟩

end Projectors

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {h : HasMiddleCut ℓ X 0} {A C : Db ℓ X}

/-- In each perverse degree the retract picks out exactly one support.
The endomorphism is specified on all maps out of all simple objects. -/
def IsSupportSummand (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (Z : Set X) (S : ℤ → Heart ℓ X)
    (s : ∀ n, Retract (S n) ((perverseCohomology ℓ X h n).obj C)) : Prop :=
  ∀ n, ProjectsSimples (fun T : Heart ℓ X => closedSupport ℓ T.obj = Z) ((s n).r ≫ (s n).i)

/-- Splitting for a total direct image also suffices on the stable retract. -/
theorem splitSubobjects_of_degrees (len : LengthInduction (Heart ℓ X))
    (degrees : SplitPerverseDegrees ℓ h A) (r : Retract C A) (n : ℤ) :
    SplitSubobjects ((perverseCohomology ℓ X h n).obj C) := by
  let : Abelian (Heart ℓ X) := (middleTStructure ℓ X h).abelianHeartFullSubcategory
  have hs : SplitSubobjects ((perverseCohomology ℓ X h n).obj A) :=
    splitSubobjects_of_simple_quotients len (fun L T i p hi hp ht => (degrees n L T i p hi hp ht).1)
  exact hs.of_mono (r.map (perverseCohomology ℓ X h n)).i

/-- Simultaneous support summands, including zero pieces when a support does
not occur in a given degree. -/
theorem exists_supportSummands (len : LengthInduction (Heart ℓ X))
    (degrees : SplitPerverseDegrees ℓ h A) (r : Retract C A) :
    ∃ (S : Set X → ℤ → Heart ℓ X)
      (s : ∀ Z n, Retract (S Z n) ((perverseCohomology ℓ X h n).obj C)),
      ∀ Z, IsSupportSummand h C Z (S Z) (s Z) := by
  let : Abelian (Heart ℓ X) := (middleTStructure ℓ X h).abelianHeartFullSubcategory
  have split (Z : Set X) (n : ℤ) := (splitSubobjects_of_degrees len degrees r n).exists_summand
    (P := fun T => closedSupport ℓ T.obj = Z) len (fun e => by rw [closedSupport_iso e])
  choose S s hs using split
  exact ⟨S, s, hs⟩

end Langlands.Ngo.Nonstandard
