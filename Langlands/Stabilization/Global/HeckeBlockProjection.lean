import Langlands.Stabilization.Global.HeckeBlockComposite

/-! # Projection of a total stable product identity on symmetric tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
open scoped Classical NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Stabilization.Global
open HeckeSpectrum HeckeBlockComposite HeckeBlockSources
universe u

namespace HeckeBlockProjection
section Selection
variable {A J E Q : Type*} [AddCommGroup E] [Module ℂ E]
  (G : Submodule ℂ E) (C : J → E →ₗ[ℂ] (A →₀ ℂ))

/-- Simultaneous action of a scalar function on a family of coefficient maps. -/
def Acts (w : A → ℂ) : Prop :=
  ∀ f ∈ G, ∃ g ∈ G, ∀ j a, C j g a = w a * C j f a

private theorem const_acts (r : ℂ) : Acts G C (fun _ => r) := by
  intro f hf
  exact ⟨r • f, G.smul_mem r hf, fun j a => by simp⟩

variable {G C} {w z : A → ℂ}

private theorem Acts.sub (hw : Acts G C w) (hz : Acts G C z) : Acts G C (fun a => w a - z a) := by
  intro f hf
  obtain ⟨g, hg, he⟩ := hw f hf
  obtain ⟨h, hh, hd⟩ := hz f hf
  exact ⟨g - h, G.sub_mem hg hh, fun j a => by simp [he, hd, sub_mul]⟩

private theorem Acts.mul (hw : Acts G C w) (hz : Acts G C z) : Acts G C (fun a => w a * z a) := by
  intro f hf
  obtain ⟨g, hg, he⟩ := hz f hf
  obtain ⟨h, hh, hd⟩ := hw g hg
  exact ⟨h, hh, fun j a => by rw [hd, he, mul_assoc]⟩

private theorem Acts.compl (hw : Acts G C w) : Acts G C (fun a => 1 - w a) :=
  (const_acts G C 1).sub hw

private theorem point (a : A) (s : Finset A)
    (hs : ∀ b ∈ s, ∃ w, Acts G C w ∧ w a ≠ w b) :
    ∃ w, Acts G C w ∧ w a = 1 ∧ ∀ b ∈ s, w b = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, const_acts G C 1, rfl, by simp⟩
  | @insert b s _ ih =>
    obtain ⟨w, hw, ha, hz⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    obtain ⟨z, h, he⟩ := hs b (Finset.mem_insert_self _ _)
    refine ⟨_, (hw.mul (const_acts G C (z a - z b)⁻¹)).mul (h.sub (const_acts G C (z b))),
      by rw [ha, one_mul, inv_mul_cancel₀ (sub_ne_zero.mpr he)], ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · simp [hz x hx]

private theorem separate (s t : Finset A)
    (hs : ∀ a ∈ s, ∀ b ∈ t, ∃ w, Acts G C w ∧ w a ≠ w b) :
    ∃ w, Acts G C w ∧ (∀ a ∈ s, w a = 1) ∧ ∀ b ∈ t, w b = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, const_acts G C 0, by simp, fun _ _ => rfl⟩
  | @insert a s _ ih =>
    obtain ⟨w, hw, h1, h0⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    obtain ⟨z, hz, ha, hb⟩ := point a t (hs a (Finset.mem_insert_self _ _))
    refine ⟨_, (hw.compl.mul hz.compl).compl, ?_, fun b h => by simp [h0 b h, hb b h]⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [ha]
    · simp [h1 x hx]

/-- Only labels on opposite sides of the requested fibre need to be separated. -/
theorem project (f : E) (hf : f ∈ G) (q : A → Q) (c : Q) (s : Finset A)
    (hs : ∀ j, (C j f).support ⊆ s)
    (hd : ∀ a ∈ s, ∀ b ∈ s, q a ≠ q b → ∃ w, Acts G C w ∧ w a ≠ w b) :
    ∃ g ∈ G, ∀ j, (C j g).sum (fun _ r => r) = (C j f).mapDomain q c := by
  obtain ⟨w, hw, h1, h0⟩ := separate (s.filter fun a => q a = c) (s.filter fun a => q a ≠ c)
    (fun a ha b hb => hd a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      (fun e => (Finset.mem_filter.mp hb).2 (e.symm.trans (Finset.mem_filter.mp ha).2)))
  obtain ⟨g, hg, he⟩ := hw f hf
  refine ⟨g, hg, fun j => ?_⟩
  have sub : (C j g).support ⊆ (C j f).support := by
    intro a h
    rw [Finsupp.mem_support_iff, he] at h
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h)
  rw [Finsupp.sum_of_support_subset _ sub _ (by simp), Finsupp.mapDomain_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [he, Finsupp.single_apply]
  by_cases e : q a = c
  · rw [h1 a (Finset.mem_filter.mpr ⟨hs j ha, e⟩), one_mul, ite_eq_left e]
  · rw [h0 a (Finset.mem_filter.mpr ⟨hs j ha, e⟩), zero_mul, ite_eq_right e]

end Selection

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
  [Algebra F K] {A : CuspidalData.{u}} {N : ℕ} {Z Y : HeckeStage F}
  {R : HeckeRanks F K A} {σ : HeckeData.Symmetries F Y.G}
  (H : Rows R N Y σ) (q : ↥(Y.U.CA Y.D) → Z.U.CA Z.D)
  (L : Y.D.space →ₗ[ℂ] ℂ) (U : Y.U.LevelParts Y.D) (W : Y.U.ClassParts Y.D)
  {V : Finset (FinitePlace F)}

abbrev Index := Σ d, H.I d

abbrev Parts (V : Finset (FinitePlace F)) :=
  Index H → Y.Level V →ₗ[ℂ] (↥(Y.U.CAAt Y.D V) →₀ ℂ)

/-- Keep the stable expansion and all lower tensor contributions together. -/
def columns (p : Parts H V) : Option (Index H) → Y.Level V →ₗ[ℂ] (↥(Y.U.CAAt Y.D V) →₀ ℂ)
  | none => U V
  | some i => p i

def tests (Y : HeckeStage F) (σ : HeckeData.Symmetries F Y.G) (V : Finset (FinitePlace F)) :
    Submodule ℂ (Y.Level V) := (Y.D.symmetric σ).comap (Y.Level V).subtype

/-- The stable form is evaluated as a single total over all tensors. -/
def Total : Prop :=
  ∀ f : Y.D.symmetric σ, HasSum (fun i : Index H => H.value f i.1 i.2)
    (L ⟨f.val, f.property.1⟩)

/-- Level expansions for the individual tensors. On a common finite set
of active families, symmetric spherical actions distinguish different
transferred classes and act diagonally on these expansions. -/
structure Display (p : Parts H V) (s : Finset (Y.U.CAAt Y.D V)) : Prop where
  split : ∀ g : Y.Level V, ∀ hg : g ∈ tests Y σ V, ∀ i : Index H,
    (p i g).sum (fun _ z => z) = H.value ⟨g.val, hg⟩ i.1 i.2
  label : ∀ g : Y.Level V, g ∈ tests Y σ V → ∀ i : Index H,
    ∀ a ∈ (p i g).support, q (classOf a) = q i.1
  separate : ∀ a ∈ s, ∀ b ∈ s, q (classOf a) ≠ q (classOf b) →
    ∃ h : Y.U.SphericalTest V, transform h a.val ≠ transform h b.val ∧
      ∀ f g : Y.Level V, f ∈ tests Y σ V → g.val = convolve h f.val →
        g ∈ tests Y σ V ∧ ∀ i d, p i g d = transform h d.val * p i f d

/-- A level and a finite set may be selected separately for each test. -/
def Displays (B : Set (Y.D.symmetric σ)) : Prop :=
  Submodule.span ℂ B = ⊤ ∧ ∀ f ∈ B,
    ∃ (V : Finset (FinitePlace F)) (_ : Y.V ⊆ V) (x : Y.Level V) (_ : x.val = f.val)
      (p : Parts H V) (s : Finset (Y.U.CAAt Y.D V)),
      Display H q p s ∧ ∀ i, (columns H U p i x).support ⊆ s

variable {H q L U W} {p : Parts H V} {s : Finset (Y.U.CAAt Y.D V)}

theorem Display.action (hd : Display H q p s) (hu : ExpandsAt Y.V L U) (hv : Y.V ⊆ V)
    (a : Y.U.CAAt Y.D V) (ha : a ∈ s) (b : Y.U.CAAt Y.D V) (hb : b ∈ s)
    (hne : q (classOf a) ≠ q (classOf b)) :
    ∃ w, Acts (tests Y σ V) (columns H U p) w ∧ w a ≠ w b := by
  obtain ⟨h, he, hm⟩ := hd.separate a ha b hb hne
  refine ⟨fun d => transform h d.val, ?_, he⟩
  intro f hf
  obtain ⟨g, hg, hval⟩ := hu.eigen V hv f h
  obtain ⟨hsg, ht⟩ := hm f g hf hg
  refine ⟨g, hsg, ?_⟩
  rintro (_ | i)
  · exact hval
  · exact ht i

private theorem Display.row (hd : Display H q p s) (x : Y.Level V) (hx : x ∈ tests Y σ V)
    (i : Index H) (c : Z.U.CA Z.D) :
    (p i x).mapDomain (q ∘ classOf) c =
      if q i.1 = c then H.value ⟨x.val, hx⟩ i.1 i.2 else 0 := by
  rw [← hd.split x hx i, Finsupp.mapDomain_apply, Finsupp.sum, Finsupp.sum]
  by_cases he : q i.1 = c
  · rw [ite_eq_left he]
    exact Finset.sum_congr rfl fun a ha => by
      rw [Finsupp.single_apply, Function.comp_apply, hd.label x hx i a ha, ite_eq_left he]
  · rw [ite_eq_right he]
    exact Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.single_apply, Function.comp_apply, hd.label x hx i a ha, ite_eq_right he]

variable {B : Set (Y.D.symmetric σ)} {P : HeckeParameter Z K A N} {t : ℝ}

theorem Displays.fibre (hb : Displays H q U B) (ht : Total H L)
    (he : Y.StableExpansion L U W) (c : Z.U.CA Z.D) (f : Y.D.symmetric σ) (hf : f ∈ B) :
    HasSum (fun i : {i : Index H // q i.1 = c} => H.value f i.val.1 i.val.2)
      (Y.component q W c ⟨f.val, f.property.1⟩) := by
  obtain ⟨V, hv, x, hx, p, s, hd, hs⟩ := hb.2 f hf
  have hx' : x ∈ tests Y σ V := show x.val ∈ Y.D.symmetric σ from hx.symm ▸ f.property
  obtain ⟨g, hg, h⟩ := project x hx' (q ∘ classOf) c s hs (hd.action he.level hv)
  have hL : L (includeLevel g) = Y.component q W c ⟨f.val, f.property.1⟩ := by
    have hxf : (⟨f.val, f.property.1⟩ : Y.D.space) = includeLevel x := Subtype.ext hx.symm
    change L (includeLevel g) = (W ⟨f.val, f.property.1⟩).mapDomain q c
    rw [hxf, ← he.global.group V hv x, ← Finsupp.mapDomain_comp, ← he.level.total V hv g]
    exact h none
  have hxg : (⟨x.val, hx'⟩ : Y.D.symmetric σ) = f := Subtype.ext hx
  rw [← hL]
  apply (hasSum_subtype_iff_indicator (s := {i : Index H | q i.1 = c})
    (f := fun i => H.value f i.1 i.2)).mpr
  refine (ht ⟨g.val, hg⟩).congr_fun fun i => ?_
  have hi : (p i g).sum (fun _ r => r) = (p i x).mapDomain (q ∘ classOf) c := h (some i)
  rw [hd.split g hg i, hd.row x hx' i c, hxg] at hi
  simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using hi.symm

theorem Displays.products (hb : Displays H q U B) (ht : Total H L)
    (he : Y.StableExpansion L U W) (hp : ∀ d i, Pair P t (q d) (H.L d i) (H.M d i)) :
    Products P R t (Y := Y) σ q W := by
  intro c
  refine ⟨{i : Index H // q i.1 = c}, fun j => H.L j.val.1 j.val.2,
    fun j => H.M j.val.1 j.val.2, fun j => H.p j.val.1 j.val.2,
    fun j => ?_, B, hb.1, hb.fibre ht he c⟩
  have h := hp j.val.1 j.val.2
  rw [j.property] at h
  exact h

end HeckeBlockProjection
open HeckeBlockProjection

/-- A total stable product expansion on symmetric tests gives the
regrouped tensor expansion at every transferred class. -/
def HeckeBlockProjectionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z Y : HeckeStage F} (P : HeckeParameter Z K A N)
    (R : HeckeRanks F K A) (t : ℝ) (σ : HeckeData.Symmetries F Y.G)
    (H : Rows R N Y σ) (q : ↥(Y.U.CA Y.D) → Z.U.CA Z.D)
    (L : Y.D.space →ₗ[ℂ] ℂ) (U : Y.U.LevelParts Y.D) (W : Y.U.ClassParts Y.D)
    (B : Set (Y.D.symmetric σ)),
    Y.StableExpansion L U W → Total H L → Displays H q U B →
    (∀ c, ∀ f ∈ B, HasSum (fun i : {i : Index H // q i.1 = c} => H.value f i.val.1 i.val.2)
      (Y.component q W c ⟨f.val, f.property.1⟩)) ∧
    ((∀ d i, Pair P t (q d) (H.L d i) (H.M d i)) → HeckeBlockRadius.Opposite P → 0 ≤ t →
      P.Factors R t (Y := Y) σ q W ∧
      (R.Below N → P.Separates → ∀ c, ¬ P.Occurs t c → ∀ f : Y.D.space,
        f.val ∈ Y.D.symmetric σ → Y.component q W c f = 0))

end Langlands.Stabilization.Global
