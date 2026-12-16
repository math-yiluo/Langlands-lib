import Langlands.Covering.KazhdanPatterson.KPLeviWordTrace

/-! # Finite combinations of proper Levi word traces -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.RestrictedTensor
open Langlands.Global Langlands.Automorphic Langlands.Unramified Langlands.Correspondence
open KPSphericalCuspidalFamily

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {r : ℕ} {V : Finset (Global.FinitePlace K)}
  {R : ∀ (s : ℕ) (U : Finset (Global.FinitePlace K)), ({v // v ∉ U} → Eigenvalues (s+1)) → Prop}
local notation "W" => {v // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool
local notation "Word" => List (Letter)

namespace KPBlockWordExpansion

variable {F F' : List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ}

theorem of_proper (h : KPProperWordExpansion V r F) : KPBlockWordExpansion R V r F := by
  obtain ⟨J,q,z,hb,hs,hz⟩ := h
  exact ⟨J,q,z,hb,hs,fun i hi => Or.inl (hz i hi)⟩

theorem zero : KPBlockWordExpansion R V r (fun _ => 0) := by
  refine ⟨Empty, Empty.elim, Empty.elim, fun w j => ⟨0, fun i => nomatch i⟩, ?_, fun i => nomatch i⟩
  intro l
  exact hasSum_empty

theorem add (h : KPBlockWordExpansion R V r F) (h' : KPBlockWordExpansion R V r F') :
    KPBlockWordExpansion R V r (fun l => F l + F' l) := by
  obtain ⟨J, q, z, hb, hs, hz⟩ := h
  obtain ⟨J', q', z', hb', hs', hz'⟩ := h'
  refine ⟨J ⊕ J', Sum.elim q q', Sum.elim z z', ?_, fun l => ?_, ?_⟩
  · intro w j
    obtain ⟨a, ha⟩ := hb w j
    obtain ⟨b, hb⟩ := hb' w j
    refine ⟨max a b, ?_⟩
    rintro (x | x) hx
    · exact (ha x hx).trans (le_max_left _ _)
    · exact (hb x hx).trans (le_max_right _ _)
  · exact HasSum.sum (f := fun x => Sum.elim q q' x *
      (l.map (heckeLetters (Sum.elim z z' x))).prod) (hs l) (hs' l)
  · rintro (x | x)
    · exact hz x
    · exact hz' x

theorem mul_left (h : KPBlockWordExpansion R V r F) (a : ℂ) :
    KPBlockWordExpansion R V r (fun l => a * F l) := by
  obtain ⟨J, q, z, hb, hs, hz⟩ := h
  have hn (x : J) (hx : a * q x ≠ 0) : q x ≠ 0 := right_ne_zero_of_mul hx
  refine ⟨J, fun x => a * q x, z, ?_, ?_, fun x hx => hz x (hn x hx)⟩
  · intro w j
    obtain ⟨b, hb⟩ := hb w j
    exact ⟨b, fun x hx => hb x (hn x hx)⟩
  · intro l
    simpa only [mul_assoc] using (hs l).mul_left a

theorem sub (h : KPBlockWordExpansion R V r F) (h' : KPBlockWordExpansion R V r F') :
    KPBlockWordExpansion R V r (fun l => F l - F' l) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (h'.mul_left (-1))


theorem sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (F : ι → Word → ℂ)
    (h : ∀ i ∈ s, KPBlockWordExpansion R V r (F i)) :
    KPBlockWordExpansion R V r (fun l => ∑ i ∈ s, a i * F i l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (R := R) (V := V) (r := r))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact KPBlockWordExpansion.add (KPBlockWordExpansion.mul_left (h i (Finset.mem_insert_self _ _)) (a i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end KPBlockWordExpansion

/-- Allowed unramified parameters for an individual correction term.
The ordinary alternative allows residual terms with proper isobaric support. -/
def KPLeviParameter (R : ∀ (s : ℕ) (U : Finset (Global.FinitePlace K)),
    ({v // v ∉ U} → Eigenvalues (s+1)) → Prop) (z : W → Eigenvalues (r+1)) : Prop :=
  (∃ k, k ≠ 1 ∧ ∃ a : Fin k → PositiveRankCuspidalClass K, KPIsobaricBlockProduct (V := V) a z) ∨
  ∃ (k : ℕ) (m : Fin k → ℕ) (U : Fin k → Finset (Global.FinitePlace K))
    (p : ∀ i, {v // v ∉ U i} → Eigenvalues (m i + 1)),
    (∀ i, R (m i) (U i) (p i)) ∧ KPLowerBlockProduct (V := V) z m U p

/-- A trace of an intertwined test, with spherical actions on an orthogonal
family containing its range in the closed span. The factorization is
required only for nonzero diagonal compressions. -/
def KPLeviTraceTerm (R : ∀ (s : ℕ) (U : Finset (Global.FinitePlace K)),
    ({v // v ∉ U} → Eigenvalues (s+1)) → Prop) (V : Finset (Global.FinitePlace K))
    (r : ℕ) (F : List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
    (J : Type) (M : J → Submodule ℂ E) (_ : ∀ i, CompleteSpace (M i))
    (I T : E →L[ℂ] E) (Y : {v // v ∉ V} × Fin (r+2) × Bool → E →L[ℂ] E)
    (z : J → {v // v ∉ V} → Eigenvalues (r+1)),
    F = kpLeviWordTrace (I ∘L T) Y ∧ Pairwise (fun i j => M i ⟂ M j) ∧ IsTraceClass T ∧
    (∀ x, I (T x) ∈ (⨆ i, M i).topologicalClosure) ∧
    (∀ i w, ∀ x ∈ M i, Y w x = heckeLetters (z i) w • x) ∧
    ∀ i, (∃ x ∈ M i, (M i).starProjection (I (T x)) ≠ 0) → KPLeviParameter (V := V) R (z i)

theorem KPLeviTraceTerm.expansion {F : Word → ℂ} (h : KPLeviTraceTerm R V r F) :
    KPBlockWordExpansion R V r F := by
  obtain ⟨E,_,_,_,J,M,_,I,T,Y,z,rfl,ho,ht,hr,hz,hp⟩ := h
  exact kpLeviWordTrace_expansion (I ∘L T) M ho (operatorTrace_comp_comm I T ht).1 hr Y z hz hp

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}

/-- Move the genuine and ordinary corrections to opposite sides of the
scaled identity. The outer coefficients may include Weyl factors and signs. -/
theorem KPGenuineBlockIdentity.of_levi {a : ℂ} {L T : Word → ℂ} {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (b : ι → ℂ) (d : κ → ℂ) (G : ι → Word → ℂ) (H : κ → Word → ℂ)
    (hg : ∀ i ∈ s, KPLeviTraceTerm (KPGenuineBlockSystem hζ c) V r (G i))
    (hh : ∀ j ∈ t, KPBlockWordExpansion (KPGenuineBlockSystem hζ c) V r (H j))
    (he : ∀ l, T l + ∑ i ∈ s, b i * G i l = a * (L l + ∑ j ∈ t, d j * H j l)) :
    KPGenuineBlockIdentity hζ c V r a L T := by
  have h := KPBlockWordExpansion.sub (KPBlockWordExpansion.sum s b G (fun i hi => (hg i hi).expansion))
    (KPBlockWordExpansion.mul_left (KPBlockWordExpansion.sum t d H hh) a)
  have heq : (fun l => a * L l - T l) =
      fun l => (∑ i ∈ s, b i * G i l) - a * ∑ j ∈ t, d j * H j l := by
    ext l
    linear_combination -he l
  unfold KPGenuineBlockIdentity
  rwa [heq]

end Langlands.KazhdanPatterson
