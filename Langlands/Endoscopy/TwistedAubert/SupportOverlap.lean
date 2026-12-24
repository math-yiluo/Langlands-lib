import Langlands.Endoscopy.TwistedAubert.JacquetExchange

/-! # Comparing a support filtration with its transform -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.SupportExchange
open Representation

universe u v w z
variable {G : Type u} [Group G] {R : Rep.{v} ℂ G} {k : ℕ}
  {F : ObjectRepFiltration R k} {T : Module.End ℂ R} {τ : Equiv.Perm (Fin k)} {i j : Fin k}

/-- The intersection of two upper steps, one transformed, is the sum of the
intersections obtained by lowering one of the two indices. -/
def VanishingOverlap (F : ObjectRepFiltration R k) (T : Module.End ℂ R) (i j : Fin k) : Prop :=
  ∀ x ∈ upper F i, T x ∈ upper F j → ∃ y ∈ small F i, T (x - y) ∈ small F j

theorem VanishingOverlap.left (h : Subsingleton (F.gradedRepresentation i)) :
    VanishingOverlap F T i j := by
  intro x hx _
  exact ⟨x,(F.gradedProjection_eq_zero_iff i ⟨x,hx⟩).mp (h.elim _ _),by simp⟩

theorem VanishingOverlap.right (h : Subsingleton (F.gradedRepresentation j)) :
    VanishingOverlap F T i j := by
  intro x _ hx
  refine ⟨0,(small F i).zero_mem,?_⟩
  rw [sub_zero]
  exact (F.gradedProjection_eq_zero_iff j ⟨T x,hx⟩).mp (h.elim _ _)

private theorem reduce (h : ∀ j, j ≠ τ i → VanishingOverlap F T i j)
    (a : Fin (k+1)) (x : R) (hx : x ∈ upper F i) (ht : T x ∈ F.subrepresentation a) :
    ∃ y ∈ small F i, T (x-y) ∈ upper F (τ i) ∧ (a ≤ (τ i).castSucc → T (x-y) = 0) := by
  induction a using Fin.induction generalizing x with
  | zero =>
    rw [F.subrepresentation_zero] at ht
    have he : T x = 0 := ht
    exact ⟨0,(small F i).zero_mem,by simp [he]⟩
  | succ j ih =>
    by_cases he : j = τ i
    · subst j
      refine ⟨0,(small F i).zero_mem,?_,fun ha => (not_lt_of_ge ha Fin.castSucc_lt_succ).elim⟩
      rw [sub_zero]
      exact ht
    obtain ⟨y,hy,he'⟩ := h j he x hx ht
    have hu : y ∈ upper F i := F.monotone_subrepresentation (Fin.castSucc_le_succ i) hy
    obtain ⟨b,hb,hb',hb''⟩ := ih (x-y) ((upper F i).sub_mem hx hu) he'
    refine ⟨y+b,(small F i).add_mem hy hb,?_⟩
    rw [← sub_sub]
    exact ⟨hb',fun ha => hb'' ((Fin.castSucc_le_succ j).trans ha)⟩

/-- Descent through the second filtration suffices to test the exchange of
all grades. No splitting of either filtration as representations is needed. -/
theorem of_vanishingOverlap (ht : Function.Involutive τ) (hs : Function.Involutive T)
    (h : ∀ i j, j ≠ τ i → VanishingOverlap F T i j) : SupportExchange F T τ where
  twice := ht
  square := hs
  lower i x hx hy := by
    obtain ⟨y,hm,_,he⟩ := reduce (h i) (τ i).castSucc x hx hy
    have : x - y = 0 := hs.injective ((he le_rfl).trans (map_zero T).symm)
    rw [sub_eq_zero.mp this]
    exact hm
  lift i x hx := by
    obtain ⟨y,hm,he,_⟩ := reduce (h i) (Fin.last k) x hx
      (by rw [F.subrepresentation_last]; exact Submodule.mem_top)
    exact ⟨y,hm,he⟩

variable {N : Type w} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    {V : Type z} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ N V}
    {S : Fin (k+1) → Subrepresentation ρ} {U : Module.End ℂ V}

/-- A single intersection can be tested before passage to coinvariants,
even when exchange on the entire space of sections is unavailable. -/
theorem VanishingOverlap.descend (i j : Fin k) (hsq : Function.Involutive U)
    (hN : ∀ s : Finset N, ∃ K : OpenSubgroup N,
      IsCompact (K : Set N) ∧ ∀ g ∈ s, g ∈ K)
    (hρ : IsSmooth ρ) (q : V →ₗ[ℂ] R)
    (he : ∀ x y, q x = q y ↔ Coinvariants.mk ρ x = Coinvariants.mk ρ y)
    (hU : ∀ x, T (q x) = q (U x))
    (hs : ∀ a x, x ∈ F.subrepresentation a ↔ ∃ y ∈ S a, q y = x)
    (hst : ∀ g x, U x ∈ S j.succ → U (ρ g x) ∈ S j.succ)
    (h : ∀ x ∈ S i.succ, U x ∈ S j.succ → ∃ y ∈ S i.castSucc, U (x - y) ∈ S j.castSucc) :
    VanishingOverlap F T i j := by
  intro x hx ht
  obtain ⟨v,hv,rfl⟩ := (hs _ _).mp hx
  obtain ⟨w,hw,hwv⟩ := (hs _ _).mp ht
  let B : Subrepresentation ρ := ⟨(S j.succ).toSubmodule.comap U,fun g x h => hst g x h⟩
  have hb : U w ∈ B := by
    change U (U w) ∈ S j.succ
    rw [hsq]
    exact hw
  have eq : q v = q (U w) := by rw [← hU,hwv,hU,hU,hsq]
  obtain ⟨z,hz,hb',heq⟩ := common_average hN hρ (S i.succ) B hv hb ((he _ _).mp eq)
  obtain ⟨y,hy,hy'⟩ := h z hz hb'
  refine ⟨q y,(hs _ _).mpr ⟨y,hy,rfl⟩,(hs _ _).mpr ⟨_,hy',?_⟩⟩
  rw [← hU,map_sub,(he _ _).mpr heq]

end Langlands.Endoscopy.TwistedAubert.SupportExchange

namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
open GeneralLinear Geometric Aubert.ActualCutComplex SupportExchange

universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {n : ℕ} {Y : GLComplex.{u,v} D n} {s : Cuts n} (L : Y.Columns)
    (O : SupportOrder D L.shape (Aubert.ActualCutComplex.shape s))

set_option maxHeartbeats 1000000 in
theorem overlap_of_sections (hs : reflect s = s) (hsq : Function.Involutive Y.T)
    (i j : Fin O.length) (h : ∀ x ∈ L.sections O i.succ, Y.T x ∈ L.sections O j.succ →
      ∃ y ∈ L.sections O i.castSucc, Y.T (x-y) ∈ L.sections O j.castSucc) :
    VanishingOverlap (L.support O) (Y.stableValue hs) i j := by
  let := D.topology
  let C := Aubert.ActualCutComplex.shape s
  let := D.unipotentRadicalTopologicalGroup C
  exact VanishingOverlap.descend (U := Y.T.toLinearMap) i j hsq
    (Parabolic.unipotentFiniteContainment E D C)
    (Parabolic.isSmooth_radical E D C (action D Y.A) Y.A.property)
    (C.jacquetMk (action D Y.A)) (fun _ _ => Iff.rfl) (Y.stableValue_mk hs)
    (L.mem_support O) (L.sections_stable O hs j.succ) h

theorem exchange_of_overlap (hs : reflect s = s) (hsq : Function.Involutive Y.T)
    {τ : Equiv.Perm (Fin O.length)} (ht : Function.Involutive τ) (hn : 0 < n)
    (h : ∀ i j, j ≠ τ i → whole (O.index i) → whole (O.index j) →
      VanishingOverlap (L.support O) (Y.stableValue hs) i j) :
    SupportExchange (L.support O) (Y.stableValue hs) τ := by
  refine of_vanishingOverlap ht ?_ ?_
  · intro x
    obtain ⟨v,rfl⟩ := (Aubert.ActualCutComplex.shape s).jacquetMk_surjective (action D Y.A) x
    rw [Y.stableValue_mk,Y.stableValue_mk,hsq]
  · intro i j he
    by_cases hi : whole (O.index i)
    · by_cases hj : whole (O.index j)
      · exact h i j he hi hj
      · exact VanishingOverlap.right (L.support_vanish O hn j hj)
    · exact VanishingOverlap.left (L.support_vanish O hn i hi)

end Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
