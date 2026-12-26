import Langlands.TraceFormula.Ordinary.SpectralCoefficient

/-! The diagonal of the ordinary coefficient and comparison of the outside sums. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

open Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral

open LeviInputs.Level

universe u v w k l

/-- One outside sum for each occurrence, including constituent multiplicity. -/
structure InducingSum where
  Occ : Type u
  Outside : Occ → Type v
  weight : Occ → ℂ
  disc : ∀ x, Outside x → ℂ
  factor : ∀ x, Outside x → ℂ

namespace InducingSum

variable (A : InducingSum.{u,v})

def term (x : A.Occ) (σ : A.Outside x) : ℂ := A.disc x σ * A.factor x σ

def row (x : A.Occ) : ℂ := A.weight x * ∑' σ, A.term x σ

/-- The Weyl weights and the outside factors agree on the old labels. -/
structure Inclusion (B : InducingSum.{k,l}) where
  occ : A.Occ ↪ B.Occ
  outside : ∀ x, A.Outside x ↪ B.Outside (occ x)
  weight : ∀ x, B.weight (occ x) = A.weight x
  factor : ∀ x σ, B.factor (occ x) (outside x σ) = A.factor x σ

namespace Inclusion

variable {A} {B : InducingSum.{k,l}} (T : A.Inclusion B)

/-- The discrete coefficient on the enlarged set is the extension by zero. -/
structure Discrete : Prop where
  same : ∀ x σ, B.disc (T.occ x) (T.outside x σ) = A.disc x σ
  extra : ∀ x σ, σ ∉ Set.range (T.outside x) → B.disc (T.occ x) σ = 0
  missing : ∀ y, y ∉ Set.range T.occ → ∀ σ, B.disc y σ = 0

variable {T} (h : T.Discrete)

include h
theorem term_eq (x : A.Occ) : B.term (T.occ x) ∘ T.outside x = A.term x := by
  funext σ
  simp only [Function.comp_apply, term, h.same, T.factor]

theorem hasSum_term (x : A.Occ) (z : ℂ) :
    HasSum (A.term x) z ↔ HasSum (B.term (T.occ x)) z := by
  rw [← term_eq h x]
  exact (T.outside x).injective.hasSum_iff fun σ hn => by simp [term, h.extra x σ hn]

theorem row_eq : B.row ∘ T.occ = A.row := by
  funext x
  rw [Function.comp_apply, row, row, T.weight,
    tsum_eq_tsum_of_hasSum_iff_hasSum (fun {_} => (hasSum_term h x _).symm)]

theorem hasSum_row (z : ℂ) : HasSum A.row z ↔ HasSum B.row z := by
  rw [← row_eq h]
  exact T.occ.injective.hasSum_iff fun y hy => by simp [row, term, h.missing y hy]

end Inclusion

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
    {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) (N : S.Levi) (π : L.Rep N)

def diagonalSet (P : L.InducingFamilies.{0}) (N : S.Levi) (π : L.Rep N) :
    Set (P.Occurrence N π) := {x | x.source = N}

def summand (x : P.Occurrence N π) : ℂ :=
  S.weight N x.source * D.weight x.le x.rho x.twist

def diagonal (C : GlobalLabels.{w} P t) (N : S.Levi) (π : L.Rep N) : ℂ :=
  if h : π ∈ P.disc N then C.discrete N ⟨π,h⟩ else 0

def proper : InducingSum where
  Occ := ↥((diagonalSet P N π)ᶜ : Set _)
  Outside x := C.Fibre x.val.rho
  weight x := S.weight N x.val.source
  disc x σ := (C.component x.val.source).data.aDisc σ.val.val.val
  factor x σ := D.ratio x.val.source N σ.val (D.parameter x.val.le x.val.twist)

theorem proper_row :
    (proper D N π).row =
      (summand D N π ∘ Subtype.val : ↥((diagonalSet P N π)ᶜ : Set _) → ℂ) := rfl

theorem mem_disc_of_diagonal (x : P.Occurrence N π) (hx : x ∈ diagonalSet P N π) :
    π ∈ P.disc N := by
  rcases x with ⟨M, h, ρ, ξ, n⟩
  change M = N at hx
  subst M
  have hm : π ∈ P.constituents h ρ ξ := Multiset.count_pos.mp (Fin.pos n)
  have he : π = ρ.val := by simpa only [P.diagonal, Multiset.mem_singleton] using hm
  exact he.symm ▸ ρ.property

theorem diagonal_hasSum :
    HasSum (summand D N π ∘ Subtype.val : diagonalSet P N π → ℂ) (diagonal C N π) := by
  by_cases h : π ∈ P.disc N
  · let ρ : P.disc N := ⟨π,h⟩
    let d : diagonalSet P N π := ⟨P.diagonalOccurrence ρ, rfl⟩
    have he : (summand D N π ∘ Subtype.val) d = diagonal C N π := by
      change S.weight N N * D.weight (le_refl N) ρ 1 = _
      rw [LeviSystem.weight_self, one_mul, D.weight_self, diagonal, dite_eq_left h]
    rw [← he]
    exact hasSum_single d fun x hx => False.elim (hx (Subtype.ext
      (P.occurrence_eq_diagonal ρ x.val x.property)))
  · have : IsEmpty (diagonalSet P N π) :=
      ⟨fun x => h (mem_disc_of_diagonal N π x.val x.property)⟩
    simp [diagonal, h]

/-- Restoring the diagonal turns a sum over the proper occurrences into
the full coefficient, even if the discrete label also occurs by induction. -/
theorem recover {a : ℂ} (h : HasSum (proper D N π).row (a - diagonal C N π)) :
    a = spectralCoefficient D N π := by
  rw [proper_row] at h
  have hs := (diagonal_hasSum D N π).add_compl h
  rw [add_sub_cancel] at hs
  exact hs.tsum_eq.symm

/-- The local diagonal case of extension by zero on the adelic fibres. -/
def DiagonalMatch (C : GlobalLabels.{w} P t) (N : S.Levi) (π : L.Rep N)
    {X : Type*} (a : X → ℂ) : Prop :=
  (∀ h : π ∈ P.disc N, ∃ e : C.Fibre (⟨π,h⟩ : P.disc N) ↪ X,
    (∀ σ, a (e σ) = (C.component N).data.aDisc σ.val.val.val) ∧
    (∀ σ, σ ∉ Set.range e → a σ = 0)) ∧
  (π ∉ P.disc N → ∀ σ, a σ = 0)

theorem diagonal_eq {X : Type*} {a : X → ℂ} (h : DiagonalMatch C N π a) :
    ∑' σ, a σ = diagonal C N π := by
  by_cases hp : π ∈ P.disc N
  · obtain ⟨e, he, hz⟩ := h.1 hp
    rw [diagonal, dite_eq_left hp, C.discrete_eq, ← e.injective.tsum_eq
      (f := a) (fun {σ} ha => Classical.byContradiction fun hn => ha (hz σ hn))]
    exact tsum_congr he
  · simp [diagonal, hp, h.2 hp]

/-- The coefficient comparison in Corollary 10.8 for part (a), given the proper
expansion with its outside sums and the two discrete comparisons. -/
theorem compare {X : Type*} {d : X → ℂ} (hd : DiagonalMatch C N π d)
    {Y : InducingSum.{k,l}} {T : (proper D N π).Inclusion Y} (h : T.Discrete)
    {a : ℂ} (he : HasSum Y.row (a - ∑' σ, d σ)) :
    a = spectralCoefficient D N π := by
  rw [diagonal_eq N π hd] at he
  exact recover D N π ((Inclusion.hasSum_row h _).mpr he)

/-- Outside the ordinary spectrum the comparison gives zero. -/
theorem zero_of_not_mem (hp : π ∉ P.spectrum N)
    {X : Type*} {d : X → ℂ} (hd : DiagonalMatch C N π d)
    {Y : InducingSum.{k,l}} {T : (proper D N π).Inclusion Y} (h : T.Discrete)
    {a : ℂ} (he : HasSum Y.row (a - ∑' σ, d σ)) : a = 0 := by
  rw [compare D N π hd h he]
  exact Classical.byContradiction fun hn => hp (support_spectralCoefficient D N hn)

/-- For part (b) only the vanishing branch of (10.22) is used. An
ordinary adelic parameter restricts to an ordinary parameter at the level. -/
theorem stable_support {Φ Ω : Type*} {X : Φ → Type*} (lift : ∀ φ, X φ → Ω)
    {ordinary : Set Φ} {adelic : Set Ω} (restrict : ∀ φ c, lift φ c ∈ adelic → φ ∈ ordinary)
    {b : Ω → ℂ} (hd : Function.support b ⊆ adelic)
    {g : Φ → ℂ} (he : ∀ φ, φ ∉ ordinary → g φ - ∑' c, b (lift φ c) = 0) :
    Function.support g ⊆ ordinary := by
  intro φ hφ
  by_contra hn
  have hz : ∀ c, b (lift φ c) = 0 :=
    fun c => Classical.byContradiction fun h => hn (restrict φ c (hd h))
  exact hφ (by simpa [hz] using he φ hn)

end InducingSum
end Langlands.Stabilization.Ordinary.Spectral
