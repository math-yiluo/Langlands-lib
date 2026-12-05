import Langlands.Covering.KazhdanPatterson.KPSegmentSocleFullWord
import Langlands.Covering.KazhdanPatterson.KPSegmentReverseTensor
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle

/-!
# The reversed segment and the full-word formula of a segment head

For a segment `Δ = [a, b]_ρ` with `ν_ρ = ν ^ s`, the reversed segment `Δ.reverse` has the same
base `ρ`, step `-s`, start `-b` and the same number of positions. Its members, in increasing
order of position, are the members of `Δ` in decreasing order. A head `L(Δ)_ω` is a socle of
the induction of the decreasing family (given the socle-head comparison of a segment), hence a
socle `Z(Δ.reverse)_ω`, and the full-word formula for segment socles of either sign gives the
full-word formula for `L(Δ)_ω`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

section Reverse

universe uF uA uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A]
  {σ : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) A}
  {D : ∀ r : ℕ, LocalSplitData (projection (σ r))} {ε : FaithfulCoefficientCharacter A}
  (Δ : KPSegment.{uF, uA, uV} σ D ε)

/-- The reversed segment of `Δ = [a, b]_ρ` with `ν_ρ = ν ^ s`: the same base `ρ`, the step
`-s`, the start `-b = -(a + (b - a + 1) - 1)` and the same number `b - a + 1` of positions. Its
member at the position `i` is `ρ ν ^ ((-s) (-b + i)) = ρ ν ^ (s (b - i))`, the member of `Δ` at
the position `b - a - i`. -/
def KPSegment.reverse : KPSegment.{uF, uA, uV} σ D ε where
  rank := Δ.rank
  rank_pos := Δ.rank_pos
  base := Δ.base
  exponent := -Δ.exponent
  start := -(Δ.start + Δ.length - 1)
  length := Δ.length
  length_pos := Δ.length_pos

/-- The member of the reversed segment at the index `i < b - a + 1` is the member of `Δ` at the
index `b - a - i`. -/
theorem KPSegment.reverse_member (i : ℕ) (hi : i < Δ.length) :
    Δ.reverse.member i = Δ.member (Δ.length - 1 - i) := by
  have hc : ((Δ.length - 1 - i : ℕ) : ℝ) = (Δ.length : ℝ) - 1 - i := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  have h : -Δ.exponent * (((-(Δ.start + (Δ.length : ℤ) - 1) : ℤ) : ℝ) + (i : ℝ)) =
      Δ.exponent * ((Δ.start : ℝ) + ((Δ.length - 1 - i : ℕ) : ℝ)) := by
    rw [hc]
    push_cast
    ring
  simp only [KPSegment.member, KPSegment.reverse]
  rw [h]
  rfl

/-- The family of the reversed segment is the decreasing family of `Δ`. -/
theorem KPSegment.reverse_factors : Δ.reverse.factors = Δ.factorsDown :=
  funext fun i => Δ.reverse_member i i.isLt

end Reverse

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- A head `L(Δ)_ω` is a socle `Z(Δ.reverse)_ω` of the reversed segment, provided that for every
metaplectic tensor product `τ` of the increasing family and `τ'` of the decreasing family, for
the same comparison and central character, some irreducible representation is both a strong head
of the induction of `τ` and a strong socle of the induction of `τ'`. -/
theorem KPSegment.reverse_isKPSegmentSocle_of_head
    (hhead : ∀ (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (G Δ.degree)
          (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
        (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
        (τ τ' : letI := (D Δ.degree).topology;
          GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion Δ.shape (G Δ.degree)) ε),
        IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
          Δ.factors ω τ →
        IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
          Δ.factorsDown ω τ' →
        letI := (D Δ.degree).topology
        ∃ L : GenuineSmoothRep.{u, u, u} (inl (G Δ.degree)) ε,
          Classification.IsIrreducibleHead
            ((kpNormalizedInduction (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj
              τ).obj.representation L.obj.representation ∧
          Classification.IsIrreducibleSocle
            ((kpNormalizedInduction (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj
              τ').obj.representation L.obj.representation)
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (L : letI := (D Δ.degree).topology; GenuineSmoothRep.{u, u, u} (inl (G Δ.degree)) ε)
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L) :
    IsKPSegmentSocle hn hA K H c D ε Δ.reverse ω L := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  obtain ⟨m, τ, hτ, hLh⟩ := hL
  obtain ⟨τ', hτ'⟩ := IsGenuineMetaplecticTensorProduct.exists_segment_factorsDown n hn hA K H c
    D ε Δ m ω τ hτ
  obtain ⟨L', hL'h, hL's⟩ := hhead m ω τ τ' hτ hτ'
  obtain ⟨e₁⟩ := hLh.nonempty_headEquiv
  obtain ⟨e₂⟩ := hL'h.nonempty_headEquiv
  refine ⟨m, τ', ?_, hL's.of_targetEquiv (e₂.symm.trans e₁)⟩
  rw [Δ.reverse_factors]
  exact hτ'

set_option maxHeartbeats 4000000 in
/-- The full-word formula of Kaplan, Lapid and Zou, Proposition 7.2, for a segment head
`L(Δ)_ω`: if the step of `Δ` is the reducibility exponent of its irreducible quasicuspidal base,
and the socle-head comparison `hhead` holds, then for every comparison `m'` the normalized
Jacquet module of `L` along the uniform shape is a metaplectic tensor product of the decreasing
family `(ρ ν_ρ ^ b, …, ρ ν_ρ ^ a)` for `ω`. The covers satisfy the torus law for a skew pairing
whose radical is the subgroup of `n`-th powers, and admit a block comparison for every block
shape. -/
theorem KPSegment.head_fullWord [NeZero n]
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (G k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun i => K (C.size i)) H c) (G s) (MonoidHom.id _)
      (C.leviEmbedding F))
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    (hexpo : IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base Δ.exponent)
    (hhead : ∀ (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (G Δ.degree)
          (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
        (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
        (τ τ' : letI := (D Δ.degree).topology;
          GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion Δ.shape (G Δ.degree)) ε),
        IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
          Δ.factors ω τ →
        IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
          Δ.factorsDown ω τ' →
        letI := (D Δ.degree).topology
        ∃ L : GenuineSmoothRep.{u, u, u} (inl (G Δ.degree)) ε,
          Classification.IsIrreducibleHead
            ((kpNormalizedInduction (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj
              τ).obj.representation L.obj.representation ∧
          Classification.IsIrreducibleSocle
            ((kpNormalizedInduction (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj
              τ').obj.representation L.obj.representation)
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (L : letI := (D Δ.degree).topology; GenuineSmoothRep.{u, u, u} (inl (G Δ.degree)) ε)
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L)
    (m' : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (G Δ.degree)
      (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F)) :
    IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m' hA (fun i => D (Δ.shape.size i)) Δ.length_pos
      Δ.factorsDown ω
      (letI := (D Δ.degree).topology;
        (kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj L) := by
  have h := Δ.reverse.socle_fullWord hn hA K H c D ε hskew hrad hdiag hmap hbase hquasi
    Δ.exponent hexpo (Or.inr rfl) ω L
    (Δ.reverse_isKPSegmentSocle_of_head hn hA K H c D ε hhead ω L hL) m'
  rw [Δ.reverse_factors] at h
  exact h

end Langlands.KazhdanPatterson
