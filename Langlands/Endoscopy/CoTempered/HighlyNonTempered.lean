import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # Highly non-tempered summands (AGIKMS Definition 6.4.1 and Lemma 6.4.2) -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis
open scoped Classical

universe u v w i g r o a l

/-- A segment `[x, y]_ρ` with `x, y ∈ ½ℤ` and `y - x ∈ ℤ_{≥ 0}`, recorded by the class `ρ`,
the doubled midpoint `x + y` and the length `y - x + 1`. -/
structure HalfSegment (Λ : Type l) where
  ρ : Λ
  mid : ℤ
  len : ℕ+

/-- Multisegments: finite multisets of segments. -/
abbrev HalfMultisegment (Λ : Type l) := Multiset (HalfSegment Λ)

namespace HalfSegment
variable {Λ : Type l}

/-- The segment `[-α + c, α + c]_ρ` for `a = 2α + 1`, `b = 2β + 1` and `c = β - j`. -/
def translate (ρ : Λ) (a b : ℕ+) (j : ℕ) : HalfSegment Λ := ⟨ρ, (b : ℤ) - 1 - 2 * j, a⟩

/-- The segment `[-α, α]_ρ` for `a = 2α + 1`. -/
def central (ρ : Λ) (a : ℕ+) : HalfSegment Λ := ⟨ρ, 0, a⟩

/-- Twice the number `κ ∈ {1, 1/2}` with `β - κ ∈ ℤ`, for `b = 2β + 1`. -/
def kappaTwice (b : ℕ+) : ℕ := if Even (b : ℕ) then 1 else 2

/-- For `c = β - j`, one has `c ≥ κ` exactly when `j < ⌊b / 2⌋`; so `doubled` below runs over
`c = β, β - 1, …, κ`. -/
theorem lt_half_iff_kappa_le (ρ : Λ) (a b : ℕ+) (j : ℕ) :
    j < (b : ℕ) / 2 ↔ (kappaTwice b : ℤ) ≤ (translate ρ a b j).mid := by
  unfold kappaTwice translate
  rcases Nat.even_or_odd (b : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have he : Even (b : ℕ) := ⟨k, hk⟩
    simp only [he, ite_true]
    omega
  · have he : ¬Even (b : ℕ) := Nat.not_even_iff_odd.mpr ⟨k, hk⟩
    simp only [he, ite_false]
    omega

end HalfSegment

namespace HalfMultisegment
variable {Λ : Type l}

/-- Every segment has positive midpoint. -/
def Positive (m : HalfMultisegment Λ) : Prop := ∀ s ∈ m, 0 < s.mid

/-- `m_GL = [-α + β, α + β]_ρ + [-α + β - 1, α + β - 1]_ρ + ⋯ + [-α - β, α - β]_ρ`. -/
def gl (ρ : Λ) (a b : ℕ+) : HalfMultisegment Λ :=
  (Multiset.range b).map (HalfSegment.translate ρ a b)

/-- `2[-α + β, α + β]_ρ + 2[-α + β - 1, α + β - 1]_ρ + ⋯ + 2[-α + κ, α + κ]_ρ`. -/
def doubled (ρ : Λ) (a b : ℕ+) : HalfMultisegment Λ :=
  2 • (Multiset.range ((b : ℕ) / 2)).map (HalfSegment.translate ρ a b)

/-- The multisegment `m = m₀ + 2[-α + β, α + β]_ρ + ⋯ + 2[-α + κ, α + κ]_ρ` of
Definition 6.4.1. -/
def hnt (m₀ : HalfMultisegment Λ) (ρ : Λ) (a b : ℕ+) : HalfMultisegment Λ :=
  m₀ + doubled ρ a b

theorem positive_doubled (ρ : Λ) (a b : ℕ+) : (doubled ρ a b).Positive := by
  intro s hs
  simp only [doubled, two_nsmul, Multiset.mem_add, or_self, Multiset.mem_map,
    Multiset.mem_range] at hs
  obtain ⟨j, hj, rfl⟩ := hs
  simp only [HalfSegment.translate]
  omega

theorem Positive.hnt {m₀ : HalfMultisegment Λ} (h : m₀.Positive) (ρ : Λ) (a b : ℕ+) :
    (HalfMultisegment.hnt m₀ ρ a b).Positive := by
  intro s hs
  rcases Multiset.mem_add.mp hs with hs | hs
  · exact h s hs
  · exact positive_doubled ρ a b s hs

end HalfMultisegment

/-- `π` is the unique irreducible quotient of `V`: a surjection onto `π` whose kernel is the
kernel of every surjection onto an irreducible smooth representation. -/
def HasHead {H : LocalGroup.{g}} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (V' : Representation ℂ H.X V) (π : H.Irr.{g,r}) : Prop :=
  ∃ q : V'.IntertwiningMap (H.model π).representation, Function.Surjective q ∧
    ∀ U : SmoothRep.{0,g,r} ℂ H.X, U.IsIrreducible →
      ∀ t : V'.IntertwiningMap U.representation, Function.Surjective t →
        t.toLinearMap.ker = q.toLinearMap.ker

/-- Parabolic induction `Δ(s₁) × ⋯ × Δ(s_t) ⋊ σ` for a family of classical groups: the
groups `GL_d(E)`, the degree and the class `ᶜρ^∨` of a unitary supercuspidal `ρ`, the
essentially discrete series `Δ([x, y]_ρ)`, and the standard parabolic subgroups with Levi
`GL × ⋯ × GL × K` among the parabolic models. -/
structure StandardModules (Λ : Type l) where
  linear : ℕ → LocalGroup.{g}
  deg : Λ → ℕ+
  dual : Λ → Λ
  delta : ∀ s : HalfSegment Λ, (linear ((deg s.ρ : ℕ) * s.len)).Irr.{g,r}
  IsStandard : ∀ {H K : LocalGroup.{g}} {t : ℕ} (seg : Fin t → HalfSegment Λ),
    ParabolicModel H.X ((∀ j, (linear ((deg (seg j).ρ : ℕ) * (seg j).len)).X) × K.X) → Prop

namespace StandardModules
variable {Λ : Type l} (S : StandardModules.{g,r,l} Λ)

/-- The rank of the general linear group of `Δ([x, y]_ρ)`. -/
abbrev size (s : HalfSegment Λ) : ℕ := (S.deg s.ρ : ℕ) * s.len

/-- The Levi `GL_{d₁}(E) × ⋯ × GL_{d_t}(E) × K`. -/
abbrev Levi {t : ℕ} (seg : Fin t → HalfSegment Λ) (K : LocalGroup.{g}) :=
  (∀ j, (S.linear (S.size (seg j))).X) × K.X

/-- The representation `Δ(s₁) ⊠ ⋯ ⊠ Δ(s_t) ⊠ σ` of the Levi. -/
abbrev inducing {t : ℕ} (seg : Fin t → HalfSegment Λ) {K : LocalGroup.{g}}
    (σ : K.Irr.{g,r}) :=
  Langlands.Induction.BinaryTensor.external
    (FiniteTensor.external fun j =>
      ((S.linear (S.size (seg j))).model (S.delta (seg j))).representation)
    (K.model σ).representation

/-- An enumeration of the multisegment `m` together with the standard parabolic subgroup of
`H` whose Levi is `GL × ⋯ × GL × K` in that order. -/
structure Induced (H K : LocalGroup.{g}) (m : HalfMultisegment Λ) where
  t : ℕ
  seg : Fin t → HalfSegment Λ
  enum : Finset.univ.val.map seg = m
  model : ParabolicModel H.X (S.Levi seg K)
  standard : S.IsStandard seg model

variable {S}

/-- The induced representation `Δ(s₁) × ⋯ × Δ(s_t) ⋊ σ`. -/
abbrev Induced.ind {H K : LocalGroup.{g}} {m : HalfMultisegment Λ} (L : S.Induced H K m)
    (σ : K.Irr.{g,r}) :=
  L.model.ind (S.inducing L.seg σ)

variable (S)

/-- `I(m) ⋊ τ` is the standard module of `π`: the segments of `m` have positive midpoints,
`τ` is tempered, and `π` is the unique irreducible quotient of the induction with the
segments in an order of non-increasing midpoints. -/
def IsStandardModule {H K : LocalGroup.{g}} (π : H.Irr.{g,r}) (m : HalfMultisegment Λ)
    (τ : K.Irr.{g,r}) : Prop :=
  m.Positive ∧ K.Tempered τ ∧
    ∃ L : S.Induced H K m, Antitone (fun j => (L.seg j).mid) ∧ HasHead (L.ind τ) π

/-- The multisegment of the segments `[-y, -x]_{ᶜρ^∨}`, `[x, y]_ρ ∈ m`. -/
def opposite (m : HalfMultisegment Λ) : HalfMultisegment Λ :=
  m.map fun s => ⟨S.dual s.ρ, -s.mid, s.len⟩

/-- `π ↪ ᶜτ₁^∨|·|^{-s₁} × ⋯ × ᶜτ_r^∨|·|^{-s_r} ⋊ τ`, where `I(m) = τ₁|·|^{s₁} × ⋯ × τ_r|·|^{s_r}`:
an embedding into the induction of the segments of the opposite multisegment in an order of
non-decreasing midpoints. -/
def Embeds {H K : LocalGroup.{g}} (π : H.Irr.{g,r}) (m : HalfMultisegment Λ)
    (τ : K.Irr.{g,r}) : Prop :=
  ∃ L : S.Induced H K (S.opposite m), Monotone (fun j => (L.seg j).mid) ∧
    ∃ ι : (H.model π).representation.IntertwiningMap (L.ind τ), Function.Injective ι

/-- The tempered representations `τ` of Definition 6.4.1: `τ = τ₀` if `κ = 1/2` (`b` even), and
`τ ↪ Δ([-α, α]_ρ) ⋊ τ₀` if `κ = 1` (`b` odd). -/
def HNTTempered (ρ : Λ) (a b : ℕ+) {K₀ K : LocalGroup.{g}} (τ₀ : K₀.Irr.{g,r})
    (τ : K.Irr.{g,r}) : Prop :=
  K.Tempered τ ∧
    (Even (b : ℕ) → (⟨K, τ⟩ : Σ L : LocalGroup.{g}, L.Irr.{g,r}) = ⟨K₀, τ₀⟩) ∧
    (¬Even (b : ℕ) → ∃ L : S.Induced K K₀ {HalfSegment.central ρ a},
      ∃ ι : (K.model τ).representation.IntertwiningMap (L.ind τ₀), Function.Injective ι)

/-- **Definition 6.4.1.** For `ψ_GL = ρ ⊠ S_a ⊠ S_b` and the standard module `I(m₀) ⋊ τ₀` of
`π₀`, the irreducible `π` is highly non-tempered if `I(m) ⋊ τ` is its standard module for
`m = m₀ + 2[-α + β, α + β]_ρ + ⋯ + 2[-α + κ, α + κ]_ρ` and a tempered `τ` as in
`HNTTempered`. -/
def IsHighlyNonTempered {H K₀ : LocalGroup.{g}} (π : H.Irr.{g,r}) (ρ : Λ) (a b : ℕ+)
    (m₀ : HalfMultisegment Λ) (τ₀ : K₀.Irr.{g,r}) : Prop :=
  ∃ (K : LocalGroup.{g}) (τ : K.Irr.{g,r}),
    S.HNTTempered ρ a b τ₀ τ ∧ S.IsStandardModule π (m₀.hnt ρ a b) τ

end StandardModules

/-- The source inputs of Lemma 6.4.2 for the summands of `I_P(π_GL ⊠ π₀)` with `π₀` in the
residual packet of a presentation, and `ψ_GL = ρ ⊠ S_a ⊠ S_b`.

* `ag`: [AG, Lemma 2.2] on `G`.
* `sub`: the Langlands quotient of `I(m) ⋊ τ` embeds in `ᶜτ₁^∨|·|^{-s₁} × ⋯ ⋊ τ`.
* `tadic`: Tadić's formula, with exactness of Jacquet modules, semisimplicity of `I_P(π_M)`,
  central characters and Frobenius reciprocity: at most one summand embeds in
  `ᶜτ₁^∨|·|^{-s₁} × ⋯ ⋊ τ`, and one does for every `τ` of Definition 6.4.1.
* `central`: if `b` is odd, `Δ([-α, α]_ρ) ⋊ τ₀` has a tempered irreducible subrepresentation,
  and at most two of them. -/
structure ExistenceInputs {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {p : B.Presentation x} (N : p.Counts)
    {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (ρ : Λ) (a b : ℕ+) : Prop where
  ag : ∀ (π : (B.group x).Irr.{g,r}) (m : HalfMultisegment Λ) (K' : LocalGroup.{g})
    (τ : K'.Irr.{g,r}), m.Positive → K'.Tempered τ → S.Embeds π m τ → S.IsStandardModule π m τ
  sub : ∀ (π : (B.group x).Irr.{g,r}) (m : HalfMultisegment Λ) (K' : LocalGroup.{g})
    (τ : K'.Irr.{g,r}), S.IsStandardModule π m τ → S.Embeds π m τ
  tadic : ∀ (c : p.Class) (m₀ : HalfMultisegment Λ) (K₀ : LocalGroup.{g}) (τ₀ : K₀.Irr.{g,r}),
    S.IsStandardModule c.val m₀ τ₀ → ∀ (K' : LocalGroup.{g}) (τ : K'.Irr.{g,r}), K'.Tempered τ →
      (∀ s₁ s₂ : N.Summand c.val, S.Embeds (N.label c.val s₁) (m₀.hnt ρ a b) τ →
        S.Embeds (N.label c.val s₂) (m₀.hnt ρ a b) τ → s₁ = s₂) ∧
      (S.HNTTempered ρ a b τ₀ τ → ∃ s, S.Embeds (N.label c.val s) (m₀.hnt ρ a b) τ)
  central : ∀ (c : p.Class) (m₀ : HalfMultisegment Λ) (K₀ : LocalGroup.{g})
    (τ₀ : K₀.Irr.{g,r}), S.IsStandardModule c.val m₀ τ₀ → ¬Even (b : ℕ) →
      (∃ (K' : LocalGroup.{g}) (τ : K'.Irr.{g,r}), S.HNTTempered ρ a b τ₀ τ) ∧
      {y : Σ K' : LocalGroup.{g}, K'.Irr.{g,r} | S.HNTTempered ρ a b τ₀ y.2}.encard ≤ 2

/-- **Lemma 6.4.2.** On the actual maximal induction `I_P(π_GL ⊠ π₀)` of a presentation with one
GL block, split into its marked summands, every inducing occurrence `j` of `π₀` with standard
module `I(m₀) ⋊ τ₀` has a highly non-tempered summand `s`, marked as the occurrence `⟨j, s⟩`
and included in `I_P(π_GL ⊠ π₀)` as a direct summand; it is unique if `b` is even, and there
are at most two otherwise. -/
def HighlyNonTemperedExistenceStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x), p.t = 1 →
    ∀ (N : p.Counts), R.Splitting p N →
    ∀ {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (ρ : Λ) (a b : ℕ+),
    ExistenceInputs N S ρ a b →
    ∀ (j : (B.packet p.residual).Occ) (m₀ : HalfMultisegment Λ) (K₀ : LocalGroup.{g})
      (τ₀ : K₀.Irr.{g,r}), S.IsStandardModule ((B.packet p.residual).label j) m₀ τ₀ →
      (∃ s : N.Summand ((B.packet p.residual).label j),
        S.IsHighlyNonTempered (N.label _ s) ρ a b m₀ τ₀ ∧
        ∃ ι : ((B.group x).model (N.label _ s)).representation.IntertwiningMap
            (R.ind p ((B.packet p.residual).toSupport j)),
          ∃ κ : (R.ind p ((B.packet p.residual).toSupport j)).IntertwiningMap
            ((B.group x).model (N.label _ s)).representation,
            Function.LeftInverse κ ι) ∧
      (Even (b : ℕ) → ∀ s₁ s₂ : N.Summand ((B.packet p.residual).label j),
        S.IsHighlyNonTempered (N.label _ s₁) ρ a b m₀ τ₀ →
        S.IsHighlyNonTempered (N.label _ s₂) ρ a b m₀ τ₀ → s₁ = s₂) ∧
      {s : N.Summand ((B.packet p.residual).label j) |
        S.IsHighlyNonTempered (N.label _ s) ρ a b m₀ τ₀}.encard ≤ 2

end Langlands.Endoscopy.CoTempered
