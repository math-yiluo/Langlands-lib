import Langlands.Ngo.Support.DeltaRegularity
import Langlands.AbelianScheme.AffineDimensionAtProof
import Langlands.AlgebraicGeometry.FlatCodimensionProof

/-! # Codimension bounds for the affine dimension strata -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped ENat

namespace Langlands.Ngo.Support

open AbelianScheme Langlands.AlgebraicGeometry

variable {S : Scheme.{u}} {P : CommGroupScheme S} {d : ℕ} {Z : Set S}

/-- Two minima agree by applying each lower bound at a point attaining the other. -/
theorem HasMinimumAffineDimension.unique {δ ε : ℕ}
    (hδ : HasMinimumAffineDimension P Z δ) (hε : HasMinimumAffineDimension P Z ε) : δ = ε := by
  obtain ⟨s, hs, hsδ⟩ := hδ.1
  obtain ⟨t, ht, htε⟩ := hε.1
  exact le_antisymm (hδ.2 t ht ε htε) (hε.2 s hs δ hsδ)

/-- Every nonempty locus has a least attained affine dimension. -/
theorem existsUnique_minimumAffineDimension (hd : SmoothOfRelativeDimension d P.X.hom)
    (hZ : Z.Nonempty) : ∃! δ : ℕ, HasMinimumAffineDimension P Z δ := by
  classical
  obtain ⟨s, hs⟩ := hZ
  obtain ⟨δ, hδ, _⟩ := (affineDimensionAt S P d hd).1 s
  have h : ∃ n : ℕ, ∃ t ∈ Z, HasAffineDimensionAt P t n := ⟨δ, s, hs, hδ⟩
  have hm : HasMinimumAffineDimension P Z (Nat.find h) :=
    ⟨Nat.find_spec h, fun t ht ε hε => Nat.find_min' h ⟨t, ht, hε⟩⟩
  exact ⟨_, hm, fun _ h' => h'.unique hm⟩

/-- The bound on every stratum is equivalent to the coheight bound at every point. -/
theorem isDeltaRegular_iff :
    IsDeltaRegular P ↔ ∀ (s : S) (δ : ℕ), HasAffineDimensionAt P s δ →
      (δ : ℕ∞) ≤ Order.coheight s := by
  constructor
  · intro h s δ hδ
    exact (h δ).trans (iInf₂_le s hδ)
  · exact fun h δ => le_iInf₂ fun s hs => h s δ hs

/-- Under δ-regularity the minimum on any locus is bounded by its codimension. -/
theorem IsDeltaRegular.minimum_le_codim (h : IsDeltaRegular P)
    (hd : SmoothOfRelativeDimension d P.X.hom) {δ : ℕ}
    (hδ : HasMinimumAffineDimension P Z δ) : (δ : ℕ∞) ≤ schemeCodim Z := by
  refine le_iInf₂ fun s hs => ?_
  obtain ⟨ε, hε, _⟩ := (affineDimensionAt S P d hd).1 s
  exact (Nat.cast_le.mpr (hδ.2 s hs ε hε)).trans (isDeltaRegular_iff.mp h s ε hε)

/-- Flat pullback preserves δ-regularity. -/
theorem IsDeltaRegular.baseChange (h : IsDeltaRegular P)
    (hd : SmoothOfRelativeDimension d P.X.hom) {T : Scheme.{u}} (b : T ⟶ S) [Flat b] :
    IsDeltaRegular ((CommGroupScheme.baseChange b).obj P) := by
  intro δ
  refine (h δ).trans ((flatCodimension T S b).2 _ _ ?_)
  exact fun t ht => ((affineDimensionAt S P d hd).2.2.2 T b t δ).mp ht

/-- At a generic point of an irreducible component, δ-regularity forces affine dimension zero. -/
theorem IsDeltaRegular.zero_of_isMax (h : IsDeltaRegular P)
    (hd : SmoothOfRelativeDimension d P.X.hom) {s : S} (hs : IsMax s) :
    HasAffineDimensionAt P s 0 := by
  obtain ⟨δ, hδ, _⟩ := (affineDimensionAt S P d hd).1 s
  have hle := isDeltaRegular_iff.mp h s δ hδ
  rw [Order.coheight_eq_zero.mpr hs] at hle
  have h0 : δ = 0 := by simpa using hle
  exact h0 ▸ hδ

/-- If affine dimension increases weakly under specialization, the generic value is the minimum. -/
theorem AffineDimensionSpecializes.minimum_iff (h : AffineDimensionSpecializes P)
    (hd : SmoothOfRelativeDimension d P.X.hom) {s : S} (hs : IsGenericPoint s Z) (δ : ℕ) :
    HasMinimumAffineDimension P Z δ ↔ HasAffineDimensionAt P s δ := by
  have hm : ∀ ε : ℕ, HasAffineDimensionAt P s ε → HasMinimumAffineDimension P Z ε :=
    fun ε hε => ⟨⟨s, hs.mem, hε⟩, fun t ht n => h s t (hs.specializes ht) ε n hε⟩
  refine ⟨fun hδ => ?_, hm δ⟩
  obtain ⟨ε, hε, _⟩ := (affineDimensionAt S P d hd).1 s
  exact (hm ε hε).unique hδ ▸ hε

/-- The codimension criteria and consequences of δ-regularity in Ngô §§7.1.5–6. -/
theorem deltaRegularity : DeltaRegularityStatement.{u} := by
  intro S P d hd
  refine ⟨fun _ => existsUnique_minimumAffineDimension hd, isDeltaRegular_iff,
    fun h _ _ => h.minimum_le_codim hd, fun h _ b _ => h.baseChange hd b,
    fun h _ => h.zero_of_isMax hd, fun hsp => ⟨fun _ _ hs => hsp.minimum_iff hd hs,
      fun h _ _ _ _ => h.minimum_le_codim hd, ?_⟩⟩
  intro h
  refine isDeltaRegular_iff.mpr fun s δ hδ => ?_
  have hs : IsGenericPoint s (closure {s}) := isGenericPoint_closure
  exact (h _ hs.isClosed hs.isIrreducible δ ((hsp.minimum_iff hd hs δ).mpr hδ)).trans
    (iInf₂_le s hs.mem)

end Langlands.Ngo.Support
