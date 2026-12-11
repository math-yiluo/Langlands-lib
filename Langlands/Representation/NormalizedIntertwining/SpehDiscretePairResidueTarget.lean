import Langlands.Representation.Classification.ProductCommutation
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Representation.NormalizedIntertwining.SpehBlockRightEnds
import Langlands.Representation.NormalizedIntertwining.SegmentCenterShift

/-!
# The cuspidal left end of the inverse transpose of `d × d' × J(δ, -a, 0)`

For the head `Z` of `ν^c Δu` and a Speh block `S` for `(δ, a)` whose twisted rows lie in
`ν^c Δu`, `Z` commutes with the rows. So `θ(Z × S[c - a/2])` embeds into a product whose first
factor is the smooth dual of the beginning of `ν^c Δu` (`hasLeftEnd_itPullback_pair`). This is
the target half of Mœglin–Waldspurger, §I.6.2, assertion (5). See the paired Markdown.
-/

noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory

namespace Langlands.NormalizedIntertwining.SpehDiscretePairResidueTarget

open GeneralLinear PadicField.TopologicalData Classification MoeglinWaldspurger.Derivation
open Classification.ProductCommutation Classification.CuspidalProductContragredient

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

section LeftEnd

/-- `X` embeds, up to rank transport, into a binary product `A × W` with `W` of positive
rank: the supercuspidal `A` is a left end of `X`. -/
def HasLeftEnd {d m : ℕ}
    (A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := d))
    (X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)) :
    Prop :=
  ∃ (w : ℕ) (W : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear w F.Carrier)),
    0 < w ∧ Embeds T X (letI := T.topology; (T.binaryNormalizedProductFunctor d w).obj (A.obj, W))

variable {T}

theorem HasLeftEnd.of_embeds {d m m' : ℕ}
    {A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := d)}
    {X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    {X' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m' F.Carrier)}
    (h : HasLeftEnd T A X) (e : Embeds T X' X) : HasLeftEnd T A X' := by
  obtain ⟨w, W, hw, hX⟩ := h
  exact ⟨w, W, hw, e.trans hX⟩

/-- A left end of the first factor of a binary product is a left end of the product. -/
theorem HasLeftEnd.binary {d m y : ℕ} (hd : 0 < d) (hy : 0 < y)
    {A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := d)}
    {X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    (h : HasLeftEnd T A X)
    (Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear y F.Carrier)) :
    HasLeftEnd T A (letI := T.topology; (T.binaryNormalizedProductFunctor m y).obj (X, Y)) := by
  let := T.topology
  obtain ⟨w, W, hw, hX⟩ := h
  refine ⟨w + y, (T.binaryNormalizedProductFunctor w y).obj (W, Y), Nat.add_pos_left hw y, ?_⟩
  exact (Embeds.binary hX (CastIso.refl Y).embeds).castIso_right
    (castIso_assoc hd hw hy A.obj W Y)

end LeftEnd

section Heads

/-- **Left end of the inverse transpose of a segment head.** If `Z` is the head of a segment
`Γ` of length at least two whose beginning is represented by `A`, then `θZ` has the smooth
dual `dualRep A` as a left end. -/
theorem hasLeftEnd_itPullback_of_isSegmentHead (Γ : T.Segment.{max uF uV, uF})
    (hΓ : 2 ≤ Γ.length)
    (Z : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier))
    (hZ : T.IsSegmentHead Γ Z)
    (A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Γ.rank))
    (hA : Γ.base.IsRepresentedBy A) :
    HasLeftEnd T (dualRep T A) (hermitianItPullback F T Z) := by
  let := T.topology
  obtain ⟨j, hj⟩ := hZ.decreasingSocleEmbedding A hA
  have h1 : Embeds T (hermitianItPullback F T Z)
      (hermitianItPullback F T (T.segmentInducedDown A.obj Γ.length Γ.rank_pos)) :=
    LeftReducedHomVanishing.Embeds.itPullback (embeds_of_isSubrepresentation ⟨SmoothRep.ofHom j, hj⟩)
  obtain ⟨e⟩ := hermitianItPullbackProductIso F T Γ.degree_pos
    (BlockShape.uniform Γ.length Γ.rank Γ.rank_pos) (T.segmentFactorsDown A.obj Γ.length Γ.rank_pos)
  have hlen : (BlockShape.uniform Γ.length Γ.rank Γ.rank_pos).reverse.length =
      (Γ.length - 2) + 2 := by
    change Γ.length = _
    omega
  have h2 := castIso_product_head T _ hlen (fun i => hermitianItPullback F T
    (T.segmentFactorsDown A.obj Γ.length Γ.rank_pos i.rev))
  let i₀ : Fin (BlockShape.uniform Γ.length Γ.rank Γ.rank_pos).length :=
    ((BlockShape.uniform Γ.length Γ.rank Γ.rank_pos).reverse.headIndex hlen).rev
  have hi₀ : (((Γ.length - 1 - (i₀ : ℕ) : ℕ) : ℝ)) = 0 := by
    have : (i₀ : ℕ) = Γ.length - 1 := by
      simp only [i₀, Fin.val_rev, BlockShape.headIndex, Fin.val_cast, Fin.val_zero]
      change Γ.length - (0 + 1) = Γ.length - 1
      rfl
    rw [this, Nat.sub_self, Nat.cast_zero]
  have e0 : T.segmentFactor A.obj (((Γ.length - 1 - (i₀ : ℕ) : ℕ) : ℝ)) ≅ A.obj := by
    rw [hi₀]
    exact SmoothRep.mkIso (equivOfRepresentationEq
      (realPowerTwist_zero (T.determinantNorm Γ.rank) A.obj.representation))
  obtain ⟨eGK⟩ := LeftReducedHomVanishing.nonempty_itPullback_iso_dualRep T Γ.rank_pos A
  have h3 : CastIso T (hermitianItPullback F T
      (T.segmentFactorsDown A.obj Γ.length Γ.rank_pos i₀)) (dualRep T A).obj :=
    castIso_of_iso (LeftReducedHomVanishing.itPullbackIso T e0 ≪≫ eGK)
  exact ⟨_, _, BlockShape.tailRank_pos _ hlen, (h1.castIso_right (castIso_of_iso e)).castIso_right
    (h2.trans (CastIso.binary h3 (CastIso.refl _)))⟩

/-- A segment head commutes with the twist of a segment head whose segment is not linked
with its own. -/
theorem commutes_twist_of_isSegmentHead (Γ : T.Segment.{max uF uV, uF})
    (Z : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier))
    (hZ : T.IsSegmentHead Γ Z) {n : ℕ}
    (δ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (Δ : T.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n) (hδ : T.IsSegmentHead Δ (hΔ.symm ▸ δ))
    (x : ℂ) (hun : ¬ Γ.IsLinked (complexTwistSegment T x Δ)) :
    Commutes T Z (letI := T.topology;
      δ.twist (T.determinantComplexPower n x) (T.isOpen_ker_determinantComplexPower n x)) := by
  subst hΔ
  exact castIso_head_swap (κ := complexTwistSegment T x Δ) hZ
    (isSegmentHead_complexTwistSegment T Δ δ hδ x) hun

/-- Segments one of which contains the other are not linked. -/
theorem not_isLinked_of_support_subset {Γ κ : T.Segment.{max uF uV, uF}}
    (h : κ.support ⊆ Γ.support) : ¬ Γ.IsLinked κ :=
  fun hl => hl.2.1 h

/-- The rows `ν^(c - j) Δ`, `j ≤ a`, of `J(δ, -a, 0)[c]` lie in `ν^c Δu` for a segment `Δu`
beginning at `ν^(-(a+1))` times the beginning of `Δ` and of length greater than
`Δ.length + a`. -/
theorem complexTwistSegment_support_subset (Δ Δu : T.Segment.{max uF uV, uF}) (a : ℕ)
    (hbase : Δu.base = Δ.base.twist (-((a : ℝ) + 1))) (hlen : Δ.length + a < Δu.length)
    (c : ℂ) (j : ℕ) (hj : j ≤ a) :
    (complexTwistSegment T (c - (j : ℂ)) Δ).support ⊆ (complexTwistSegment T c Δu).support := by
  rintro _ ⟨m, hm, rfl⟩
  refine ⟨m + (a - j) + 1, by simp only [complexTwistSegment_length] at hm ⊢; omega, ?_⟩
  simp only [Segment.member, complexTwistSegment_base, hbase, cuspidalComplexTwist_twist,
    CuspidalDatum.twist_twist]
  have hκ : cuspidalComplexTwist T (c - (j : ℂ)) Δ.base =
      (cuspidalComplexTwist T c Δ.base).twist (-(j : ℝ)) :=
    cuspidalComplexTwist_eq_twist T Δ.base (by push_cast; ring)
  rw [hκ, CuspidalDatum.twist_twist]
  congr 1
  push_cast [Nat.cast_sub hj]
  ring

end Heads

section Speh

variable {ψ : letI := F.canonicalTopologicalData.topology
    HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

/-- The parameter `s_i = a/2 - (rev i) + z` of the twisted reversed induction containing
`J(δ, -a/2, a/2)[z]`. -/
abbrev spehRowParameter (a n : ℕ) (hn : 0 < n) (z : ℂ) :
    Fin (permutedShape (BlockShape.uniform (a + 1) n hn) Fin.revPerm).length → ℂ :=
  fun i => permutedParameter Fin.revPerm (fun j => (((a : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) i + z

/-- A twisted Speh block for `(δ, a)` embeds into the reversed induction of the rows
`δ[a/2 - (a - i) + z]` (the increasing order). -/
theorem IsSpehBlock.embeds_twist {n : ℕ} {hn : 0 < n}
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)} {a : ℕ}
    {S : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((a + 1) * n) F.Carrier)}
    (hS : IsSpehBlock F ψ ν hn δ a S) (z : ℂ) :
    Embeds F.canonicalTopologicalData
      (letI := F.canonicalTopologicalData.topology;
        S.twist (F.canonicalTopologicalData.determinantComplexPower ((a + 1) * n) z)
          (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower ((a + 1) * n) z))
      (induced F.canonicalTopologicalData (permutedShape (BlockShape.uniform (a + 1) n hn)
        Fin.revPerm) (permutedBlocks Fin.revPerm (fun _ => δ)) (spehRowParameter a n hn z)) := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨A, -, ⟨E⟩⟩ := hS
  obtain ⟨-, e, -, he, -⟩ := exists_imageFactorization A E
  let f := (SmoothRep.twistFunctor
    (F.canonicalTopologicalData.determinantComplexPower ((a + 1) * n) z)
    (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower ((a + 1) * n) z)).map
    (SmoothRep.ofHom e)
  let E2 := inducedCenterShiftEquiv (T := F.canonicalTopologicalData)
    (B := permutedShape (BlockShape.uniform (a + 1) n hn) Fin.revPerm)
    (π := permutedBlocks (B := BlockShape.uniform (a + 1) n hn) Fin.revPerm (fun _ => δ))
    (permutedParameter (B := BlockShape.uniform (a + 1) n hn) Fin.revPerm
      (fun j => (((a : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ))) z
  exact embeds_of_isSubrepresentation (isSubrepresentation_trans ⟨f, he⟩
    (isSubrepresentation_of_iso' (SmoothRep.mkIso E2)))

/-- **The pair `d' × J(δ, -a, 0)`.** Let `S` be a Speh block for `(δ, a)`, `δ` the head of `Δ`,
and `Z` the head of `ν^c Δu` for a segment `Δu` beginning at `ν^(-(a+1))` times the beginning of
`Δ` and longer than `Δ.length + a`. Then the inverse transpose of `Z × S[c - a/2]` has the dual
of the beginning of `ν^c Δu` as a left end: `Z` commutes with the rows of `S[c - a/2]`, all
contained in `ν^c Δu`, so `Z × S[c - a/2]` embeds into `(rows) × Z`. -/
theorem hasLeftEnd_itPullback_pair {n : ℕ} {hn : 0 < n}
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)} {a : ℕ}
    {S : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((a + 1) * n) F.Carrier)}
    (hS : IsSpehBlock F ψ ν hn δ a S)
    (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
    (hδ : F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ δ))
    (Δu : F.canonicalTopologicalData.Segment.{max uF uV, uF})
    (hbase : Δu.base = Δ.base.twist (-((a : ℝ) + 1))) (hlen : Δ.length + a < Δu.length) (c : ℂ)
    (Z : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δu.degree F.Carrier))
    (hZ : F.canonicalTopologicalData.IsSegmentHead
      (complexTwistSegment F.canonicalTopologicalData c Δu) Z)
    (A : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δu.rank))
    (hA : (complexTwistSegment F.canonicalTopologicalData c Δu).base.IsRepresentedBy A) :
    HasLeftEnd F.canonicalTopologicalData (dualRep F.canonicalTopologicalData A)
      (hermitianItPullback F F.canonicalTopologicalData
        (letI := F.canonicalTopologicalData.topology;
          (F.canonicalTopologicalData.binaryNormalizedProductFunctor Δu.degree
            ((a + 1) * n)).obj (Z, S.twist
              (F.canonicalTopologicalData.determinantComplexPower ((a + 1) * n) (c - (a : ℂ) / 2))
              (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower ((a + 1) * n)
                (c - (a : ℂ) / 2))))) := by
  let := F.canonicalTopologicalData.topology
  have hpos : 0 < (a + 1) * n := Nat.mul_pos a.succ_pos hn
  have hS' := IsSpehBlock.embeds_twist hS (c - (a : ℂ) / 2)
  have hcomm : Commutes F.canonicalTopologicalData Z
      (induced F.canonicalTopologicalData (permutedShape (BlockShape.uniform (a + 1) n hn)
        Fin.revPerm) (permutedBlocks Fin.revPerm (fun _ => δ))
        (spehRowParameter a n hn (c - (a : ℂ) / 2))) := by
    refine Commutes.product Δu.degree_pos a _ rfl _ (fun i => ?_)
    let i' : Fin (BlockShape.uniform (a + 1) n hn).length :=
      (Fin.revPerm : Equiv.Perm (Fin (BlockShape.uniform (a + 1) n hn).length))⁻¹ i
    have hx : spehRowParameter a n hn (c - (a : ℂ) / 2) i = c - (((i' : ℕ) : ℝ) : ℂ) := by
      simp only [spehRowParameter, permutedParameter]
      push_cast
      ring
    have hj : (i' : ℕ) ≤ a := by
      have h := i'.isLt
      change _ < a + 1 at h
      omega
    have hun := not_isLinked_of_support_subset F.canonicalTopologicalData
      (complexTwistSegment_support_subset F.canonicalTopologicalData Δ Δu a hbase hlen c _ hj)
    have hx' : spehRowParameter a n hn (c - (a : ℂ) / 2) i = c - ((i' : ℕ) : ℂ) := by
      rw [hx]
      norm_cast
    rw [← hx'] at hun
    exact commutes_twist_of_isSegmentHead F.canonicalTopologicalData
      (complexTwistSegment F.canonicalTopologicalData c Δu) Z hZ δ Δ hΔ hδ _ hun
  have h1 := (Embeds.binary (CastIso.refl Z).embeds hS').castIso_right hcomm
  have h2 := LeftReducedHomVanishing.Embeds.itPullback h1
  have h3 := LeftReducedHomVanishing.castIso_itPullback_binary F.canonicalTopologicalData hpos
    Δu.degree_pos (induced F.canonicalTopologicalData (permutedShape
      (BlockShape.uniform (a + 1) n hn) Fin.revPerm) (permutedBlocks Fin.revPerm (fun _ => δ))
      (spehRowParameter a n hn (c - (a : ℂ) / 2))) Z
  have hΓ : 2 ≤ (complexTwistSegment F.canonicalTopologicalData c Δu).length := by
    simp only [complexTwistSegment_length]
    have := Δ.length_pos
    omega
  have hZend := hasLeftEnd_itPullback_of_isSegmentHead F.canonicalTopologicalData
    (complexTwistSegment F.canonicalTopologicalData c Δu) hΓ Z hZ A hA
  exact (hZend.binary Δu.rank_pos hpos _).of_embeds (h2.castIso_right h3)

end Speh

end Langlands.NormalizedIntertwining.SpehDiscretePairResidueTarget
