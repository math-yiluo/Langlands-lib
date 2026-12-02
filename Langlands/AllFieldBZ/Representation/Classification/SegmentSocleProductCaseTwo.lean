import Langlands.AllFieldBZ.Representation.Derivative.RestrictedProductLevel
import Langlands.AllFieldBZ.Representation.Derivative.RestrictionBridge
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductCuspidalEmbedding
import Langlands.AllFieldBZ.Representation.Classification.SegmentContentShift
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductHomogeneityInduction
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductHighestDerivativeStatement
import Langlands.AllFieldBZ.Representation.Classification.CuspidalProductMirabolicSupportShiftStatement
import Langlands.AllFieldBZ.Representation.Classification.CuspidalIntegralTwistFreenessProof

/-!
# The second case of Zelevinsky's 6.3

Let `π = ⟨Δ_1⟩ × π°` with `π°|P` homogeneous, and let `W ≠ 0` inject both into
`π|P` and into the quotient `τ = ⟨Δ_1⟩ × (π°|P)` of BZ77 4.13(a). By Ze80 5.3,
`τ` is homogeneous of the level `λ°` of `π°|P`, so `W` has level `λ°`, and
`W^(λ°)` injects into `τ^(λ°) ≅ ⟨Δ_1⟩ × π°^(λ°)` (BZ77 4.14(a)), which is a
product of segment socles `⟨Δ_1⟩ × ⟨Δ_2⁻⟩ × ⋯ × ⟨Δ_r⁻⟩` (highest derivative of
a segment-socle product). An irreducible subrepresentation of `W^(λ°)` then has
support `Δ_1 + Δ_2⁻ + ⋯ + Δ_r⁻`, and the support shift for cuspidal products
(BZ77 4.7(b)) bounds its `ν`-twist by `Δ_1 + ⋯ + Δ_r`. Integral twist freeness
and the endpoint condition make this impossible.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open CategoryTheory
open scoped TensorProduct

namespace Langlands.AllFieldBZ.Classification.SegmentSocleProductCaseTwo

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Derivative
open Langlands.HarmonicAnalysis
open Langlands.Derivative.LevelCalculus (map_injective_of_exact nontrivial_iff_of_iso)
open LevelCalculus RightMixedLevel RestrictedProductLevel MirabolicProductRestriction
open SegmentProductCuspidalEmbedding SegmentProductSplit SegmentSocleProductHomogeneityInduction
open SegmentContentShift SegmentProductOrderedAssembly

universe uF uV

variable {F : LocalFieldPackage.{uF}}

/-! ## Rank casts -/

section Casts

variable {T : F.TopologicalData}

theorem embedsCuspidal_of_rankCast {a b : ℕ} (hab : a = b)
    {X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier)}
    {S : Multiset (CuspidalDatum.{uV, uF} T)}
    (hX : EmbedsCuspidal T ((generalLinearRankCast T hab).obj X) S) : EmbedsCuspidal T X S := by
  subst hab
  exact hX

variable (T) in
/-- The binary product of rank casts is the rank cast of the binary product. -/
theorem binary_rankCast_obj {a a' b b' : ℕ} (ha : a = a') (hb : b = b') (h : a + b = a' + b') :
    letI := T.topology
    ∀ (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear a F.Carrier))
      (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear b F.Carrier)),
      (T.binaryNormalizedProductFunctor a' b').obj
          ((generalLinearRankCast T ha).obj A, (generalLinearRankCast T hb).obj B) =
        (generalLinearRankCast T h).obj ((T.binaryNormalizedProductFunctor a b).obj (A, B)) := by
  subst ha hb
  intro A B
  rfl

variable (T) in
theorem mirabolicDerivativeOfOrder_rankCast_obj
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology) {a b k : ℕ} (h : a = b)
    (hka : 0 < k ∧ k ≤ a + 1) (hkb : 0 < k ∧ k ≤ b + 1) (c : a + 1 - k = b + 1 - k) :
    letI := T.topology
    ∀ X : SmoothRep.{0, uF, uV} ℂ (mirabolic a F.Carrier),
      (mirabolicDerivativeOfOrder T ψ b k hkb).obj ((mirabolicRankCast T h).obj X) =
        (generalLinearRankCast T c).obj ((mirabolicDerivativeOfOrder T ψ a k hka).obj X) := by
  subst h
  intro X
  rfl

/-- An irreducible representation is nonzero. -/
theorem nontrivial_of_isSegmentSocle {Δ : T.Segment.{uV, uF}}
    {π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier)}
    (h : T.IsSegmentSocle Δ π) : Nontrivial π := by
  let _ := T.topology
  obtain ⟨_, _, hirr, _⟩ := h
  have := (Representation.irreducible_iff_isSimpleModule_asModule π.representation).mp hirr
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear Δ.degree F.Carrier))
    π.representation.asModule

/-- The binary product with one segment socle has the content of the head
and the tail, including a rank-zero tail. -/
theorem embedsCuspidal_binary_cons (Δ : Segment.{uV,uF} T)
    (D : letI := T.topology;
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hD : T.IsSegmentSocle Δ D) {c : ℕ} (d : SegmentProductDatum.{uV,uF} T c)
    (hd : d.HasSegmentSocles) :
    EmbedsCuspidal T ((T.binaryNormalizedProductFunctor Δ.degree c).obj (D, d.induced))
      (Δ.cuspidalContent + d.multisegment.cuspidalContent) := by
  let e := cons Δ D d
  have hcontent : e.multisegment.cuspidalContent =
      Δ.cuspidalContent + d.multisegment.cuspidalContent := by
    rw [cuspidalContent_eq, cuspidalContent_eq d, cons_segments, List.map_cons, List.sum_cons]
  have hemb := embedsCuspidal_induced e (cons_hasSegmentSocles Δ D d hD hd)
  rw [hcontent] at hemb
  obtain ⟨ec⟩ := nonempty_cons_iso_binary Δ D d
  exact hemb.of_iso ec.symm

end Casts

/-! ## The support bound -/

section Core

variable (T : F.TopologicalData) (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
  (hE : Mirabolic.MinusExactnessStatement.{uF, max uF uV} F T)
  (hLD : LeftMixedProductDerivative.{uF, max uF uV} F T)
  (hH : letI := T.topology
    ∀ (k r : ℕ) (ρ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear k F.Carrier))
      (τ : SmoothRep.{0, uF, max uF uV} ℂ (mirabolic r F.Carrier)),
      IsHomogeneous T ψ τ → IsHomogeneous T ψ ((T.leftMixedProductFunctor k r).obj (ρ, τ)))
  (hC : CuspidalProductMirabolicSupportShift.{uF,uV} F T)
include hE hLD hH hC

/-- Let `D × P` embed in a cuspidal product with multiset `S`, let `P|P` be
homogeneous of level `l`, and let `D × (P|P)^(l)` embed in a cuspidal product
with multiset `S'`. If a nonzero `W` injects both into `(D × P)|P` and into
`D × (P|P)`, then `ν · S' ≤ S`. -/
theorem support_shift_le {m n l : ℕ} (hl : 0 < l ∧ l ≤ n + 1) :
    letI := T.topology
    ∀ (D : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + 1) F.Carrier))
      (P : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n + 1) F.Carrier)),
      Nontrivial D →
      IsHomogeneous T ψ ((generalLinearRestriction T n).obj P) →
      level T ψ ((generalLinearRestriction T n).obj P) = l →
      ∀ S S' : Multiset (CuspidalDatum.{uV, uF} T),
      EmbedsCuspidal T ((generalLinearRankCast T
          (show (m + 1) + (n + 1) = (m + n + 1) + 1 by omega)).obj
          ((T.binaryNormalizedProductFunctor (m + 1) (n + 1)).obj (D, P))) S →
      EmbedsCuspidal T ((T.binaryNormalizedProductFunctor (m + 1) (n + 1 - l)).obj
          (D, (mirabolicDerivativeOfOrder T ψ n l hl).obj
            ((generalLinearRestriction T n).obj P))) S' →
      ∀ (W : SmoothRep.{0, uF, max uF uV} ℂ (mirabolic (m + n + 1) F.Carrier))
        (f : W ⟶ (restrictedProduct T m n).obj (D, P))
        (g : W ⟶ (restrictionQuotient T m n).obj (D, P)),
        Function.Injective (SmoothRep.hom f) → Function.Injective (SmoothRep.hom g) →
        Nontrivial W → S'.map (CuspidalDatum.twist 1) ≤ S := by
  let _ := T.topology
  intro D P hD hP hlev S S' hS hS' W f g hf hg hW
  let R := (generalLinearRestriction T n).obj P
  let X := (T.leftMixedProductFunctor (m + 1) n).obj (D, R)
  have hcast : (m + 1) + n = m + n + 1 := by omega
  have hτh : IsHomogeneous T ψ ((restrictionQuotient T m n).obj (D, P)) :=
    isHomogeneous_mirabolicRankCast T ψ hcast X (hH (m + 1) n D R hP)
  have hWl : level T ψ W = l := by
    rw [level_eq_of_isHomogeneous T ψ hτh g hg hW]
    change level T ψ ((mirabolicRankCast T hcast).obj X) = l
    rw [level_mirabolicRankCast]
    have h1 : level T ψ X ≤ level T ψ ((generalLinearRestriction T n).obj P) :=
      level_leftMixed_le T ψ hLD D R
    have h2 : level T ψ ((generalLinearRestriction T n).obj P) ≤ level T ψ X :=
      le_level_leftMixed T ψ hLD D R hD
    omega
  have hk : 0 < l ∧ l ≤ m + n + 1 + 1 := ⟨hl.1, by omega⟩
  have hHND : HasNonzeroDerivative T ψ W l := by
    have := hasNonzeroDerivative_level T ψ W (by omega)
    rwa [hWl] at this
  obtain ⟨_, hWnt⟩ := hHND
  let J := mirabolicDerivativeOfOrder T ψ (m + n + 1) l hk
  have hgJ : Function.Injective (SmoothRep.hom (J.map g)) :=
    map_injective_of_exact (mapsShortExact_mirabolicDerivativeOfOrder T ψ hE _ _ hk) g hg
  have hl' : 0 < l ∧ l ≤ (m + 1) + n + 1 := ⟨hl.1, by omega⟩
  have hτ : J.obj ((restrictionQuotient T m n).obj (D, P)) =
      (generalLinearRankCast T (show (m + 1) + n + 1 - l = m + n + 1 + 1 - l by omega)).obj
        ((mirabolicDerivativeOfOrder T ψ ((m + 1) + n) l hl').obj X) :=
    mirabolicDerivativeOfOrder_rankCast_obj T ψ hcast hl' hk _ X
  obtain ⟨E⟩ := hLD.1 ψ (m + 1) n l hl
  have hE1 : EmbedsCuspidal T ((generalLinearRankCast T
      (show (m + 1) + n + 1 - l = (m + 1) + (n + 1 - l) by omega)).obj
      ((mirabolicDerivativeOfOrder T ψ ((m + 1) + n) l hl').obj X)) S' :=
    hS'.of_iso (E.app (D, R))
  have hE2 : EmbedsCuspidal T (J.obj ((restrictionQuotient T m n).obj (D, P))) S' := by
    rw [hτ]
    exact (embedsCuspidal_of_rankCast _ hE1).rankCast _
  have hE3 : EmbedsCuspidal T (J.obj W) S' := hE2.of_injective (J.map g) hgJ
  obtain ⟨σ, hσ, hσS⟩ := hE3.exists_irreducible (by omega)
  have hsupp := hσS.isSupercuspidalSupport hσ.1
  obtain ⟨r, ρ, hρ, A, hA, hρS, f0, hf0⟩ := hS
  have := hC ψ (m + n + 1) r ρ hρ A hA W
    (f ≫ (generalLinearRestriction T (m + n + 1)).map f0) (hf0.comp hf) l hk hWl σ hσ S' hsupp
  rwa [hρS] at this

end Core

/-! ## The exclusion -/

section Exclusion

variable (T : F.TopologicalData) (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
  (hE : Mirabolic.MinusExactnessStatement.{uF, max uF uV} F T)
  (hLD : LeftMixedProductDerivative.{uF, max uF uV} F T)
  (hH : letI := T.topology
    ∀ (k r : ℕ) (ρ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear k F.Carrier))
      (τ : SmoothRep.{0, uF, max uF uV} ℂ (mirabolic r F.Carrier)),
      IsHomogeneous T ψ τ → IsHomogeneous T ψ ((T.leftMixedProductFunctor k r).obj (ρ, τ)))
  (hC : CuspidalProductMirabolicSupportShift.{uF,uV} F T)
  (hF : SegmentSocleProductHighestDerivativeStatement.{uF,uV} F T)
include hE hLD hH hC hF

/-- The exclusion for a head segment socle `D₀` of `Δ` and a tail datum `td`
whose members do not start right after the end of `Δ`. -/
theorem exclusion_of_head_tail {m n c : ℕ} (Δ : T.Segment.{uV, uF})
    (D₀ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hD₀ : T.IsSegmentSocle Δ D₀) (td : SegmentProductDatum.{uV, uF} T c)
    (htl : 0 < td.length) (htd : td.HasSegmentSocles) (ha : Δ.degree = m + 1)
    (hb : c = n + 1) (hsep : ∀ Δ' ∈ List.ofFn td.segments, Δ'.base ≠ Δ.last.twist 1)
    (hP : IsHomogeneous T ψ
      ((generalLinearRestriction T n).obj ((generalLinearRankCast T hb).obj td.induced))) :
    CaseTwoExclusion T m n ((generalLinearRankCast T ha).obj D₀)
      ((generalLinearRankCast T hb).obj td.induced) := by
  let _ := T.topology
  intro W f g hf hg hW
  obtain ⟨l, hl_def⟩ : ∃ l, l = ∑ i, (td.segments i).rank := ⟨_, rfl⟩
  have hlb : l ≤ c := by
    rw [hl_def]
    calc ∑ i, (td.segments i).rank ≤ ∑ i, (td.segments i).degree :=
          Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (td.segments i).length_pos
      _ = c := td.degree_sum
  have hlpos : 0 < l := by
    have : Nonempty (Fin td.length) := ⟨⟨0, by omega⟩⟩
    rw [hl_def]
    exact Finset.sum_pos (fun i _ => (td.segments i).rank_pos) Finset.univ_nonempty
  have hl : 0 < l ∧ l ≤ n + 1 := ⟨hlpos, by omega⟩
  obtain ⟨hvan, ⟨d', hd'seg, hd'soc, ⟨eY⟩⟩, hone⟩ := hF ψ _ td htd l hlb hl_def
  change List.ofFn d'.segments = (List.ofFn td.segments).filterMap lower at hd'seg
  have hsingle : d'.length = 0 → ∀ i, (td.segments i).length = 1 := by
    intro h0 i
    have hnil := hd'seg.symm.trans (List.ofFn_eq_nil_iff.mpr h0)
    have hi := List.filterMap_eq_nil_iff.mp hnil (td.segments i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have := (td.segments i).length_pos
    by_cases h2 : 2 ≤ (td.segments i).length
    · simp [lower, h2] at hi
    · omega
  have hY : Nontrivial ((generalLinearDerivative T ψ c l hlb).obj td.induced) := by
    rcases Nat.eq_zero_or_pos d'.length with h0 | h0
    · exact Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hone (hsingle h0)]; exact one_pos)
    · have hblocks : ∀ i, Nontrivial (d'.blocks i) := fun i =>
        nontrivial_of_isSegmentSocle (hd'soc i)
      exact (nontrivial_iff_of_iso eY).mpr
        (ProductVanishing.nontrivial_normalizedProduct T d'.shape d'.blocks hblocks ⟨0, h0⟩)
  have hlev : level T ψ ((generalLinearRestriction T n).obj
      ((generalLinearRankCast T hb).obj td.induced)) = l := by
    rw [level_eq_iff T ψ hlpos]
    refine ⟨by omega,
      (nontrivial_generalLinearDerivative_iff T ψ hb hlb hlpos _).mp hY, ?_⟩
    intro j hj hjn hnd
    have hj' : j ≤ c := by omega
    have := (nontrivial_generalLinearDerivative_iff T ψ hb hj' (by omega)
      _).mpr hnd
    exact not_subsingleton _ (hvan j hj' hj)
  have hDnt : Nontrivial ((generalLinearRankCast T ha).obj D₀) :=
    (RestrictionBridge.nontrivial_generalLinearRankCast_iff T ha D₀).mpr
      (nontrivial_of_isSegmentSocle hD₀)
  have hc : c - l = n + 1 - l := by omega
  have hS'0 : EmbedsCuspidal T ((T.binaryNormalizedProductFunctor Δ.degree (c - l)).obj
      (D₀, (generalLinearDerivative T ψ c l hlb).obj td.induced))
      (Δ.cuspidalContent + d'.multisegment.cuspidalContent) :=
    (embedsCuspidal_binary_cons Δ D₀ hD₀ d' hd'soc).of_iso
      ((T.binaryNormalizedProductFunctor _ _).mapIso (Iso.prod (Iso.refl D₀) eY))
  have hS' : EmbedsCuspidal T ((T.binaryNormalizedProductFunctor (m + 1) (n + 1 - l)).obj
      ((generalLinearRankCast T ha).obj D₀, (mirabolicDerivativeOfOrder T ψ n l hl).obj
        ((generalLinearRestriction T n).obj ((generalLinearRankCast T hb).obj td.induced))))
      (Δ.cuspidalContent + d'.multisegment.cuspidalContent) := by
    rw [← generalLinearDerivative_obj_eq_cast T ψ hb hlb hl hc td.induced,
      binary_rankCast_obj T ha hc (by omega) D₀ _]
    exact hS'0.rankCast _
  have hS : EmbedsCuspidal T ((generalLinearRankCast T
      (show (m + 1) + (n + 1) = (m + n + 1) + 1 by omega)).obj
      ((T.binaryNormalizedProductFunctor (m + 1) (n + 1)).obj
        ((generalLinearRankCast T ha).obj D₀, (generalLinearRankCast T hb).obj td.induced)))
      (Δ.cuspidalContent + td.multisegment.cuspidalContent) := by
    rw [binary_rankCast_obj T ha hb (by omega) D₀ td.induced]
    exact ((embedsCuspidal_binary_cons Δ D₀ hD₀ td htd).rankCast _).rankCast _
  have key := support_shift_le T ψ hE hLD hH hC hl _ _ hDnt hP hlev _ _ hS hS' W f g hf hg hW
  rw [cuspidalContent_eq td, cuspidalContent_eq d', hd'seg] at key
  exact not_map_twist_le (cuspidalIntegralTwistFreeness T) Δ (List.ofFn td.segments) hsep key

end Exclusion

end Langlands.AllFieldBZ.Classification.SegmentSocleProductCaseTwo
