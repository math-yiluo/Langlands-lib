import Langlands.Representation.Classification.LeftReducedHomVanishing
import Langlands.Representation.Classification.LeftCuspidalDerivativeProof
import Langlands.Representation.Classification.MoeglinWaldspurgerDatumReduced
import Langlands.Representation.Classification.SegmentSocleContragredient
import Langlands.Representation.CuspidalSupport.CuspidalEmbeddingProof
import Langlands.Representation.Derivative.GeneralLinearDerivativeFiniteLengthProof
import Langlands.Representation.NormalizedIntertwining.SpehBlockUnitarizability
import Langlands.Representation.NormalizedIntertwining.DiscretePairLinkage
import Langlands.Representation.NormalizedIntertwining.QuotientImageCore
import Langlands.Representation.Classification.MoeglinWaldspurgerConditionalCorrectness
import Langlands.Representation.Classification.MoeglinWaldspurgerTopCompatibility
import Langlands.Representation.Classification.MoeglinWaldspurgerChainCompatibility
import Langlands.Representation.Classification.LanglandsSubrepresentationProof
import Langlands.Representation.Classification.SpehNeighborRectangleLengthBound
import Langlands.Representation.Classification.SpehNeighborRectangleEndpoints
import Langlands.Representation.Classification.SpehSegmentParameters
import Langlands.Representation.Category.FiniteLengthHelpers

/-!
# Right ends of twisted Speh blocks

A twisted Speh block `V[s]` embeds into a product of segment socles of the columns of its
rectangle (the MW label theorem `labelCorrectness` for Tadić's rectangles). Hence, through the
inverse-transpose pullback `θ`, `θ(V[s])` is left reduced for the dual of every cuspidal datum
`κ` whose real exponent lies below the ends of the columns
(`IsSpehBlock.itPullback_twist_leftReduced`). This is the source half of Mœglin–Waldspurger,
§I.6.2, assertion (5). See the paired Markdown.
-/

noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory

namespace Langlands.NormalizedIntertwining.SpehBlockRightEnds

open GeneralLinear PadicField.TopologicalData Classification MoeglinWaldspurger.Derivation
open Classification.LeftCuspidalDerivative Classification.CuspidalProductContragredient

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

section Reduced

/-- A representation with at most one vector is left reduced for every supercuspidal. -/
theorem leftReduced_of_subsingleton {d m : ℕ}
    (A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := d))
    (Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier))
    [Subsingleton Y] : LeftReduced F T A Y := by
  let := T.topology
  intro Z hZ hZY k h σ _
  obtain ⟨C, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp hZY
  have : Subsingleton C := hi.subsingleton
  have : Subsingleton Z := hq.subsingleton
  let : Z.representation.IsIrreducible := hZ
  let : Nontrivial Z := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (GeneralLinear m F.Carrier)) Z.representation.asModule
  exact false_of_nontrivial_of_subsingleton Z

/-- A representation with at most one vector has finite length. -/
theorem hasFiniteLength_of_subsingleton {m : ℕ}
    (Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier))
    [Subsingleton Y] : letI := T.topology; Y.HasFiniteLength := by
  let := T.topology
  have : Subsingleton Y.representation.asModule := inferInstanceAs (Subsingleton Y)
  exact IsFiniteLength.of_subsingleton

/-- The inverse-transpose pullback of a segment socle of `Γ` is left reduced for a
representative of `κ'` unless `κ' = dualDatum (last Γ)`, and has finite length. -/
theorem itPullback_socle_leftReduced {d : ℕ}
    (A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := d))
    (κ' : T.CuspidalDatum.{max uF uV, uF}) (hκ' : κ'.rank = d)
    (hA : κ'.IsRepresentedBy (hκ' ▸ A))
    (Γ : T.Segment.{max uF uV, uF})
    (Z : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier))
    (hZ : T.IsSegmentSocle Γ Z) (hlast : dualDatum Γ.last ≠ κ') :
    LeftReduced F T A (hermitianItPullback F T Z) ∧
      (letI := T.topology; (hermitianItPullback F T Z).HasFiniteLength) := by
  let := T.topology
  letI := T.generalLinearTopologicalGroup Γ.degree
  obtain ⟨-, -, -, -, hseg⟩ := leftCuspidalDerivativeLemma.{uF, uV} p F T d A
  have hirr : Z.IsIrreducible := by
    obtain ⟨_, _, hs⟩ := hZ
    exact hs.1
  have hadm : Z.IsAdmissible := (CuspidalSupport.cuspidalEmbedding F T Γ.degree Z hirr).1
  obtain ⟨e⟩ := LeftReducedHomVanishing.nonempty_itPullback_iso_contragredient T Γ.degree_pos Z
    hadm hirr
  have hdual : T.IsSegmentSocle Γ.dual Z.contragredient := hZ.contragredient
  have hred : LeftReduced F T A Z.contragredient :=
    (hseg κ' hκ' hA Γ.dual Z.contragredient).2 hdual hlast
  have hirr' : Z.contragredient.IsIrreducible := by
    obtain ⟨_, _, hs⟩ := hdual
    exact hs.1
  exact ⟨leftReduced_of_iso e.symm hred,
    Derivative.ProductDerivativesFiniteLength.hasFiniteLength_of_iso e.symm
      (Derivative.hasFiniteLength_of_isIrreducible hirr')⟩

/-- The datum with the segments and inverse-transpose pullbacks of the blocks of `D` in
the reversed order. -/
def reversedPullbackDatum {n : ℕ} (D : T.SegmentProductDatum.{max uF uV, uF} n) :
    T.SegmentProductDatum.{max uF uV, uF} n where
  length := D.length
  segments i := D.segments i.rev
  degree_sum := (Equiv.sum_comp Fin.revPerm (fun i => (D.segments i).degree)).trans D.degree_sum
  blocks i := hermitianItPullback F T (D.blocks i.rev)

/-- Inverse transpose of the product of a datum is the product of the reversed pullback
datum. -/
theorem nonempty_itPullback_induced_iso {n : ℕ} (hn : 0 < n)
    (D : T.SegmentProductDatum.{max uF uV, uF} n) :
    letI := T.topology
    Nonempty (hermitianItPullback F T D.induced ≅ (reversedPullbackDatum T D).induced) :=
  hermitianItPullbackProductIso F T hn D.shape D.blocks

/-- **Products of segment socles.** If no segment of `D` ends at `κ` (that is,
`dualDatum (last Γ) ≠ dualDatum κ` for every segment `Γ` of `D`) and the blocks are segment
socles, the inverse-transpose pullback of the product is left reduced for a representative of
`dualDatum κ`, and has finite length. -/
theorem itPullback_datum_leftReduced {d : ℕ} (hd : 0 < d)
    (A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := d))
    (κ' : T.CuspidalDatum.{max uF uV, uF}) (hκ' : κ'.rank = d)
    (hA : κ'.IsRepresentedBy (hκ' ▸ A))
    {n : ℕ} (hn : 0 < n) (D : T.SegmentProductDatum.{max uF uV, uF} n)
    (hD : D.HasSegmentSocles) (hlast : ∀ i, dualDatum (D.segments i).last ≠ κ') :
    LeftReduced F T A (hermitianItPullback F T D.induced) ∧
      (letI := T.topology; (hermitianItPullback F T D.induced).HasFiniteLength) := by
  let := T.topology
  have hblock : ∀ i, LeftReduced F T A ((reversedPullbackDatum T D).blocks i) ∧
      ((reversedPullbackDatum T D).blocks i).HasFiniteLength := fun i =>
    itPullback_socle_leftReduced T A κ' hκ' hA (D.segments i.rev) (D.blocks i.rev) (hD i.rev)
      (hlast i.rev)
  obtain ⟨hred, hfin⟩ := datum_leftReduced leftCuspidalDerivativeLemma.{uF, uV} hd A
    (reversedPullbackDatum T D).length (reversedPullbackDatum T D) rfl
    (fun i => (hblock i).1) (fun i => (hblock i).2)
  obtain ⟨e⟩ := nonempty_itPullback_induced_iso T hn D
  exact ⟨leftReduced_of_iso e.symm hred,
    Derivative.ProductDerivativesFiniteLength.hasFiniteLength_of_iso e.symm hfin⟩

/-- The MW label theorem on realized integer multisegments, from the published derivative
facts and the two unmatched-compatibility theorems. -/
theorem labelCorrectness : MoeglinWaldspurger.LabelCorrectness.{uF, uV} F T :=
  MoeglinWaldspurger.Derivation.labelCorrectness_of_derivativeFacts
    (fun ρ x => ⟨_, MoeglinWaldspurger.Derivation.derivativeFacts_LDrel.{uF, uV}
      leftCuspidalDerivativeLemma langlandsSubrepresentationRealization F T ρ x⟩)
    MoeglinWaldspurger.Derivation.topUnmatchedCompatibility
    MoeglinWaldspurger.Derivation.chainUnmatchedCompatibility

/-- The rows of `u(δ, k + 1)[s]` form Tadić's rectangle `a(k + 1, ℓ)` centred at
`ν^s c₀`. -/
theorem spehSegmentMultisegment_complexTwist (Δ : T.Segment.{max uF uV, uF}) (k : ℕ) (s : ℂ) :
    (spehSegmentMultisegment Δ (k + 1)).map (complexTwistSegment T s) =
      tadicMultisegment (cuspidalComplexTwist T s (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base)
        (k + 1) Δ.length Δ.length_pos := by
  rw [← spehSegments_multiset]
  unfold spehSegmentMultisegment
  rw [Multiset.map_coe, List.map_ofFn]
  refine congrArg (fun l : List (T.Segment.{max uF uV, uF}) =>
    (l : Multiset (T.Segment.{max uF uV, uF}))) (congrArg List.ofFn (funext fun i => ?_))
  apply Segment.ext_base_length
  · show cuspidalComplexTwist T s (Δ.base.twist _) =
      ((cuspidalComplexTwist T s (Δ.base.twist (((Δ.length : ℝ) - 1) / 2))).twist _).twist _
    rw [cuspidalComplexTwist_twist, cuspidalComplexTwist_twist, CuspidalDatum.twist_twist,
      CuspidalDatum.twist_twist]
    congr 1
    ring
  · rfl

end Reduced

section Speh

variable {ψ : letI := F.canonicalTopologicalData.topology
    HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

/-- A value of an intertwiner `I(δ, s) → I(wδ, ws)` (`w` the longest permutation) for
unitary square-integrable blocks and antitone real parts is zero or has irreducible image. -/
theorem eq_zero_or_isIrreducible_range {N : ℕ} (hN : 0 < N) {B : BlockShape N}
    (δ : Blocks.{uF, max uF uV} T B) (hδ : QuotientImage.IsUnitarySquareIntegrableBlocks.{uF, uV} T δ)
    (s : Fin B.length → ℂ) (hs : Antitone fun i => (s i).re)
    (A : InducedMap T B δ s (permutedBlocks Fin.revPerm δ) (permutedParameter Fin.revPerm s))
    {W : Type (max uF uV)} {iW : AddCommGroup W} {mW : Module ℂ W}
    (υ : Representation ℂ (GeneralLinear N F.Carrier) W)
    (E : A.range.toRepresentation.Equiv υ) :
    A = 0 ∨ Representation.IsIrreducible υ := by
  let := T.topology
  by_cases hA : A = 0
  · exact Or.inl hA
  · exact Or.inr ((Weil.IsomorphismInvariance.irreducible_iff E).mp
      (QuotientImage.isIrreducibleHead_range.{uF, uV} T hN δ hδ s hs A hA).1)

/-- A Speh block of a discrete-series representation is zero or irreducible: it is the image
of a normalized longest operator, whose nonzero values have an irreducible image. -/
theorem IsSpehBlock.subsingleton_or_isIrreducible {n : ℕ} {hn : 0 < n}
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)} {k : ℕ}
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)}
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    (hV : IsSpehBlock F ψ ν hn δ k V) :
    Subsingleton V ∨ (letI := F.canonicalTopologicalData.topology; V.IsIrreducible) := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨A, -, ⟨E⟩⟩ := hV
  have hanti : Antitone fun i : Fin (BlockShape.uniform (k + 1) n hn).length =>
      ((((k : ℝ) / 2 - (i : ℕ) : ℝ) : ℂ)).re := by
    intro i j hij
    simp only [Complex.ofReal_re]
    have : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
    linarith
  have := eq_zero_or_isIrreducible_range.{uF, uV} F.canonicalTopologicalData (Nat.mul_pos k.succ_pos hn)
    (B := BlockShape.uniform (k + 1) n hn) (fun _ => δ)
    (fun _ => ⟨hδ.1, hδ.2.2.isAdmissible, hδ.2.1, hδ.2.2⟩)
    (fun i => ((((k : ℝ) / 2 - (i : ℕ) : ℝ) : ℂ))) hanti
  with_reducible have h2 := this A V.representation E
  rcases h2 with hA | hA
  · left
    obtain ⟨q, e, hq, he, hcomp⟩ := exists_imageFactorization A E
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', rfl⟩ := hq x
    obtain ⟨y', rfl⟩ := hq y
    apply he
    have h1 := congrArg (fun φ => φ x') hcomp
    have h2 := congrArg (fun φ => φ y') hcomp
    simp only [Representation.IntertwiningMap.comp_apply, hA] at h1 h2
    rw [h1, h2]
    rfl
  · exact Or.inr hA

/-- **Columns of a twisted Speh block.** An irreducible Speh block `V` for `(δ, k)`, with
`δ` the head of `Δ` of length `ℓ` and centre `c₀ = (Δ.twist ((ℓ - 1)/2)).base`, twisted by
`|det|^s`, embeds into a product of segment socles whose segments are the columns of the
rectangle: each ends at `ν^(s + j - (ℓ - 1)/2 + k/2) c₀` for some `j < ℓ`. This is the MW
label theorem (`labelCorrectness`) for the rectangle `a(k + 1, ℓ)`, whose MW dual is the
transposed rectangle `a(ℓ, k + 1)`. -/
theorem IsSpehBlock.exists_columnDatum {n : ℕ} {hn : 0 < n}
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)} {k : ℕ}
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)}
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    (hV : IsSpehBlock F ψ ν hn δ k V)
    (hirr : letI := F.canonicalTopologicalData.topology; V.IsIrreducible)
    (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
    (hhead : F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ δ)) (s : ℂ) :
    letI := F.canonicalTopologicalData.topology
    ∃ D : F.canonicalTopologicalData.SegmentProductDatum.{max uF uV, uF} ((k + 1) * n),
      D.HasSegmentSocles ∧
      (∀ i, ∃ j : ℕ, j < Δ.length ∧ (D.segments i).last =
        cuspidalComplexTwist F.canonicalTopologicalData
          (s + (((j : ℝ) - ((Δ.length : ℝ) - 1) / 2 + (k : ℝ) / 2 : ℝ) : ℂ))
          (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base) ∧
      SmoothRep.IsSubrepresentation
        (V.twist (F.canonicalTopologicalData.determinantComplexPower ((k + 1) * n) s)
          (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower ((k + 1) * n) s))
        D.induced := by
  let := F.canonicalTopologicalData.topology
  have hpos : 0 < (k + 1) * n := Nat.mul_pos k.succ_pos hn
  have hS := hV.isSpeh hδ hirr
  have hL := SpehDatum.IsSpeh.isLanglandsHead (spehBlockDatum hn δ k) Δ hΔ hhead hS
  have hLχ := ((multisegmentConstituentCharacterTwistCompatibility.{uF, max uF uV} F
    F.canonicalTopologicalData (complexPowerCharacter F.canonicalTopologicalData s)
    (isOpen_ker_complexPowerCharacter F.canonicalTopologicalData s)) ((k + 1) * n) hpos
    (spehSegmentMultisegment Δ (k + 1)) V).2.mp hL
  set c1 := cuspidalComplexTwist F.canonicalTopologicalData s
    (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base with hc1
  have hmult := spehSegmentMultisegment_complexTwist F.canonicalTopologicalData Δ k s
  have hx : -(((k : ℝ) + Δ.length - 1) / 2) + ((0 : ℤ) : ℝ) =
      -(((k + 1 : ℕ) : ℝ) + Δ.length - 2) / 2 := by
    push_cast
    ring
  have hrect := SpehNeighborProduct.realize_rectangle_tadic F F.canonicalTopologicalData c1 0
    (k + 1) Δ.length k.succ_pos Δ.length_pos _ hx
  have hdual := SpehNeighborProduct.realize_dual_rectangle_tadic F F.canonicalTopologicalData c1
    0 (k + 1) Δ.length k.succ_pos Δ.length_pos _ hx
  have hirrχ := (SmoothRep.isIrreducible_twist_iff
    (F.canonicalTopologicalData.determinantComplexPower ((k + 1) * n) s)
    (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower ((k + 1) * n) s) V).mpr hirr
  have hhead' : (MoeglinWaldspurger.realize c1 (-(((k : ℝ) + Δ.length - 1) / 2))
      (MoeglinWaldspurger.rectangle 0 (k + 1 - 1) (Δ.length - 1))).IsLanglandsHead
      (V.twist (F.canonicalTopologicalData.determinantComplexPower ((k + 1) * n) s)
        (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower ((k + 1) * n) s)) := by
    rw [hrect, ← hmult]
    exact hLχ
  have hlab := labelCorrectness.{uF, uV} F.canonicalTopologicalData c1 _ _ ((k + 1) * n) _ hirrχ hhead'
  rw [hdual] at hlab
  obtain ⟨A, hA, hcls, D, hD, -, hsoc, -, j, hj⟩ := hlab
  obtain ⟨e⟩ := (SmoothRep.irreducibleIsoClass_eq_iff hA hirrχ).mp hcls
  refine ⟨D, hsoc, fun i => ?_, isSubrepresentation_of_iso_left e ⟨SmoothRep.ofHom j, hj⟩⟩
  have hmem : D.segments i ∈ D.multisegment :=
    Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
  rw [hD] at hmem
  obtain ⟨m, hm, hmi⟩ := Multiset.mem_map.mp hmem
  refine ⟨m, Multiset.mem_range.mp hm, ?_⟩
  rw [← hmi, tadicCenteredSegment_last,
    cuspidalComplexTwist_eq_twist F.canonicalTopologicalData _
      (x := (m : ℝ) - ((Δ.length : ℝ) - 1) / 2 + (k : ℝ) / 2) (w := s) (by push_cast; ring)]
  congr 1
  push_cast
  ring

/-- **Right ends of a twisted Speh block.** Let `V` be a Speh block for `(δ, k)`, `δ` the head
of `Δ` of length `ℓ`, centred at `c₀` represented by a unitarizable supercuspidal. Let
`κ = ν^w c` with `c` represented by a unitarizable supercuspidal and
`Re w < Re s - (ℓ - 1)/2 + k/2`. Then the inverse-transpose pullback of `V[s]` has finite
length and is left reduced for a representative of `dualDatum κ`: no irreducible
subquotient of `V[s]` has `κ` as a right end. -/
theorem IsSpehBlock.itPullback_twist_leftReduced {n : ℕ} {hn : 0 < n}
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)} {k : ℕ}
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)}
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    (hV : IsSpehBlock F ψ ν hn δ k V)
    (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
    (ρ : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (hρ : (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ)
    (hρu : letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ.obj.representation)
    (hhead : F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ δ)) (s : ℂ)
    (c : F.canonicalTopologicalData.CuspidalDatum.{max uF uV, uF})
    (Ac : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := c.rank))
    (hAc : c.IsRepresentedBy Ac)
    (hAcu : letI := F.canonicalTopologicalData.topology; IsUnitarizable Ac.obj.representation)
    (w : ℂ) (hw : w.re < s.re - ((Δ.length : ℝ) - 1) / 2 + (k : ℝ) / 2)
    {d : ℕ} (hd : 0 < d)
    (A : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := d))
    (κ : F.canonicalTopologicalData.CuspidalDatum.{max uF uV, uF})
    (hκeq : κ = cuspidalComplexTwist F.canonicalTopologicalData w c)
    (hκ : (dualDatum κ).rank = d) (hA : (dualDatum κ).IsRepresentedBy (hκ ▸ A)) :
    letI := F.canonicalTopologicalData.topology
    LeftReduced F F.canonicalTopologicalData A (hermitianItPullback F F.canonicalTopologicalData
        (V.twist (F.canonicalTopologicalData.determinantComplexPower ((k + 1) * n) s)
          (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower ((k + 1) * n) s))) ∧
      (hermitianItPullback F F.canonicalTopologicalData
        (V.twist (F.canonicalTopologicalData.determinantComplexPower ((k + 1) * n) s)
          (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower ((k + 1) * n) s))).HasFiniteLength := by
  let := F.canonicalTopologicalData.topology
  rcases IsSpehBlock.subsingleton_or_isIrreducible hδ hV with hsub | hirr
  · have : Subsingleton (hermitianItPullback F F.canonicalTopologicalData
        (V.twist (F.canonicalTopologicalData.determinantComplexPower ((k + 1) * n) s)
          (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower ((k + 1) * n) s))) :=
      hsub
    exact ⟨leftReduced_of_subsingleton _ A _, hasFiniteLength_of_subsingleton _ _⟩
  obtain ⟨D, hsoc, hlast, hsubrep⟩ := IsSpehBlock.exists_columnDatum hδ hV hirr Δ hΔ hhead s
  have hpos : 0 < (k + 1) * n := Nat.mul_pos k.succ_pos hn
  have hne : ∀ i, dualDatum (D.segments i).last ≠ dualDatum κ := by
    intro i h
    have h' := congrArg dualDatum h
    rw [dualDatum_dualDatum, dualDatum_dualDatum, hκeq] at h'
    obtain ⟨j, -, hj⟩ := hlast i
    rw [hj] at h'
    have h2 : cuspidalComplexTwist F.canonicalTopologicalData
        (-w + (s + (((j : ℝ) - ((Δ.length : ℝ) - 1) / 2 + (k : ℝ) / 2 : ℝ) : ℂ)))
        (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base = c := by
      rw [← cuspidalComplexTwist_add, h', cuspidalComplexTwist_add, neg_add_cancel,
        cuspidalComplexTwist_zero]
    have hre := re_eq_zero_of_cuspidalComplexTwist_eq F.canonicalTopologicalData
      (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base c ρ hρ hρu
      Ac hAc hAcu h2
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  obtain ⟨hred, hfin⟩ := itPullback_datum_leftReduced F.canonicalTopologicalData hd A _ hκ hA hpos
    D hsoc hne
  obtain ⟨f, hf⟩ := hsubrep
  have hsub' : SmoothRep.IsSubrepresentation
      (hermitianItPullback F F.canonicalTopologicalData
        (V.twist (F.canonicalTopologicalData.determinantComplexPower ((k + 1) * n) s)
          (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower ((k + 1) * n) s)))
      (hermitianItPullback F F.canonicalTopologicalData D.induced) :=
    ⟨LeftReducedHomVanishing.itPullbackMap F.canonicalTopologicalData f, hf⟩
  obtain ⟨hsq, -, -, -, -⟩ := leftCuspidalDerivativeLemma.{uF, uV} p F F.canonicalTopologicalData d A
  refine ⟨hsq _ _ _ hfin (SmoothRep.IsSubrepresentation.isSubquotient hsub') hred, ?_⟩
  obtain ⟨g, hg⟩ := hsub'
  exact Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective g hg hfin

end Speh

end Langlands.NormalizedIntertwining.SpehBlockRightEnds
