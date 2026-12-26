import Langlands.Representation.Classification.SegmentProductRefinement
import Langlands.Representation.Classification.ConstituentAutomorphismTransport
import Langlands.Representation.Classification.HeadTargetTransport
import Langlands.Representation.Induction.BlockFieldTransport

/-! # Field automorphisms of segments and Langlands heads -/

noncomputable section

namespace Langlands.Classification

open CategoryTheory GeneralLinear PadicField.TopologicalData
open VirtualRepresentation.PadicSupercuspidal (continuous_algEquiv)

universe uF uV

variable {p : ℕ} [Fact p.Prime] {K : PadicField.{uF} p}
  (e : K.Carrier ≃ₐ[Padic p] K.Carrier)

/-- The entrywise automorphism of `GL_r(K)` given by a field automorphism `e`,
for the canonical topology. -/
abbrev canonicalGLFieldEquiv (r : ℕ) :
    letI := K.canonicalTopologicalData.topology
    GeneralLinear r K.Carrier ≃ₜ* GeneralLinear r K.Carrier :=
  letI := K.canonicalTopologicalData.topology
  GeneralLinear.fieldEquiv r e.toRingEquiv (continuous_algEquiv K K e)
    (continuous_algEquiv K K e.symm)

/-- `|det g|` is unchanged by a field automorphism applied entrywise. -/
theorem determinantNorm_canonicalGLFieldEquiv (r : ℕ) (g : GeneralLinear r K.Carrier) :
    K.canonicalTopologicalData.determinantNorm r (canonicalGLFieldEquiv e r g) =
      K.canonicalTopologicalData.determinantNorm r g := by
  rw [← Units.val_inj, ← NNReal.coe_inj, PadicField.TopologicalData.determinantNorm_coe,
    PadicField.TopologicalData.determinantNorm_coe]
  change K.canonicalTopologicalData.normalizedAbs ↑(Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map e.toRingEquiv.toRingHom g)) = _
  rw [Matrix.GeneralLinearGroup.map_det]
  exact PadicField.CanonicalTransport.normalizedAbs_map K K e _

/-- The character `|det|^s` is invariant under a field automorphism. -/
theorem determinantPowerCharacter_comp_canonicalGLFieldEquiv (r : ℕ) (s : ℝ) :
    (K.canonicalTopologicalData.determinantPowerCharacter r s).comp
        (canonicalGLFieldEquiv e r).toMonoidHom =
      K.canonicalTopologicalData.determinantPowerCharacter r s := by
  refine MonoidHom.ext fun g => Units.ext ?_
  change (realPowerCharacter (K.canonicalTopologicalData.determinantNorm r) s
      (canonicalGLFieldEquiv e r g) : ℂ) =
    (realPowerCharacter (K.canonicalTopologicalData.determinantNorm r) s g : ℂ)
  rw [coe_realPowerCharacter, coe_realPowerCharacter, determinantNorm_canonicalGLFieldEquiv]

/-- Pulling back a `|det|^s`-twist along a field automorphism is the `|det|^s`-twist
of the pullback. -/
theorem twist_comp_canonicalGLFieldEquiv {r : ℕ} (s : ℝ) {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ (GeneralLinear r K.Carrier) V) :
    (twist (K.canonicalTopologicalData.determinantPowerCharacter r s) ρ).comp
        (canonicalGLFieldEquiv e r).toMonoidHom =
      twist (K.canonicalTopologicalData.determinantPowerCharacter r s)
        (ρ.comp (canonicalGLFieldEquiv e r).toMonoidHom) := by
  calc (twist (K.canonicalTopologicalData.determinantPowerCharacter r s) ρ).comp
        (canonicalGLFieldEquiv e r).toMonoidHom =
      twist ((K.canonicalTopologicalData.determinantPowerCharacter r s).comp
          (canonicalGLFieldEquiv e r).toMonoidHom)
        (ρ.comp (canonicalGLFieldEquiv e r).toMonoidHom) := MonoidHom.ext fun _ => rfl
    _ = _ := by rw [determinantPowerCharacter_comp_canonicalGLFieldEquiv]

/-- Pullback of supercuspidal classes of `GL_r(K)` along a field automorphism. -/
def classFieldPullback (r : ℕ) :
    letI := K.canonicalTopologicalData.topology
    SupercuspidalClass.{uV, uF} (F := K.Carrier) (n := r) →
      SupercuspidalClass.{uV, uF} (F := K.Carrier) (n := r) :=
  letI := K.canonicalTopologicalData.topology
  SupercuspidalClass.fieldPullback e.toRingEquiv (continuous_algEquiv K K e)
    (continuous_algEquiv K K e.symm)

/-- Pullback along a field automorphism commutes with the twists `ν^s`. -/
theorem classFieldPullback_realPowerTwist (r : ℕ) (s : ℝ)
    (a : letI := K.canonicalTopologicalData.topology
      SupercuspidalClass.{uV, uF} (F := K.Carrier) (n := r)) :
    classFieldPullback e r (K.canonicalTopologicalData.supercuspidalClassRealPowerTwist r s a) =
      K.canonicalTopologicalData.supercuspidalClassRealPowerTwist r s
        (classFieldPullback e r a) := by
  let := K.canonicalTopologicalData.topology
  induction a using Quotient.inductionOn with
  | h A =>
    exact Quotient.sound ⟨SupercuspidalRep.isoMk (SmoothRep.mkIso
      (equivOfRepresentationEq (twist_comp_canonicalGLFieldEquiv e s A.obj.representation)))⟩

theorem classFieldPullback_symm (r : ℕ)
    (a : letI := K.canonicalTopologicalData.topology
      SupercuspidalClass.{uV, uF} (F := K.Carrier) (n := r)) :
    classFieldPullback e.symm r (classFieldPullback e r a) = a := by
  let := K.canonicalTopologicalData.topology
  exact SupercuspidalClass.fieldPullback_symm_fieldPullback e.toRingEquiv _ _ a

theorem classFieldPullback_isoClass (r : ℕ)
    (A : letI := K.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, uV} (F := K.Carrier) (n := r)) :
    letI := K.canonicalTopologicalData.topology
    classFieldPullback e r A.isoClass =
      (SupercuspidalRep.fieldPullback (σ := e.toRingEquiv) (hσ := continuous_algEquiv K K e)
        (hσs := continuous_algEquiv K K e.symm) A).isoClass := rfl

theorem classFieldPullback_apply (r : ℕ)
    (a : letI := K.canonicalTopologicalData.topology
      SupercuspidalClass.{uV, uF} (F := K.Carrier) (n := r)) :
    letI := K.canonicalTopologicalData.topology
    classFieldPullback e r a = SupercuspidalClass.fieldPullback e.toRingEquiv
      (continuous_algEquiv K K e) (continuous_algEquiv K K e.symm) a := rfl

/- Unfolding the class pullback during unification of segments is expensive and never
needed after the three lemmas above. -/
attribute [irreducible] classFieldPullback

/-- The pullback of a cuspidal datum along a field automorphism: same rank, pulled-back
supercuspidal class. -/
def cuspidalFieldPullback (ρ : K.canonicalTopologicalData.CuspidalDatum.{uV, uF}) :
    K.canonicalTopologicalData.CuspidalDatum.{uV, uF} where
  rank := ρ.rank
  rank_pos := ρ.rank_pos
  cls := classFieldPullback e ρ.rank ρ.cls

/-- The pullback of a segment along a field automorphism: pulled-back base, same
length. -/
def segmentFieldPullback (Δ : K.canonicalTopologicalData.Segment.{uV, uF}) :
    K.canonicalTopologicalData.Segment.{uV, uF} where
  base := cuspidalFieldPullback e Δ.base
  length := Δ.length
  length_pos := Δ.length_pos

theorem cuspidalFieldPullback_twist (s : ℝ)
    (ρ : K.canonicalTopologicalData.CuspidalDatum.{uV, uF}) :
    cuspidalFieldPullback e (ρ.twist s) = (cuspidalFieldPullback e ρ).twist s := by
  obtain ⟨r, hr, a⟩ := ρ
  exact congrArg (CuspidalDatum.mk r hr) (classFieldPullback_realPowerTwist e r s a)

theorem cuspidalFieldPullback_symm (ρ : K.canonicalTopologicalData.CuspidalDatum.{uV, uF}) :
    cuspidalFieldPullback e.symm (cuspidalFieldPullback e ρ) = ρ := by
  obtain ⟨r, hr, a⟩ := ρ
  exact congrArg (CuspidalDatum.mk r hr) (classFieldPullback_symm e r a)

theorem segmentFieldPullback_symm (Δ : K.canonicalTopologicalData.Segment.{uV, uF}) :
    segmentFieldPullback e.symm (segmentFieldPullback e Δ) = Δ := by
  obtain ⟨ρ, m, hm⟩ := Δ
  exact congrArg (fun ρ' => Segment.mk ρ' m hm) (cuspidalFieldPullback_symm e ρ)

theorem cuspidalFieldPullback_injective :
    Function.Injective (cuspidalFieldPullback.{uF, uV} e) :=
  Function.LeftInverse.injective (cuspidalFieldPullback_symm e)

theorem member_segmentFieldPullback (Δ : K.canonicalTopologicalData.Segment.{uV, uF})
    (i : ℕ) :
    (segmentFieldPullback e Δ).member i = cuspidalFieldPullback e (Δ.member i) :=
  (cuspidalFieldPullback_twist e (i : ℝ) Δ.base).symm

theorem support_segmentFieldPullback (Δ : K.canonicalTopologicalData.Segment.{uV, uF}) :
    (segmentFieldPullback e Δ).support = cuspidalFieldPullback e '' Δ.support := by
  ext ρ
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Δ.member i, Δ.member_mem_support hi, (member_segmentFieldPullback e Δ i).symm⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, member_segmentFieldPullback e Δ i⟩

/-- Field automorphisms preserve the precedence relation. -/
theorem precedes_segmentFieldPullback {Δ₁ Δ₂ : K.canonicalTopologicalData.Segment.{uV, uF}}
    (h : Δ₁.Precedes Δ₂) :
    (segmentFieldPullback e Δ₁).Precedes (segmentFieldPullback e Δ₂) := by
  obtain ⟨⟨h₁, h₂, Δ, hΔ⟩, k, hk, hb⟩ := h
  have hinj := cuspidalFieldPullback_injective e
  refine ⟨⟨?_, ?_, segmentFieldPullback e Δ, ?_⟩, k, hk, ?_⟩
  · rw [support_segmentFieldPullback, support_segmentFieldPullback,
      Set.image_subset_image_iff hinj]
    exact h₁
  · rw [support_segmentFieldPullback, support_segmentFieldPullback,
      Set.image_subset_image_iff hinj]
    exact h₂
  · rw [support_segmentFieldPullback, support_segmentFieldPullback,
      support_segmentFieldPullback, hΔ, Set.image_union]
  · change cuspidalFieldPullback e Δ₂.base = (cuspidalFieldPullback e Δ₁.base).twist (k : ℝ)
    rw [hb, cuspidalFieldPullback_twist]

/-- Field automorphisms reflect the precedence relation. -/
theorem precedes_of_segmentFieldPullback {Δ₁ Δ₂ : K.canonicalTopologicalData.Segment.{uV, uF}}
    (h : (segmentFieldPullback e Δ₁).Precedes (segmentFieldPullback e Δ₂)) :
    Δ₁.Precedes Δ₂ := by
  have h' := precedes_segmentFieldPullback e.symm h
  rwa [segmentFieldPullback_symm, segmentFieldPullback_symm] at h'

set_option maxHeartbeats 1600000 in
/-- Field automorphisms carry the irreducible head of a normalized product
`i(X_1, …, X_r)` to the irreducible head of the product of the pulled-back blocks. -/
theorem isIrreducibleHead_productFieldPullback.{w} {n : ℕ} (B : BlockShape n)
    (X : letI := K.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, w} ℂ (GeneralLinear (B.size i) K.Carrier))
    {π : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF w} ℂ (GeneralLinear n K.Carrier)}
    (h : letI := K.canonicalTopologicalData.topology
      IsIrreducibleHead ((K.canonicalTopologicalData.normalizedProductInductionFunctor B).obj
        X).representation π.representation) :
    letI := K.canonicalTopologicalData.topology
    IsIrreducibleHead ((K.canonicalTopologicalData.normalizedProductInductionFunctor B).obj
        (fun i => SmoothRep.pullback (canonicalGLFieldEquiv e (B.size i)) (X i))).representation
      (SmoothRep.pullback (canonicalGLFieldEquiv e n) π).representation := by
  let := K.canonicalTopologicalData.topology
  have h1 : IsIrreducibleHead
      ((K.canonicalNormalizedProductInduced B (fun i => (X i).representation)).comp
        (canonicalGLFieldEquiv e n).toMonoidHom)
      (π.representation.comp (canonicalGLFieldEquiv e n).toMonoidHom) :=
    h.comp_mulEquiv (canonicalGLFieldEquiv e n).toMulEquiv
  have h2 := h1.of_equiv (PadicField.canonicalNormalizedProductInducedFieldEquiv K K e B
    (fun i => (X i).representation))
  rw [normalizedProductInductionFunctor_obj]
  exact h2

/-- Bundled smooth objects with equal actions on the same space are equal. -/
theorem smoothRep_of_congr {G : Type*} [Group G] [TopologicalSpace G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] {ρ σ : Representation ℂ G V} (h : ρ = σ)
    (hρ : IsSmooth ρ) (hσ : IsSmooth σ) : SmoothRep.of ρ hρ = SmoothRep.of σ hσ := by
  subst h
  rfl

/-- The block factors of the pulled-back segment representative are the pullbacks of
the block factors. -/
theorem segmentFactors_fieldPullback {r : ℕ}
    (A : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear r K.Carrier)) (m : ℕ) (hr : 0 < r) :
    letI := K.canonicalTopologicalData.topology
    (fun i => SmoothRep.pullback (canonicalGLFieldEquiv e ((BlockShape.uniform m r hr).size i))
        (K.canonicalTopologicalData.segmentFactors A m hr i)) =
      K.canonicalTopologicalData.segmentFactors
        (SmoothRep.pullback (canonicalGLFieldEquiv e r) A) m hr := by
  let := K.canonicalTopologicalData.topology
  funext i
  exact smoothRep_of_congr (twist_comp_canonicalGLFieldEquiv e _ A.representation) _ _

/-- Field automorphisms carry the irreducible head of `i(A, νA, …, ν^(m-1) A)` to the
irreducible head of the same induced representation for the pulled-back `A`. -/
theorem isIrreducibleHead_segmentInduced_fieldPullback {r : ℕ} (m : ℕ) (hr : 0 < r)
    (A : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear r K.Carrier))
    {π : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m * r) K.Carrier)}
    (h : letI := K.canonicalTopologicalData.topology
      IsIrreducibleHead (K.canonicalTopologicalData.segmentInduced A m hr).representation
        π.representation) :
    letI := K.canonicalTopologicalData.topology
    IsIrreducibleHead (K.canonicalTopologicalData.segmentInduced
        (SmoothRep.pullback (canonicalGLFieldEquiv e r) A) m hr).representation
      (SmoothRep.pullback (canonicalGLFieldEquiv e (m * r)) π).representation := by
  let := K.canonicalTopologicalData.topology
  have h1 := isIrreducibleHead_productFieldPullback e (BlockShape.uniform m r hr)
    (K.canonicalTopologicalData.segmentFactors A m hr) h
  rw [segmentFactors_fieldPullback] at h1
  exact h1

/-- Field automorphisms carry segment heads to segment heads. -/
theorem isSegmentHead_fieldPullback {Δ : K.canonicalTopologicalData.Segment.{uV, uF}}
    {π : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree K.Carrier)}
    (h : K.canonicalTopologicalData.IsSegmentHead Δ π) :
    letI := K.canonicalTopologicalData.topology
    K.canonicalTopologicalData.IsSegmentHead (segmentFieldPullback e Δ)
      (SmoothRep.pullback (canonicalGLFieldEquiv e Δ.degree) π) := by
  let := K.canonicalTopologicalData.topology
  obtain ⟨A, hA, hπ⟩ := h
  exact ⟨SupercuspidalRep.fieldPullback (σ := e.toRingEquiv)
    (hσ := continuous_algEquiv K K e) (hσs := continuous_algEquiv K K e.symm) A,
    (classFieldPullback_isoClass e _ A).symm.trans (congrArg (classFieldPullback e Δ.rank) hA),
    isIrreducibleHead_segmentInduced_fieldPullback e Δ.length Δ.rank_pos A.obj hπ⟩

/-- Pull back every segment and every block of a segment product datum along a field
automorphism. -/
def datumFieldPullback {n : ℕ} (d : SegmentProductDatum.{uV, uF} K.canonicalTopologicalData n) :
    SegmentProductDatum.{uV, uF} K.canonicalTopologicalData n := by
  letI := K.canonicalTopologicalData.topology
  exact {
    length := d.length
    segments := fun i => segmentFieldPullback e (d.segments i)
    degree_sum := d.degree_sum
    blocks := fun i => SmoothRep.pullback (canonicalGLFieldEquiv e (d.segments i).degree)
      (d.blocks i) }

theorem datumFieldPullback_shape {n : ℕ}
    (d : SegmentProductDatum.{uV, uF} K.canonicalTopologicalData n) :
    (datumFieldPullback e d).shape = d.shape := rfl

theorem multisegment_datumFieldPullback {n : ℕ}
    (d : SegmentProductDatum.{uV, uF} K.canonicalTopologicalData n) :
    (datumFieldPullback e d).multisegment = d.multisegment.map (segmentFieldPullback e) := by
  change ((List.ofFn fun i => segmentFieldPullback e (d.segments i) :
      List (K.canonicalTopologicalData.Segment.{uV, uF})) :
        Multiset (K.canonicalTopologicalData.Segment.{uV, uF})) =
    Multiset.map (segmentFieldPullback e) (List.ofFn d.segments : Multiset _)
  rw [Multiset.map_coe, List.map_ofFn]
  rfl

theorem isPrecedenceOrdered_datumFieldPullback {n : ℕ}
    {d : SegmentProductDatum.{uV, uF} K.canonicalTopologicalData n}
    (h : d.IsPrecedenceOrdered) : (datumFieldPullback e d).IsPrecedenceOrdered :=
  fun i j hij hp => h i j hij (precedes_of_segmentFieldPullback e hp)

/-- Field automorphisms carry the irreducible head of `i(π_1, …, π_r)` to the irreducible
head of the induced representation of the pulled-back blocks. -/
theorem isIrreducibleHead_datumFieldPullback {n : ℕ}
    (d : SegmentProductDatum.{uV, uF} K.canonicalTopologicalData n)
    {π : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n K.Carrier)}
    (h : letI := K.canonicalTopologicalData.topology
      IsIrreducibleHead d.induced.representation π.representation) :
    letI := K.canonicalTopologicalData.topology
    IsIrreducibleHead (datumFieldPullback e d).induced.representation
      (SmoothRep.pullback (canonicalGLFieldEquiv e n) π).representation := by
  let := K.canonicalTopologicalData.topology
  have h1 := isIrreducibleHead_productFieldPullback e d.shape d.blocks h
  exact h1.of_equiv ((datumFieldPullback e d).inducedEquivOfShape d.shape rfl
    (fun _ => rfl)).symm

/-- Pullback along a field automorphism `e` of `K` carries a Langlands head of the
multisegment `a` to a Langlands head of the multisegment obtained by pulling back every
segment of `a` along `e`. -/
theorem isLanglandsHead_fieldPullback {n : ℕ}
    {a : K.canonicalTopologicalData.Multisegment.{uV, uF}}
    {π : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n K.Carrier)}
    (h : a.IsLanglandsHead π) :
    letI := K.canonicalTopologicalData.topology
    Multisegment.IsLanglandsHead (a.map (segmentFieldPullback e))
      (SmoothRep.pullback (canonicalGLFieldEquiv e n) π) := by
  let := K.canonicalTopologicalData.topology
  obtain ⟨d, rfl, ho, hh, hπ⟩ := h
  exact ⟨datumFieldPullback e d, multisegment_datumFieldPullback e d,
    isPrecedenceOrdered_datumFieldPullback e ho,
    fun i => isSegmentHead_fieldPullback e (hh i),
    isIrreducibleHead_datumFieldPullback e d hπ⟩

end Langlands.Classification
