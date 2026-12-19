import Langlands.Endoscopy.TwistedGL.StandardEndomorphism
import Langlands.Representation.Classification.A6iiCount
import Langlands.Representation.Classification.NormalizedProductFiniteLengthProof
import Langlands.Representation.Classification.TemperedOppositeImage
import Langlands.Representation.CuspidalSupport.CuspidalEmbeddingProof
import Langlands.Representation.Smooth.FiniteExactEuler
import Langlands.Representation.Classification.MaximalConeLifting
import Langlands.Representation.Classification.SquareIntegrableEqualExponentGroupingProof
import Langlands.Representation.Classification.TemperedBlockExhaustionProof
import Langlands.Representation.NormalizedIntertwining.QuotientImageDatum
import Langlands.Representation.NormalizedIntertwining.RefinementInducedEquiv

/-! # Scalar endomorphisms of tempered standard modules for GL -/

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric NormalizedIntertwining Classification

universe uG uF uV

namespace StandardEndomorphism

section Head

variable {G : Type uG} [Group G] [TopologicalSpace G] (I : SmoothRep.{0, uG, uV} ℂ G)

/-- The action on the canonical irreducible head is scalar. -/
theorem scalar_on_head (hh : IsIrreducibleHead I.representation I.headQuotient.representation)
    (ha : I.headQuotient.IsAdmissible) (f : I.representation.IntertwiningMap I.representation) :
    ∃ a : ℂ, ∀ x, toHead I.representation (f x) = a • toHead I.representation x := by
  let q := toHead I.representation
  have hi : Representation.IsIrreducible (head I.representation) := hh.1
  let := hi
  rcases Representation.IsIrreducible.surjective_or_eq_zero (q.comp f) with h | h
  · let e := headEquivOfSurjective (q.comp f) h (hh.headKernel_eq _ hi _ h)
    obtain ⟨a, ha', -⟩ := admissibleSchur_scalarEndomorphism _ ha hi e.toIntertwiningMap
    refine ⟨a, fun x => ?_⟩
    change e.toIntertwiningMap (q x) = a • q x
    rw [ha']
    rfl
  · refine ⟨0, fun x => ?_⟩
    change (q.comp f) x = 0 • q x
    rw [h, zero_smul]
    rfl

/-- If no irreducible quotient of `I` occurs in the kernel of `q`, an endomorphism
killed by `q` vanishes. -/
theorem eq_zero_of_comp_eq_zero (hI : I.HasFiniteLength)
    {L : SmoothRep.{0, uG, uV} ℂ G} (q : I ⟶ L)
    (hexcl : ∀ P : SmoothRep.{0, uG, uV} ℂ G,
      IsIrreducibleQuotient I.representation P.representation →
        ¬ SmoothRep.IsSubquotient P (SmoothRep.kernel q))
    (f : I.representation.IntertwiningMap I.representation)
    (hf : ∀ x, SmoothRep.hom q (f x) = 0) : ∀ x, f x = 0 := by
  intro x
  by_contra hx
  let g : I ⟶ SmoothRep.kernel q := SmoothRep.ofHom {
    toLinearMap := f.toLinearMap.codRestrict (SmoothRep.hom q).ker.toSubmodule hf
    isIntertwining' := fun s => by
      ext v
      exact Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ f s v) }
  let r := SmoothRep.hom (SmoothRep.FiniteExactEuler.toImage g)
  have hr : Function.Surjective r := SmoothRep.FiniteExactEuler.toImage_surjective g
  have hn : Nontrivial (SmoothRep.image g) :=
    ⟨⟨r x, 0, fun h => hx (congrArg (fun y : SmoothRep.image g => y.val.val) h)⟩⟩
  have hfin : (SmoothRep.image g).HasFiniteLength :=
    ProductLengthProof.finiteLength_of_surjective r hr hI
  obtain ⟨P, hP, p, hp⟩ := RegularHeadExistence.exists_irreducibleQuotient_of_finiteLength
    (SmoothRep.image g) hfin
  apply hexcl P ⟨hP, p.comp r, hp.comp hr⟩
  exact SmoothRep.isSubquotient_iff_exists.mpr ⟨SmoothRep.image g,
    SmoothRep.subtype _ (SmoothRep.hom g).range, SmoothRep.ofHom p,
    SmoothRep.subtype_injective _ _, hp⟩

/-- The Jacquet count argument will supply the exclusion hypothesis. -/
theorem scalar_of_head (hI : I.HasFiniteLength) [Nontrivial I]
    (hh : IsIrreducibleHead I.representation I.headQuotient.representation)
    (ha : I.headQuotient.IsAdmissible)
    (hexcl : ∀ P : SmoothRep.{0, uG, uV} ℂ G,
      IsIrreducibleQuotient I.representation P.representation →
        ¬ SmoothRep.IsSubquotient P (SmoothRep.kernel I.toHeadQuotient))
    (f : I.representation.IntertwiningMap I.representation) :
    ∃! a : ℂ, ∀ x, f x = a • x := by
  obtain ⟨a, ha'⟩ := scalar_on_head I hh ha f
  have he : ∀ x, f x = a • x := by
    have hz := eq_zero_of_comp_eq_zero I hI I.toHeadQuotient hexcl
      (f - a • Representation.IntertwiningMap.id I.representation) (by
        intro x
        change toHead I.representation (f x - a • x) = 0
        rw [map_sub, map_smul, ha', sub_self])
    exact fun x => sub_eq_zero.mp (hz x)
  refine ⟨a, he, fun b hb => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : I)
  exact smul_left_injective ℂ hx ((hb x).symm.trans (he x))

end Head

open RelativeJacquetMultiplicity RelativeRegularComparison TemperedOppositeImage A6ii

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- Strictly decreasing exponents give equal positive inner and ambient Jacquet
counts. Every irreducible quotient accounts for the full ambient count. -/
theorem scalar_standardModule (hn : 0 < n) (d : T.TemperedLanglandsDatum.{max uF uV, uF} n) :
    letI := T.topology
    let I := d.standardModule.representation
    ∀ f : I.IntertwiningMap I, ∃! a : ℂ, ∀ x, f x = a • x := by
  let := T.topology
  let π : Rep.{max uF uV} ℂ (d.shape.Levi F.Carrier) :=
    Rep.of (d.shape.blockTensor (fun i => (d.blocks i).representation))
  have hadm : ∀ i, IsAdmissible (d.blocks i).representation :=
    fun i => (d.tempered i).isAdmissible
  let (i : Fin d.shape.length) :
      Representation.IsIrreducible (d.blocks i).representation := d.irreducible i
  have hπi : Representation.IsIrreducible π.ρ :=
    FiniteTensor.isIrreducible_external (fun i => (d.blocks i).representation)
      (fun i φ =>
        (admissibleSchur_scalarEndomorphism _ (hadm i) (d.irreducible i) φ).exists)
  have hπt : IsLeviTempered T d.shape π :=
    (glBlockTensorTempered.{uF, max uF uV} p F T n hn d.shape
      (fun i => d.blocks i) (fun i => (d.blocks i).representation)
      d.irreducible hadm).mp d.tempered
  obtain ⟨Q, R, S, h, ω, v₀, σ, hωi, hωc, hωu, hv₀, hσi, hσsq,
      qFM, qMC, qFC, hqFM, hqMC, hqFC⟩ :=
    glTemperedJointSupport.{uF, max uF uV} p F T n hn d.shape π hπi hπt
  obtain ⟨m, hm, hin, hout, hhead⟩ :=
    glRelativeRegularComparison.{uF, max uF uV, max uF uV, max uF uV}
      p F T n hn d.shape Q R S h ω hωi hωc hωu v₀ hv₀ σ hσi hσsq
      ⟨qFM, hqFM⟩ π hπi hπt ⟨qMC, hqMC⟩ ⟨qFC, hqFC⟩
      d.exponent d.strictAnti
  have hμi : Representation.IsIrreducible (twistedTensor T d).ρ := by
    rw [twistedTensor_eq]
    exact (T.isIrreducible_leviRealPowerTwist_iff d.shape d.exponent π.ρ).mpr hπi
  have hμa : IsAdmissible (twistedTensor T d).ρ := by
    rw [twistedTensor_eq]
    exact (T.isAdmissible_leviRealPowerTwist_iff d.shape d.exponent π.ρ).mpr hπt.isAdmissible
  let τ := fineTwist T d.shape S (h ▸ ω) (h ▸ v₀) d.exponent
  have hin' : HasJordanHolderMultiplicity (innerJacquet T d.shape S (twistedTensor T d)) τ m := by
    rw [twistedTensor_eq]
    exact hin
  have hout' : HasJordanHolderMultiplicity (ambientJacquet T d.shape S (twistedTensor T d)) τ m := by
    rw [twistedTensor_eq]
    exact hout
  have hh := RegularHeadExistence.standardModule_hasHead_of_leviTwistHead T d hhead
  have hL : d.standardModule.headQuotient.IsIrreducible := hh.1
  have ha := (CuspidalSupport.cuspidalEmbedding F T n d.standardModule.headQuotient hL).1
  have hfin := RegularHeadExistence.standardModule_finiteLength_of_productPreservation T d hn
    (admissibleFiniteLengthProductPreservation F T)
  let := RegularHeadExistence.standardModule_nontrivial T d
  apply scalar_of_head d.standardModule hfin hh ha
  rintro P ⟨hP, r, hr⟩ hsub
  have hcount := quotient_count_ge T hn d.shape S τ (twistedTensor T d) hμi hμa m hin' hout'
  have hIm := count_flattened T d.shape S d.standardModule.obj τ hout'
  obtain ⟨b, hb, hLb⟩ := hcount d.standardModule.headQuotient hL
    (SmoothRep.hom d.standardModule.toHeadQuotient) d.standardModule.toHeadQuotient_surjective
  obtain ⟨c, hc, hPc⟩ := hcount P hP r hr
  rw [← CuspidalJacquetMultiplicity.oppositeFunctor_obj] at hIm hLb hPc
  exact HeadDetectingCount.false_of_kernel_count
    (CuspidalJacquetMultiplicity.oppositeFunctor T (d.shape.flatten S))
    (oppositeFunctor_map_injective T _) (oppositeFunctor_map_surjective T _)
    d.standardModule.toHeadQuotient d.standardModule.toHeadQuotient_surjective _ m hIm
    ⟨b, hb, hLb⟩ ⟨c, lt_of_lt_of_le hm hc, hPc⟩ hsub

set_option maxHeartbeats 1000000 in
/-- Refine each tempered block at inner parameter zero and group the resulting
square-integrable blocks by the real parts of their outer parameters. -/
theorem exists_standardModule_iso (hn : 0 < n) (D : BlockShape n)
    (π : Blocks.{uF, max uF uV} T D) (s : Fin D.length → ℂ)
    (hπ : ∀ i, letI := T.topology
      Representation.IsIrreducible (π i).representation ∧ T.IsTempered (π i).representation)
    (hs : Antitone fun i => (s i).re) :
    letI := T.topology
    ∃ d : T.TemperedLanglandsDatum.{max uF uV, uF} n,
      Nonempty (induced T D π s ≅ d.standardModule) := by
  let := T.topology
  choose S δ hδ e using fun i => temperedBlockExhaustion.{uF, uV} F T (D.size i)
    (D.positive i) (π i) (hπ i).1 (hπ i).2
  let E (i : Fin D.length) : π i ≅ T.twistedProductInduced (S i) (δ i) 0 :=
    (e i).some ≪≫ SmoothRep.mkIso (T.normalizedProductInducedEquiv (S i) (fun j =>
      equivOfRepresentationEq (realPowerTwist_zero (T.determinantNorm ((S i).size j))
        (δ i j).representation).symm))
  let Δ := Parabolic.flattenedSmoothFamily F T D S δ
  have hΔ : QuotientImage.IsUnitarySquareIntegrableBlocks.{uF, uV} T Δ := by
    intro k
    let ij := (D.flattenBlockEquiv S).symm k
    obtain ⟨hi, hsq, hu⟩ := hδ ij.1 ij.2
    exact ⟨hi, hsq.isAdmissible, hu, hsq⟩
  let t := fun k => s (D.flattenOuter S k) + ((0 : ℝ) : ℂ)
  have ht : Antitone fun k => (t k).re := by
    intro i j hij
    simpa only [t, Complex.ofReal_zero, add_zero] using hs (D.flattenOuter_mono S hij)
  obtain ⟨-, d, -, -, -, -, -, ⟨eind⟩⟩ := squareIntegrableEqualExponentGrouping.{uF, uV}
    F T n hn (QuotientImage.squareIntegrableDatum T Δ hΔ t ht)
  let a : induced T D π s ≅ induced T (D.flatten S) Δ t :=
    SmoothRep.mkIso (refinementSourceEquiv T D S π δ (fun _ => 0) s E)
  exact ⟨d, ⟨a ≪≫ eind⟩⟩

end StandardEndomorphism

/-- Every endomorphism of an ordered tempered induction of positive rank is
multiplication by a unique scalar, including when real parts coincide. -/
theorem standardEndomorphism : StandardEndomorphismStatement.{uF, uV} := by
  intro p _ F T n hn D π s hπ hs
  let := T.topology
  obtain ⟨d, ⟨a⟩⟩ := StandardEndomorphism.exists_standardModule_iso.{uF, uV} T hn D π s hπ hs
  let e := SmoothRep.equivOfIso a
  dsimp only
  intro f
  obtain ⟨c, hc, huniq⟩ := StandardEndomorphism.scalar_standardModule.{uF, uV} T hn d
    (e.toIntertwiningMap.comp (f.comp e.symm.toIntertwiningMap))
  refine ⟨c, ?_, ?_⟩
  · intro x
    apply e.injective
    have h : e (f (e.symm (e x))) = c • e x := hc (e x)
    rw [Representation.Equiv.symm_apply_apply] at h
    rw [map_smul]
    exact h
  · intro b hb
    apply huniq
    intro y
    change e (f (e.symm y)) = b • y
    rw [hb, map_smul, Representation.Equiv.apply_symm_apply]

end Langlands.Endoscopy.TwistedGL
