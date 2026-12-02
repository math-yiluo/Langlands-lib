import Langlands.Global.AdelicTruncationCorootPairing
import Langlands.Global.AdelicStandardBruhatConstantTerm
import Langlands.Global.AdelicStandardBruhatParameter
import Langlands.Global.AdelicStandardWeylSteps
import Langlands.Global.AdelicStandardWeylRepresentative
import Langlands.Global.AdelicIntertwiningRightLeviRepresentative
import Langlands.Global.LocalWavePacketMainTermWeylSets
import Langlands.Global.LocalWavePacketStandardRegularity
import Langlands.Global.AdelicStandardRootFunctional
import Langlands.GroupScheme.Rational.ParabolicStrictWeylDisplacement
import Langlands.Group.RelativeWeylMinimalUniqueProof
import Langlands.Group.RelativeWeylSolomonProof

/-! # Weyl classes of the full-source Bruhat cells -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Weyl" => relativeWeylGroup fam.i
local notation "act" => schemeWeylCharacterAction fam.i
local notation "Point" => (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)

/-- The chamber embedding of real parameters of `P_I` into `X^*(T) ⊗ ℝ` is injective. -/
theorem chamberEmbedding_injective (I : Idx) : Function.Injective (fam.chamberEmbedding I) := by
  intro x y h
  apply fam.torusRestrictReal_injective I
  rwa [← fam.chamberEmbedding_apply_eq_torusRestrictReal,
    ← fam.chamberEmbedding_apply_eq_torusRestrictReal]

omit [NumberField F] [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The real part of a Weyl-transported parameter is the real Weyl transport of the real part. -/
theorem parameterRealPart_weylParameter {P M Q M' : GroupScheme (Spec (CommRingCat.of F))}
    (l : M ⟶ P) (c : M' ⟶ M) (π : Q ⟶ M') (lam : ComplexCharacterParameter F P) :
    parameterRealPart F Q (weylParameter l c π lam) =
      realWeylParameter l c π (parameterRealPart F P lam) := by
  induction lam using TensorProduct.inductionOn with
  | tmul s χ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Chamber transport by a normalizer representative.** For a Weyl conjugation `(n, c)` from
`P_I` to `P_L` with `n` normalizing the maximal split torus, the transported parameter has
chamber image the Weyl translate by the class of `n` of the chamber image of the parameter. -/
theorem chamberEmbedding_weylParameter {I L : Idx} (n : normalizerPoints fam.i)
    {c : fam.M L ⟶ fam.M I} {π : fam.P L ⟶ fam.M L} (hπ : fam.l L ≫ π = 𝟙 (fam.M L))
    (hw : IsWeylConjugation (fam.p I) (fam.l I) (fam.p L) (fam.l L) n.val c)
    (lam : ComplexCharacterParameter F (fam.P I)) :
    fam.chamberEmbedding L (parameterRealPart F (fam.P L) (weylParameter (fam.l I) c π lam)) =
      relativeWeylRealCharacterAction fam.i (QuotientGroup.mk n)
        (fam.chamberEmbedding I (parameterRealPart F (fam.P I) lam)) := by
  have hid : parameterRestrict (𝟙 (fam.P I)) lam = lam := by
    induction lam using TensorProduct.inductionOn with
    | tmul s χ =>
      change s ⊗ₜ[ℤ] characterRestrict (𝟙 (fam.P I)) χ = s ⊗ₜ[ℤ] χ
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := fam.standardBruhatParameter I I L (𝟙 (fam.P I)) n c π (Category.id_comp _) hπ hw lam
  rwa [hid] at h

/-- **Parameter maps from chamber images.** Two Weyl parameter maps from `P_I` to `P_L` whose
chamber images agree for every parameter are equal. -/
theorem weylParameter_eq_of_chamberEmbedding_eq {I L : Idx} {c₁ c₂ : fam.M L ⟶ fam.M I}
    {π₁ π₂ : fam.P L ⟶ fam.M L}
    (h : ∀ lam : ComplexCharacterParameter F (fam.P I),
      fam.chamberEmbedding L (parameterRealPart F (fam.P L) (weylParameter (fam.l I) c₁ π₁ lam)) =
        fam.chamberEmbedding L (parameterRealPart F (fam.P L) (weylParameter (fam.l I) c₂ π₂ lam))) :
    weylParameter (F := F) (fam.l I) c₁ π₁ = weylParameter (fam.l I) c₂ π₂ := by
  apply weylParameter_eq_of_realWeylParameter_eq
  apply TensorProduct.AlgebraTensorModule.ext
  intro s χ
  have hs := fam.chamberEmbedding_injective L (h ((s : ℂ) ⊗ₜ[ℤ] χ))
  rw [parameterRealPart_weylParameter, parameterRealPart_weylParameter] at hs
  simpa only [parameterRealPart_tmul, Complex.ofReal_re] using hs

/-- **Weyl class of a Weyl conjugation.** A Weyl conjugation `(w, c)` from `P_I` to `P_L` has a
relative Weyl class `u` carrying the simple roots of `I` into `L`, with `u⁻¹` carrying those of
`L` into `I`, such that the transported parameter has chamber image the `u`-translate of the
chamber image of the parameter. -/
theorem exists_weylClass {I L : Idx} {w : Point} {c : fam.M L ⟶ fam.M I}
    (hw : IsWeylConjugation (fam.p I) (fam.l I) (fam.p L) (fam.l L) w c)
    {π : fam.P L ⟶ fam.M L} (hπ : fam.l L ≫ π = 𝟙 (fam.M L)) :
    ∃ u : Weyl, (∀ α ∈ I.val, act u α ∈ L.val) ∧ (∀ α ∈ L.val, act u⁻¹ α ∈ I.val) ∧
      ∀ lam : ComplexCharacterParameter F (fam.P I),
        fam.chamberEmbedding L (parameterRealPart F (fam.P L) (weylParameter (fam.l I) c π lam)) =
          relativeWeylRealCharacterAction fam.i u
            (fam.chamberEmbedding I (parameterRealPart F (fam.P I) lam)) := by
  classical
  have hG := fam.connectedReductive
  obtain ⟨z, hz⟩ := fam.exists_normalizerPoints_mul_levi hw
  have hw₀ := hw.mul_right_levi z
  have : Finite (SimpleRoot fam.i fam.ν) :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).to_subtype
  obtain ⟨LI, hLI⟩ := fam.exists_rootSet_eq I
  obtain ⟨LJ, hLJ⟩ := fam.exists_rootSet_eq L
  have hIr : SubgroupFunctor.range (fam.l I ≫ fam.p I) =
      standardLevi fam.i fam.ν (rootSet fam.i fam.ν LI) := by
    rw [hLI]
    exact (fam.isCompatible I).levi_eq
  have hJr : SubgroupFunctor.range (fam.l L ≫ fam.p L) =
      standardLevi fam.i fam.ν (rootSet fam.i fam.ν LJ) := by
    rw [hLJ]
    exact (fam.isCompatible L).levi_eq
  obtain ⟨z', n', hn', hIJ, hJI⟩ := standardWeylRepresentative F G (fam.P I) (fam.M I) (fam.P L)
    (fam.M L) fam.T fam.i fam.ν LI LJ (fam.p I) (fam.l I) (fam.p L) (fam.l L) hG fam.maximalSplit
    fam.generic hIr hJr ⟨_, hz⟩ _ hw₀
  have hw₁ := hw₀.mul_right_levi z'
  rw [← hn'] at hw₁
  refine ⟨QuotientGroup.mk n', fun α hα => ?_, fun α hα => ?_, fun lam => ?_⟩
  · rw [← hLJ]
    exact hIJ α (hLI ▸ hα)
  · rw [← hLI]
    exact hJI α (hLJ ▸ hα)
  · rw [← fam.chamberEmbedding_weylParameter n' hπ hw₁ lam, weylParameter_comp_innerIso_inv,
      weylParameter_comp_innerIso_inv]

section Chamber

variable [Fintype (relativeWeylGroup fam.i)] (D : RelativeRootReflectionData fam.i)

omit [NumberField F] in
/-- A relative root has positive square length for the invariant form. -/
theorem invariantForm_root_self_pos {α : characterLattice fam.T} (hα : α ∈ relativeRoots fam.i) :
    0 < fam.torusForm ((1 : ℝ) ⊗ₜ[ℤ] α) ((1 : ℝ) ⊗ₜ[ℤ] α) := by
  apply relativeWeylInvariantForm_pos
  intro h0
  have h2 := fam.coroots.pair_root_realCoroot ⟨α, hα⟩
  change RealTorusSpace.pair fam.T ((1 : ℝ) ⊗ₜ[ℤ] α) (fam.coroots.realCoroot ⟨α, hα⟩) = 2 at h2
  rw [h0, map_zero, LinearMap.zero_apply] at h2
  norm_num at h2

omit [NumberField F] in
/-- The coroot pairing of a relative root has the sign of the invariant form pairing. -/
theorem pair_corootVector_pos_iff {α : characterLattice fam.T} (hα : α ∈ relativeRoots fam.i)
    (z : Vstar fam.T) :
    0 < RealTorusSpace.pair fam.T z (ArthurTruncation.corootVector D α) ↔
      0 < fam.torusForm z ((1 : ℝ) ⊗ₜ[ℤ] α) := by
  have hcv : ArthurTruncation.corootVector D α = (1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨α, hα⟩ := by
    simp only [ArthurTruncation.corootVector, hα, ↓reduceDIte]
    rfl
  have h2 := D.two_mul_invariantForm_root fam.maximalSplit.isSplitSubtorus.1 ⟨α, hα⟩ z
  have hQ := fam.invariantForm_root_self_pos hα
  change 2 * fam.torusForm z ((1 : ℝ) ⊗ₜ[ℤ] α) =
    RealTorusSpace.pair fam.T z ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨α, hα⟩) *
      fam.torusForm ((1 : ℝ) ⊗ₜ[ℤ] α) ((1 : ℝ) ⊗ₜ[ℤ] α) at h2
  rw [hcv]
  constructor
  · intro h
    have := mul_pos h hQ
    linarith
  · intro h
    by_contra hn
    rw [not_lt] at hn
    have := mul_nonpos_of_nonpos_of_nonneg hn hQ.le
    linarith

omit [NumberField F] in
/-- The real characters of `P_I` are orthogonal to the closure of `I`. -/
theorem invariantForm_torusRestrictReal_eq_zero {I : Idx} (x : RealCharacterParameter F (fam.P I))
    {χ : characterLattice fam.T} (hχ : χ ∈ AddSubmonoid.closure I.val) :
    fam.torusForm (fam.torusRestrictReal I x) ((1 : ℝ) ⊗ₜ[ℤ] χ) = 0 := by
  induction hχ using AddSubmonoid.closure_induction with
  | mem β hβ =>
    have hβr : β ∈ relativeRoots fam.i :=
      simpleRelativeRoots_subset_relativeRoots fam.i fam.ν (I.property hβ)
    have hann := fam.torusRestrictReal_mem_corootAnnihilator I x
    rw [mem_corootAnnihilator] at hann
    exact fam.coroots.invariantForm_root_eq_zero _ ⟨β, hβr⟩ (hann ⟨β, hβr⟩ hβ)
  | zero => simp
  | add a b _ _ ha hb => rw [TensorProduct.tmul_add, map_add, ha, hb, add_zero]

omit [NumberField F] in
/-- **Positivity on the open face.** If the real character `x` of `P_I` pairs positively with
the coroots of the simple roots outside `I`, it pairs positively, for the invariant form, with
every positive root outside the closure of `I`. -/
theorem invariantForm_torusRestrictReal_pos {I : Idx} (x : RealCharacterParameter F (fam.P I))
    (hx : ∀ α ∈ simpleRelativeRoots fam.i fam.ν, α ∉ I.val →
      0 < RealTorusSpace.pair fam.T (fam.torusRestrictReal I x) (ArthurTruncation.corootVector D α))
    {χ : characterLattice fam.T} (hχ : χ ∈ positiveRelativeRoots fam.i fam.ν)
    (hχI : χ ∉ AddSubmonoid.closure I.val) :
    0 < fam.torusForm (fam.torusRestrictReal I x) ((1 : ℝ) ⊗ₜ[ℤ] χ) := by
  have hbig : ∀ z ∈ AddSubmonoid.closure (simpleRelativeRoots fam.i fam.ν),
      z ∈ AddSubmonoid.closure I.val ∨ 0 < fam.torusForm (fam.torusRestrictReal I x) ((1 : ℝ) ⊗ₜ[ℤ] z) := by
    intro z hz
    induction hz using AddSubmonoid.closure_induction with
    | mem β hβ =>
      by_cases hβI : β ∈ I.val
      · exact Or.inl (AddSubmonoid.subset_closure hβI)
      · exact Or.inr ((fam.pair_corootVector_pos_iff D
          (simpleRelativeRoots_subset_relativeRoots fam.i fam.ν hβ) _).mp (hx β hβ hβI))
    | zero => exact Or.inl (zero_mem _)
    | add a b _ _ ha hb =>
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl (add_mem ha hb)
      · right
        rw [TensorProduct.tmul_add, map_add, fam.invariantForm_torusRestrictReal_eq_zero x ha,
          zero_add]
        exact hb
      · right
        rw [TensorProduct.tmul_add, map_add, fam.invariantForm_torusRestrictReal_eq_zero x hb,
          add_zero]
        exact ha
      · right
        rw [TensorProduct.tmul_add, map_add]
        exact add_pos ha hb
  exact (hbig χ (DominantDisplacement.positive_mem_closure hχ)).resolve_left hχI

/-- **Stabilizer of an open-face vector.** If two Weyl elements agree on the real character `x`
of `P_I`, which pairs positively with the coroots of the simple roots outside `I`, then they
differ by an element of the standard Weyl subgroup of `I`. -/
theorem inv_mul_mem_standardRelativeWeylGroup {I : Idx} (x : RealCharacterParameter F (fam.P I))
    (hx : ∀ α ∈ simpleRelativeRoots fam.i fam.ν, α ∉ I.val →
      0 < RealTorusSpace.pair fam.T (fam.torusRestrictReal I x) (ArthurTruncation.corootVector D α))
    {u u' : Weyl}
    (h : relativeWeylRealCharacterAction fam.i u (fam.torusRestrictReal I x) =
      relativeWeylRealCharacterAction fam.i u' (fam.torusRestrictReal I x)) :
    u⁻¹ * u' ∈ standardRelativeWeylGroup fam.i fam.ν I.val := by
  set y := fam.torusRestrictReal I x with hy
  have hrel (α : SimpleRoot fam.i fam.ν) : α.val ∈ relativeRoots fam.i := α.property.1.1
  have hcv (α : SimpleRoot fam.i fam.ν) :
      ArthurTruncation.corootVector D α.val = (1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨α.val, hrel α⟩ := by
    simp only [ArthurTruncation.corootVector, hrel α, ↓reduceDIte]
    rfl
  have hzero (α : SimpleRoot fam.i fam.ν) (hα : α.val ∈ I.val) :
      RealTorusSpace.pair fam.T y ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨α.val, hrel α⟩) = 0 := by
    have h2 := D.two_mul_invariantForm_root fam.maximalSplit.isSplitSubtorus.1 ⟨α.val, hrel α⟩ y
    have hQ := fam.invariantForm_root_self_pos (hrel α)
    have hB := fam.invariantForm_torusRestrictReal_eq_zero x (AddSubmonoid.subset_closure hα)
    change 2 * fam.torusForm y ((1 : ℝ) ⊗ₜ[ℤ] α.val) =
      RealTorusSpace.pair fam.T y ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨α.val, hrel α⟩) *
        fam.torusForm ((1 : ℝ) ⊗ₜ[ℤ] α.val) ((1 : ℝ) ⊗ₜ[ℤ] α.val) at h2
    rw [hB, mul_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_right hQ.ne'
  refine ((fam.rootPresentation I).restrict_displacement_eq_zero_iff fam.connectedReductive D y
    (fun α => ?_) (fun α hα => ?_) (u⁻¹ * u')).mp ?_
  · by_cases hαI : α.val ∈ I.val
    · exact (hzero α hαI).ge
    · have := hx α.val α.property hαI
      rw [hcv] at this
      exact this.le
  · have := hx α.val α.property hα
    rwa [hcv] at this
  · have hfix : relativeWeylFullRealAction fam.i (u⁻¹ * u') y = y := by
      change relativeWeylRealCharacterAction fam.i (u⁻¹ * u') y = y
      rw [map_mul, LinearEquiv.mul_apply, ← h, ← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel,
        map_one]
      rfl
    rw [relativeWeylDisplacement_apply, hfix, sub_self, map_zero]

end Chamber

section Cells

omit [NumberField F] in
/-- The root set of the simple roots of a standard index is the index. -/
theorem rootSet_simpleRootsOfIndex_eq (J : Idx) :
    rootSet fam.i fam.ν (fam.simpleRootsOfIndex J) = J.val :=
  congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex J)

omit [NumberField F] in
theorem mem_simpleRootsOfIndex_iff_val {J : Idx} (a : SimpleRoot fam.i fam.ν) :
    a ∈ fam.simpleRootsOfIndex J ↔ a.val ∈ J.val := by
  rw [← val_mem_rootSet fam.i fam.ν, fam.rootSet_simpleRootsOfIndex_eq]

omit [NumberField F] in
/-- A simple root outside a standard index is not in the additive closure of the index. -/
theorem simple_notMem_closure {L : Idx} {α : characterLattice fam.T}
    (hα : α ∈ simpleRelativeRoots fam.i fam.ν) (hαL : α ∉ L.val) :
    α ∉ AddSubmonoid.closure L.val := by
  intro hmem
  obtain ⟨ζ, hζ, _, _⟩ := (fam.isCompatible L).realization
  have h0 := hζ.pairing_eq_zero_of_mem_closure fam.i fam.ν hmem
  have hpos := hζ.2.2 α hα hαL
  exact hpos.ne' h0

omit [NumberField F] in
/-- A Weyl translate of a simple root is a positive root or the negative of one. -/
theorem act_simple_pos_or_neg_pos {CM : CoxeterMatrix (SimpleRoot fam.i fam.ν)}
    {cs : CoxeterSystem CM Weyl} (h : IsRelativeWeylCoxeterRealization fam.i fam.ν cs)
    (u : Weyl) (a : SimpleRoot fam.i fam.ν) :
    act u a.val ∈ positiveRelativeRoots fam.i fam.ν ∨
      -(act u a.val) ∈ positiveRelativeRoots fam.i fam.ν := by
  obtain ⟨f, hfa, hsf⟩ := h.1 a
  have hsa : act (cs.simple a) a.val = -a.val := by
    rw [hsf, hfa, two_zsmul]
    abel
  rcases cs.length_mul_simple u a with hl | hl
  · left
    exact (h.2.2.1 u a).mp (by omega)
  · right
    have hlt : cs.length (u * cs.simple a) < cs.length (u * cs.simple a * cs.simple a) := by
      rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
      omega
    have hpos := (h.2.2.1 (u * cs.simple a) a).mp hlt
    rwa [map_mul, LinearEquiv.mul_apply, hsa, map_neg] at hpos

omit [NumberField F] in
/-- The inverse of a Weyl class undoes its action on characters. -/
theorem act_act_inv (u : Weyl) (χ : characterLattice fam.T) : act u (act u⁻¹ χ) = χ := by
  rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

omit [NumberField F] in
theorem act_inv_act (u : Weyl) (χ : characterLattice fam.T) : act u⁻¹ (act u χ) = χ := by
  rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

omit [NumberField F] in
/-- Moving a Weyl class across the invariant form. -/
theorem torusForm_relativeWeylRealCharacterAction [Fintype (relativeWeylGroup fam.i)] (u : Weyl)
    (y : Vstar fam.T) (χ : characterLattice fam.T) :
    fam.torusForm (relativeWeylRealCharacterAction fam.i u y) ((1 : ℝ) ⊗ₜ[ℤ] χ) =
      fam.torusForm y ((1 : ℝ) ⊗ₜ[ℤ] act u⁻¹ χ) := by
  have h := relativeWeylInvariantForm_invariant fam.i fam.maximalSplit.isSplitSubtorus.1 u y
    ((1 : ℝ) ⊗ₜ[ℤ] act u⁻¹ χ)
  rw [relativeWeylRealCharacterAction_tmul] at h
  have he : relativeWeylCharacterAction fam.i u (act u⁻¹ χ) = χ := fam.act_act_inv u χ
  rw [he] at h
  exact h

end Cells

namespace StandardBruhatConstantTermData

variable {fam} {I Q : StandardIndex F G fam.i fam.ν} (b : StandardBruhatConstantTermData fam I Q)

omit [NumberField F] in
/-- The Coxeter parabolic subgroup of the simple roots of a standard index is its standard
relative Weyl group. -/
theorem standardSubgroup_simpleRootsOfIndex (J : Idx) :
    standardSubgroup b.system (fam.simpleRootsOfIndex J) =
      standardRelativeWeylGroup fam.i fam.ν J.val := by
  rw [b.realizes.2.2.2.2, fam.rootSet_simpleRootsOfIndex_eq]

omit [NumberField F] in
/-- Two minimal double coset representatives differing on the right by the standard Weyl
group of `I` are equal. -/
theorem index_eq_of_inv_mul_mem {x y : b.Index}
    (h : x.val⁻¹ * y.val ∈ standardRelativeWeylGroup fam.i fam.ν I.val) : x = y := by
  rw [← b.standardSubgroup_simpleRootsOfIndex] at h
  apply Subtype.ext
  exact minimalRepresentativeUnique_proof b.system _ _ x.val x.val y.val
    (mem_doubleCoset_self _ _ _ _) ⟨1, (standardSubgroup _ _).one_mem, x.val⁻¹ * y.val, h, by group⟩
    x.property y.property

omit [NumberField F] in
/-- A minimal representative sends the simple roots of `I` to positive roots. -/
theorem act_pos (x : b.Index) (a : SimpleRoot fam.i fam.ν) (ha : a ∈ fam.simpleRootsOfIndex I) :
    act x.val a.val ∈ positiveRelativeRoots fam.i fam.ν :=
  (b.realizes.2.2.1 x.val a).mp
    (((minimalityLengthCriterion_proof b.system) _ _ x.val).mp x.property |>.2 a ha)

omit [NumberField F] in
/-- The inverse of a minimal representative sends the simple roots of `Q` to positive roots. -/
theorem act_inv_pos (x : b.Index) (a : SimpleRoot fam.i fam.ν)
    (ha : a ∈ fam.simpleRootsOfIndex Q) :
    act x.val⁻¹ a.val ∈ positiveRelativeRoots fam.i fam.ν := by
  apply (b.realizes.2.2.1 x.val⁻¹ a).mp
  have h1 := (((minimalityLengthCriterion_proof b.system) _ _ x.val).mp x.property).1 a ha
  have h2 : b.system.length (x.val⁻¹ * b.system.simple a) =
      b.system.length (b.system.simple a * x.val) := by
    rw [← b.system.length_inv, mul_inv_rev, inv_inv, b.system.inv_simple]
  rw [b.system.length_inv, h2]
  exact h1

omit [NumberField F] in
/-- For a full-source cell, the target index is the Weyl image of `I`. -/
theorem targetIndex_val_of_fullSource (x : b.Index) (hx : b.sourceIndex x = I) :
    (b.targetIndex x).val = act x.val '' I.val := by
  classical
  have hW := relativeWeylCoxeter F G fam.connectedReductive fam.T fam.i fam.maximalSplit fam.ν
    fam.generic
  let : Finite Weyl := hW.1
  let : Finite (SimpleRoot fam.i fam.ν) := hW.2.1
  let : Fintype (SimpleRoot fam.i fam.ν) := Fintype.ofFinite _
  have hsrc := (b.sourceIndex_eq_iff x).mp hx
  change rootSet fam.i fam.ν (intersectionSubset b.system (fam.simpleRootsOfIndex I)
    (fam.simpleRootsOfIndex Q) x.val⁻¹) = _
  ext χ
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [intersectionSubset, Finset.mem_coe, Finset.mem_filter] at hj
    obtain ⟨hjQ, hmem⟩ := hj
    obtain ⟨a, ha, he⟩ := exists_conj_simple_eq_of_isMinimal b.system
      (isMinimal_inv b.system x.property) hjQ hmem
    have he' : x.val * b.system.simple a * x.val⁻¹ = b.system.simple j := by
      rw [← he]
      group
    exact ⟨a.val, (fam.mem_simpleRootsOfIndex_iff_val a).mp ha,
      b.realizes.root_eq_of_conj_simple x.val a j (b.act_pos x a ha) he'⟩
  · rintro ⟨α, hα, rfl⟩
    have hc := hsrc α hα
    let a : SimpleRoot fam.i fam.ν := ⟨α, I.property hα⟩
    let c : SimpleRoot fam.i fam.ν := ⟨act x.val α, Q.property hc⟩
    have hpos : act x.val a.val ∈ positiveRelativeRoots fam.i fam.ν := c.property.1
    have he := (b.realizes.conj_simple_iff fam.maximalSplit.isSplitSubtorus.1 x.val a c hpos).mpr rfl
    refine ⟨c, ?_, rfl⟩
    simp only [intersectionSubset, Finset.mem_coe, Finset.mem_filter]
    refine ⟨(fam.mem_simpleRootsOfIndex_iff_val c).mpr hc, ?_⟩
    have hconj : x.val⁻¹ * b.system.simple c * x.val⁻¹⁻¹ = b.system.simple a := by
      rw [← he]
      group
    rw [hconj]
    exact simple_mem_standardSubgroup b.system ((fam.mem_simpleRootsOfIndex_iff_val a).mpr hα)

/-- The Levi map of the Bruhat piece of a cell, as a Weyl conjugation between the source and
target indices. -/
theorem exists_weylConjugation_of_piece (x : b.Index) {I₁ L : StandardIndex F G fam.i fam.ν}
    (hs : b.sourceIndex x = I₁) (hL : b.targetIndex x = L) :
    ∃ c : fam.M L ⟶ fam.M I₁,
      IsWeylConjugation (fam.p I₁) (fam.l I₁) (fam.p L) (fam.l L) (b.lift x).val c := by
  subst hs hL
  exact ⟨_, (b.piece x).weylLevi⟩

section Chamber

variable [Fintype (relativeWeylGroup fam.i)] (D : RelativeRootReflectionData fam.i)

omit [NumberField F] in
/-- **Positivity of a full-source cell.** For a full-source cell `x` and a real character `y`
of `P_I` in the open face of `I`, the translate `x y` pairs positively with the coroots of the
simple roots of `Q` outside the target index. -/
theorem fullSource_pair_pos (x : b.Index) (hx : b.sourceIndex x = I)
    (y : RealCharacterParameter F (fam.P I))
    (hy : ∀ α ∈ simpleRelativeRoots fam.i fam.ν, α ∉ I.val →
      0 < RealTorusSpace.pair fam.T (fam.torusRestrictReal I y) (ArthurTruncation.corootVector D α))
    {α : characterLattice fam.T} (hαQ : α ∈ Q.val) (hαL : α ∉ (b.targetIndex x).val) :
    0 < RealTorusSpace.pair fam.T
      (relativeWeylRealCharacterAction fam.i x.val (fam.torusRestrictReal I y))
      (ArthurTruncation.corootVector D α) := by
  have hαs : α ∈ simpleRelativeRoots fam.i fam.ν := Q.property hαQ
  rw [fam.pair_corootVector_pos_iff D hαs.1.1, fam.torusForm_relativeWeylRealCharacterAction]
  let a : SimpleRoot fam.i fam.ν := ⟨α, hαs⟩
  have hpos := b.act_inv_pos x a ((fam.mem_simpleRootsOfIndex_iff_val a).mpr hαQ)
  apply fam.invariantForm_torusRestrictReal_pos D y hy hpos
  intro hmem
  apply fam.simple_notMem_closure hαs hαL
  have hcl : ∀ z ∈ AddSubmonoid.closure I.val,
      act x.val z ∈ AddSubmonoid.closure (b.targetIndex x).val := by
    intro z hz
    induction hz using AddSubmonoid.closure_induction with
    | mem β hβ =>
      apply AddSubmonoid.subset_closure
      rw [b.targetIndex_val_of_fullSource x hx]
      exact ⟨β, hβ, rfl⟩
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | add c d _ _ hc hd =>
      rw [map_add]
      exact add_mem hc hd
  have h := hcl _ hmem
  rwa [fam.act_act_inv] at h

omit [NumberField F] in
/-- **Cells from aligned Weyl classes.** A Weyl class `u` carrying the simple roots of `I`
onto those of `S ≤ Q`, whose translate of an open-face character of `I` pairs positively with
the coroots of the simple roots of `Q` outside `S`, is a full-source cell with target `S`. -/
theorem exists_index_of_aligned {S : StandardIndex F G fam.i fam.ν} (hSQ : S ≤ Q) (u : Weyl)
    (hu₁ : ∀ α ∈ I.val, act u α ∈ S.val) (hu₂ : ∀ α ∈ S.val, act u⁻¹ α ∈ I.val)
    (y : RealCharacterParameter F (fam.P I))
    (hy : ∀ α ∈ simpleRelativeRoots fam.i fam.ν, α ∉ I.val →
      0 < RealTorusSpace.pair fam.T (fam.torusRestrictReal I y) (ArthurTruncation.corootVector D α))
    (hred : ∀ α ∈ Q.val, α ∉ S.val →
      0 < RealTorusSpace.pair fam.T
        (relativeWeylRealCharacterAction fam.i u (fam.torusRestrictReal I y))
        (ArthurTruncation.corootVector D α)) :
    ∃ x : b.Index, x.val = u ∧ b.sourceIndex x = I ∧ b.targetIndex x = S := by
  have hmin : IsMinimal b.system (fam.simpleRootsOfIndex Q) (fam.simpleRootsOfIndex I) u := by
    refine ((minimalityLengthCriterion_proof b.system) _ _ u).mpr
      ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have hpos : act u⁻¹ a.val ∈ positiveRelativeRoots fam.i fam.ν := by
        have haQ := (fam.mem_simpleRootsOfIndex_iff_val a).mp ha
        by_cases haS : a.val ∈ S.val
        · exact (I.property (hu₂ _ haS)).1
        · rcases fam.act_simple_pos_or_neg_pos b.realizes u⁻¹ a with h | h
          · exact h
          · exfalso
            have hr := hred a.val haQ haS
            rw [fam.pair_corootVector_pos_iff D a.property.1.1,
              fam.torusForm_relativeWeylRealCharacterAction] at hr
            have hnn : 0 ≤ fam.torusForm (fam.torusRestrictReal I y)
                ((1 : ℝ) ⊗ₜ[ℤ] (-(act u⁻¹ a.val))) := by
              by_cases hcl : -(act u⁻¹ a.val) ∈ AddSubmonoid.closure I.val
              · exact (fam.invariantForm_torusRestrictReal_eq_zero y hcl).ge
              · exact (fam.invariantForm_torusRestrictReal_pos D y hy h hcl).le
            rw [TensorProduct.tmul_neg, map_neg] at hnn
            linarith
      have h := (b.realizes.2.2.1 u⁻¹ a).mpr hpos
      have h2 : b.system.length (u⁻¹ * b.system.simple a) =
          b.system.length (b.system.simple a * u) := by
        rw [← b.system.length_inv, mul_inv_rev, inv_inv, b.system.inv_simple]
      rw [b.system.length_inv, h2] at h
      exact h
    · exact (b.realizes.2.2.1 u a).mpr
        (S.property (hu₁ _ ((fam.mem_simpleRootsOfIndex_iff_val a).mp ha))).1
  let x : b.Index := ⟨u, hmin⟩
  have hsrc : b.sourceIndex x = I := (b.sourceIndex_eq_iff x).mpr fun α hα => hSQ (hu₁ α hα)
  refine ⟨x, rfl, hsrc, Subtype.ext ?_⟩
  rw [b.targetIndex_val_of_fullSource x hsrc]
  apply Set.Subset.antisymm
  · rintro _ ⟨α, hα, rfl⟩
    exact hu₁ α hα
  · intro α hα
    exact ⟨_, hu₂ α hα, fam.act_act_inv u α⟩

open Classical in
/-- **Reduced Weyl conjugations and full-source cells.** Let `idx : Lab → Idx` be a bijection
and, for each `S : Lab`, let `cw S t` (`t : Ω S`) be Weyl conjugations from `P_I` to `P_{idx S}`
whose parameter maps are distinct and exhaust the Weyl parameter set. Let `Reg` be a set of
parameters, nonempty, whose real parts lie in the open face of `I`. Call `(S, t)` reduced for
`Q` if `idx S ≤ Q` and, at every parameter in `Reg`, the transported real part pairs positively
with the coroots of the simple roots of `Q` outside `idx S`. Then the reduced pairs are in
bijection with the full-source cells of `b`, matching `(S, t)` with the cell `x` with target
index `idx S` and with chamber transport by `x`. Hence any two families of values that agree
on matched pairs have equal sums. -/
theorem sum_reduced_eq_sum_fullSource {Lab : Type} [Fintype Lab]
    (idx : Lab → StandardIndex F G fam.i fam.ν) (hidx : Function.Bijective idx)
    (Ω : Lab → Type) [∀ S, Fintype (Ω S)] (w : ∀ S, Ω S → Point)
    (cw : ∀ S, Ω S → (fam.M (idx S) ⟶ fam.M I)) (π : ∀ S, fam.P (idx S) ⟶ fam.M (idx S))
    (hπ : ∀ S, fam.l (idx S) ≫ π S = 𝟙 (fam.M (idx S)))
    (hw : ∀ S t, IsWeylConjugation (fam.p I) (fam.l I) (fam.p (idx S)) (fam.l (idx S))
      (w S t) (cw S t))
    (hinj : ∀ S, Function.Injective (fun t => weylParameter (F := F) (fam.l I) (cw S t) (π S)))
    (hexh : ∀ S, ∀ σ ∈ weylParameterSet (fam.p I) (fam.l I) (fam.p (idx S)) (fam.l (idx S)) (π S),
      ∃ t, weylParameter (fam.l I) (cw S t) (π S) = σ)
    (Reg : ComplexCharacterParameter F (fam.P I) → Prop)
    (hReg : ∀ lam, Reg lam → ∀ α ∈ simpleRelativeRoots fam.i fam.ν, α ∉ I.val →
      0 < RealTorusSpace.pair fam.T (fam.torusRestrictReal I (parameterRealPart F (fam.P I) lam))
        (ArthurTruncation.corootVector D α))
    (lam₀ : ComplexCharacterParameter F (fam.P I)) (hlam₀ : Reg lam₀)
    {β : Type*} [AddCommMonoid β] (f : ∀ S, Ω S → β) (g : b.Index → β)
    (hfg : ∀ S t (x : b.Index), b.sourceIndex x = I → b.targetIndex x = idx S →
      (∀ lam, fam.chamberEmbedding (idx S) (parameterRealPart F (fam.P (idx S))
          (weylParameter (fam.l I) (cw S t) (π S) lam)) =
        relativeWeylRealCharacterAction fam.i x.val
          (fam.chamberEmbedding I (parameterRealPart F (fam.P I) lam))) →
      f S t = g x) :
    ∑ S, ∑ t ∈ Finset.univ.filter (fun t : Ω S => idx S ≤ Q ∧
        ∀ α ∈ Q.val, α ∉ (idx S).val → ∀ lam, Reg lam →
          0 < RealTorusSpace.pair fam.T (fam.torusRestrictReal (idx S)
            (parameterRealPart F (fam.P (idx S)) (weylParameter (fam.l I) (cw S t) (π S) lam)))
            (ArthurTruncation.corootVector D α)), f S t =
      ∑ x ∈ Finset.univ.filter (fun x : b.Index => b.sourceIndex x = I), g x := by
  let Ch : ∀ S, Ω S → b.Index → Prop := fun S t x => ∀ lam,
    fam.chamberEmbedding (idx S) (parameterRealPart F (fam.P (idx S))
        (weylParameter (fam.l I) (cw S t) (π S) lam)) =
      relativeWeylRealCharacterAction fam.i x.val
        (fam.chamberEmbedding I (parameterRealPart F (fam.P I) lam))
  let Red : ∀ S, Ω S → Prop := fun S t => idx S ≤ Q ∧
    ∀ α ∈ Q.val, α ∉ (idx S).val → ∀ lam, Reg lam →
      0 < RealTorusSpace.pair fam.T (fam.torusRestrictReal (idx S)
        (parameterRealPart F (fam.P (idx S)) (weylParameter (fam.l I) (cw S t) (π S) lam)))
        (ArthurTruncation.corootVector D α)
  have hmem : ∀ p : Σ S, Ω S,
      p ∈ Finset.univ.sigma (fun S => Finset.univ.filter (fun t : Ω S => Red S t)) ↔
        Red p.1 p.2 := by
    rintro ⟨S, t⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
  have hfwd : ∀ p : Σ S, Ω S, Red p.1 p.2 →
      ∃ x : b.Index, b.sourceIndex x = I ∧ b.targetIndex x = idx p.1 ∧ Ch p.1 p.2 x := by
    rintro ⟨S, t⟩ ⟨hSQ, hred⟩
    obtain ⟨u, hu₁, hu₂, hch⟩ := fam.exists_weylClass (hw S t) (hπ S)
    have hred' : ∀ α ∈ Q.val, α ∉ (idx S).val →
        0 < RealTorusSpace.pair fam.T (relativeWeylRealCharacterAction fam.i u
          (fam.torusRestrictReal I (parameterRealPart F (fam.P I) lam₀)))
          (ArthurTruncation.corootVector D α) := by
      intro α hαQ hαS
      have h := hred α hαQ hαS lam₀ hlam₀
      rwa [← fam.chamberEmbedding_apply_eq_torusRestrictReal, hch,
        fam.chamberEmbedding_apply_eq_torusRestrictReal] at h
    obtain ⟨x, hxu, hsrc, htgt⟩ :=
      b.exists_index_of_aligned D hSQ u hu₁ hu₂ _ (hReg lam₀ hlam₀) hred'
    exact ⟨x, hsrc, htgt, fun lam => by rw [hxu]; exact hch lam⟩
  have hbwd : ∀ x : b.Index, b.sourceIndex x = I →
      ∃ (S : Lab) (t : Ω S), Red S t ∧ Ch S t x := by
    intro x hx
    obtain ⟨S, hS⟩ := hidx.2 (b.targetIndex x)
    obtain ⟨c, hc⟩ := b.exists_weylConjugation_of_piece x hx hS.symm
    obtain ⟨t, ht⟩ := hexh S (weylParameter (fam.l I) c (π S)) ⟨(b.lift x).val, c, hc, rfl⟩
    have hch : Ch S t x := by
      intro lam
      have h := fam.chamberEmbedding_weylParameter (b.lift x) (hπ S) hc lam
      rw [b.lift_spec] at h
      change fam.chamberEmbedding (idx S) (parameterRealPart F (fam.P (idx S))
          (weylParameter (fam.l I) (cw S t) (π S) lam)) = _
      rw [ht]
      exact h
    refine ⟨S, t, ⟨hS ▸ b.targetIndex_le x, fun α hαQ hαS lam hlam => ?_⟩, hch⟩
    rw [← fam.chamberEmbedding_apply_eq_torusRestrictReal, hch lam,
      fam.chamberEmbedding_apply_eq_torusRestrictReal]
    exact b.fullSource_pair_pos D x hx _ (hReg lam hlam) hαQ (hS ▸ hαS)
  have huniq : ∀ (S : Lab) (t : Ω S) (x x' : b.Index), Ch S t x → Ch S t x' → x = x' := by
    intro S t x x' h h'
    apply b.index_eq_of_inv_mul_mem
    apply fam.inv_mul_mem_standardRelativeWeylGroup D (parameterRealPart F (fam.P I) lam₀)
      (hReg lam₀ hlam₀)
    have h₀ := (h lam₀).symm.trans (h' lam₀)
    rwa [fam.chamberEmbedding_apply_eq_torusRestrictReal] at h₀
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p hp => (hfwd p ((hmem p).mp hp)).choose) (fun p hp => ?_)
    (fun p hp p' hp' he => ?_) (fun x hx => ?_) (fun p hp => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hfwd p ((hmem p).mp hp)).choose_spec.1
  · obtain ⟨_, ht, hc⟩ := (hfwd p ((hmem p).mp hp)).choose_spec
    obtain ⟨_, ht', hc'⟩ := (hfwd p' ((hmem p').mp hp')).choose_spec
    rw [he] at ht hc
    obtain ⟨S, t⟩ := p
    obtain ⟨S', t'⟩ := p'
    have hSS : S = S' := hidx.1 (ht.symm.trans ht')
    subst hSS
    have htt : t = t' := hinj S (fam.weylParameter_eq_of_chamberEmbedding_eq
      (fun lam => (hc lam).trans (hc' lam).symm))
    subst htt
    rfl
  · obtain ⟨S, t, hred, hch⟩ := hbwd x (Finset.mem_filter.mp hx).2
    have hp : (⟨S, t⟩ : Σ S, Ω S) ∈
        Finset.univ.sigma (fun S => Finset.univ.filter (fun t : Ω S => Red S t)) :=
      (hmem ⟨S, t⟩).mpr hred
    exact ⟨⟨S, t⟩, hp, huniq S t _ _ (hfwd ⟨S, t⟩ hred).choose_spec.2.2 hch⟩
  · obtain ⟨hs, ht, hc⟩ := (hfwd p ((hmem p).mp hp)).choose_spec
    exact hfg p.1 p.2 _ hs ht hc

end Chamber

end StandardBruhatConstantTermData

end Langlands.Global.StandardParabolicFamily
