import Langlands.Automorphic.GeneralLinearCuspidalDatumSectionCuspidalStatement
import Langlands.Automorphic.GeneralLinearCuspidalDatumSquareIntegrable
import Langlands.Automorphic.BlockShapeCuspidalLeviSlice
import Langlands.Automorphic.GeneralLinearBlockConstantTermTransitivity
import Langlands.Global.AdelicParabolicConstantTermTransitivity
import Langlands.Global.AdelicBlockSmoothSectionGrowth
import Langlands.Global.AdelicBlockEisensteinGeometry
import Langlands.Global.EisensteinConstantTerm.Core
import Langlands.Global.AdelicEisensteinParabolicRangeTransport

/-! # Sections of a cuspidal datum of `GL_n` are cuspidal along their parabolic

Proof of `GeneralLinearCuspidalDatumSectionCuspidalStatement`. A standard parabolic `Q` strictly
contained in the parabolic `P` of the block shape of the datum lies in the parabolic `Q'` of a
refinement of the shape by one cut inside one block. Transitivity of constant terms reduces the
vanishing along `Q` to the vanishing along `Q'`. The normalized period over the radical of `Q'`
splits into the period over the radical of `P`, along which the section is invariant, and the
period over the two-block radical inside the cut block, which is a matrix constant term of a
cuspidal form of that block. See the paired Markdown. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GeneralLinear
  Langlands.Global.AdelicBlockScalarSections Langlands.Global.AdelicBlockDeterminantCharacter
  Langlands.Global.AdelicBlockParabolic

section Combinatorics

variable {n : ℕ} (B : BlockShape n)

private theorem datumBlockIndex_val (i : Fin B.length) (a : Fin (B.size i)) :
    (B.index i a).val = (∑ j : Fin i.val, B.size (Fin.castLE i.isLt.le j)) + a.val := by
  change (Fin.cast B.sum_eq (finSigmaFinEquiv ⟨i, a⟩)).val = _
  rw [Fin.val_cast, finSigmaFinEquiv_apply]

/-- Every interior edge that is not a cut of `B` is the global cut of one position inside one
block of `B`. -/
theorem exists_blockShapeSingleCut_eq (a : Fin (n - 1)) (ha : a ∉ B.cuts) :
    ∃ (i : Fin B.length) (c : Fin (B.size i - 1)), blockShapeSingleCut B i c = a := by
  let x : Fin n := ⟨a.val, by omega⟩
  let y : Fin n := ⟨a.val + 1, by omega⟩
  have hxy : Geometric.blockIndex B x = Geometric.blockIndex B y := by
    refine (Geometric.blockIndex_eq_iff_cut_sides B x y).mpr fun j hj => ?_
    have hja : j.val ≠ a.val := fun h => ha (Fin.ext h ▸ hj)
    change a.val ≤ j.val ↔ a.val + 1 ≤ j.val
    omega
  obtain ⟨i, u, hu⟩ := GroupScheme.GeneralLinear.exists_eq_index B x
  obtain ⟨i', v, hv⟩ := GroupScheme.GeneralLinear.exists_eq_index B y
  have hii : i = i' := by
    rw [← Geometric.blockIndex_index B i u, ← Geometric.blockIndex_index B i' v, hu, hv, hxy]
  subst hii
  have hu' := congrArg Fin.val hu
  have hv' := congrArg Fin.val hv
  rw [datumBlockIndex_val] at hu' hv'
  change _ = a.val at hu'
  change _ = a.val + 1 at hv'
  have hvlt := v.isLt
  refine ⟨i, ⟨u.val, by omega⟩, Fin.ext ?_⟩
  change (B.index i ⟨u.val, _⟩).val = a.val
  rw [datumBlockIndex_val]
  exact hu'

variable (F : Type) [Field F] [NumberField F]

private local instance datumProofGLAffine (m : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin m) (CommRingCat.of F)

private local instance datumProofGLFiniteType (m : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin m))
  inferInstance

omit [NumberField F] in
/-- A standard parabolic of `GL_n` strictly contained in the standard parabolic of a block shape
`B` lies in the standard parabolic of the refinement of `B` by one further cut inside one block. -/
theorem exists_singleCut_blockIndex
    {Q : StandardIndex F (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F))
      (GeneralLinearStandardFamily.family F n).i (GeneralLinearStandardFamily.family F n).ν}
    (hQ : Q < GeneralLinearStandardFamily.blockIndex F n B) :
    ∃ (i : Fin B.length) (c : Fin (B.size i - 1)),
      Q ≤ GeneralLinearStandardFamily.blockIndex F n
          ((BlockShape.cutEquiv n).symm (insert (blockShapeSingleCut B i c) B.cuts)) := by
  have hlt : Q.1 ⊂ (GeneralLinearStandardFamily.blockIndex F n B).1 := hQ
  obtain ⟨χ, hχP, hχQ⟩ := Set.exists_of_ssubset hlt
  change χ ∈ GroupScheme.GeneralLinear.blockSimpleRoots F B at hχP
  obtain ⟨a, ha, rfl⟩ := hχP
  have ha' : a ∉ B.cuts := (BlockShape.mem_uncuts_iff B a).mp ha
  obtain ⟨i, c, rfl⟩ := exists_blockShapeSingleCut_eq B _ ha'
  refine ⟨i, c, fun χ hχ => ?_⟩
  obtain ⟨b, hb, rfl⟩ := hlt.1 hχ
  refine ⟨b, ?_, rfl⟩
  rw [Finset.mem_coe, BlockShape.mem_uncuts_iff, BlockShape.cuts_cutEquiv_symm,
    Finset.mem_insert, not_or]
  exact ⟨fun h => hχQ (h ▸ hχ), (BlockShape.mem_uncuts_iff B b).mp hb⟩

omit [NumberField F] in
/-- The standard parabolic of a one-cut refinement of `B` is strictly contained in the standard
parabolic of `B`. -/
theorem blockIndex_singleCut_lt (i : Fin B.length) (c : Fin (B.size i - 1)) :
    GeneralLinearStandardFamily.blockIndex F n
        ((BlockShape.cutEquiv n).symm (insert (blockShapeSingleCut B i c) B.cuts)) <
      GeneralLinearStandardFamily.blockIndex F n B := by
  refine lt_of_le_of_ne (fun χ hχ => ?_) (fun h => ?_)
  · obtain ⟨b, hb, rfl⟩ := hχ
    refine ⟨b, ?_, rfl⟩
    rw [Finset.mem_coe, BlockShape.mem_uncuts_iff] at hb ⊢
    rw [BlockShape.cuts_cutEquiv_symm, Finset.mem_insert, not_or] at hb
    exact hb.2
  · have h' := congrArg Subtype.val h
    have hmem : GroupScheme.GeneralLinear.simpleRootCharacter F (blockShapeSingleCut B i c) ∈
        GroupScheme.GeneralLinear.blockSimpleRoots F B := by
      rw [GroupScheme.GeneralLinear.simpleRootCharacter_mem_blockSimpleRoots,
        BlockShape.mem_uncuts_iff]
      exact blockShapeSingleCut_notMem B i c
    change _ ∈ (GeneralLinearStandardFamily.blockIndex F n B).1 at hmem
    rw [← h'] at hmem
    change _ ∈ GroupScheme.GeneralLinear.blockSimpleRoots F _ at hmem
    rw [GroupScheme.GeneralLinear.simpleRootCharacter_mem_blockSimpleRoots,
      BlockShape.mem_uncuts_iff, BlockShape.cuts_cutEquiv_symm] at hmem
    exact hmem (Finset.mem_insert_self _ _)

end Combinatorics

section Slices

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n : ℕ}
  (B : BlockShape n) (S : ∀ i : Fin B.length, OperatorRealization F (B.size i))

local instance datumProofContinuousAddCommGroup (d : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F d) := Submodule.addCommGroup _

/-- Fixing all blocks but one, a finite linear combination of products of forms of the
realizations is, in the remaining block, a single form of the cuspidal space of that block. -/
theorem exists_cuspidal_update (hS : ∀ i, (S i).IsCuspidal) {Ψ : FullLevi F B → ℂ}
    (hΨ : Ψ ∈ coefficientValues F B S) (m : FullLevi F B) (i : Fin B.length) :
    ∃ f : ContinuousRationalFunctions F (B.size i),
      f ∈ (cuspidalSubrepresentation (K := F) (n := B.size i)).toSubmodule ∧
        ∀ y, Ψ (Function.update m i y) = ContinuousRationalFunctions.evaluate F (B.size i) f y := by
  induction hΨ using Submodule.span_induction with
  | mem Ψ h =>
    obtain ⟨v, rfl⟩ := h
    refine ⟨(∏ j ∈ Finset.univ.erase i, ContinuousRationalFunctions.evaluate F (B.size j)
        ((S j).toContinuous (v j)) (m j)) • (S i).toContinuous (v i), ?_, fun y => ?_⟩
    · exact Submodule.smul_mem _ _ ((S i).isCuspidal_iff.mp (hS i) (v i))
    · have key : blockCoefficient F B S v (Function.update m i y) =
          (∏ j ∈ Finset.univ.erase i, ContinuousRationalFunctions.evaluate F (B.size j)
            ((S j).toContinuous (v j)) (m j)) *
            ContinuousRationalFunctions.evaluate F (B.size i) ((S i).toContinuous (v i)) y := by
        unfold blockCoefficient
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        · rw [Function.update_self]
      rw [key]
      rfl
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ => rfl⟩
  | add Ψ₁ Ψ₂ _ _ h₁ h₂ =>
    obtain ⟨f₁, hf₁, e₁⟩ := h₁
    obtain ⟨f₂, hf₂, e₂⟩ := h₂
    exact ⟨f₁ + f₂, Submodule.add_mem _ hf₁ hf₂, fun y => by
      change Ψ₁ _ + Ψ₂ _ = _
      rw [e₁, e₂]
      rfl⟩
  | smul a Ψ _ h =>
    obtain ⟨f, hf, e⟩ := h
    exact ⟨a • f, Submodule.smul_mem _ a hf, fun y => by
      change a • Ψ _ = _
      rw [e]
      rfl⟩

omit [CompactSpace (AdeleQuotient F)] in
/-- A block unipotent matrix for two-block weights has determinant one, so the half modulus of
the block parabolic is trivial on the Levi element that it fills into one block. -/
theorem leviHalfCharacter_mulSingle_eq_one (i : Fin B.length) (c : Fin (B.size i - 1))
    (y : AdelicGL F (B.size i))
    (hy : y ∈ GroupScheme.GeneralLinear.blockUnipotentSubgroup (Adeles F) (oneCutWeight c)) :
    leviHalfCharacter F B (Pi.mulSingle i y : FullLevi F B) = 1 := by
  have hdet : (y : Matrix (Fin (B.size i)) (Fin (B.size i)) (Adeles F)).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun a _ => ?_
      rw [hy a a le_rfl, Matrix.one_apply_eq]
    · intro a b hba
      have hba' : b.val < a.val := hba
      rw [hy a b (by unfold oneCutWeight; split_ifs <;> omega), Matrix.one_apply_ne]
      exact fun h => (lt_irrefl _ (h ▸ hba'))
  have hnorm : ∀ j, determinantNorm F (B.size j) ((Pi.mulSingle i y : FullLevi F B) j) = 1 := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Pi.mulSingle_eq_same]
      have hy1 : AdelicGL.determinant F (B.size j) y = 1 := Units.ext hdet
      change IdeleAbsoluteValue.full F (AdelicGL.determinant F (B.size j) y) = 1
      rw [hy1, map_one]
    · rw [Pi.mulSingle_eq_of_ne hj, map_one]
  rw [leviHalfCharacter_eq_one, leviCharacter_apply]
  simp only [hnorm, one_pow, div_one, Finset.prod_const_one]

end Slices

section Periods

open GroupScheme.GeneralLinear AdelicSubgroupPoints

/-- The normalized fundamental-domain period is linear for constant factors. -/
theorem normalizedFundamentalDomainIntegral_const_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) (hΓ : IsDiscrete (Γ : Set G)) (a : ℂ)
    (φ : G → ℂ) :
    LeftCosetSpace.normalizedFundamentalDomainIntegral Γ hΓ (fun x => a * φ x) =
      a * LeftCosetSpace.normalizedFundamentalDomainIntegral Γ hΓ φ := by
  unfold LeftCosetSpace.normalizedFundamentalDomainIntegral
  rw [integral_const_mul]
  exact (mul_smul_comm _ _ _).symm

/-- The normalized fundamental-domain period of a constant is the constant, when the fundamental
domain has positive finite Haar measure. -/
theorem normalizedFundamentalDomainIntegral_const {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) (hΓ : IsDiscrete (Γ : Set G))
    (h0 : (Measure.haar : Measure G) (LeftCosetSpace.fundamentalDomain Γ hΓ) ≠ 0)
    (htop : (Measure.haar : Measure G) (LeftCosetSpace.fundamentalDomain Γ hΓ) ≠ ⊤) (a : ℂ) :
    LeftCosetSpace.normalizedFundamentalDomainIntegral Γ hΓ (fun _ => a) = a := by
  unfold LeftCosetSpace.normalizedFundamentalDomainIntegral
  rw [setIntegral_const, smul_smul, Measure.real, inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr
    ⟨h0, htop⟩), one_smul]

/-- The weights of the cut after position `c` of `GL_d` are the two-block weights of the block
sizes `(c + 1, d - (c + 1))`. -/
theorem oneCutWeight_eq_twoBlockWeight_val {d : ℕ} (c : Fin (d - 1)) :
    oneCutWeight c = twoBlockWeight (show (c.val + 1) + (d - (c.val + 1)) = d by omega) := by
  let h : (c.val + 1) + (d - (c.val + 1)) = d := by omega
  let e := finSumFinEquiv.trans (finCongr h)
  funext k
  obtain ⟨j | j, rfl⟩ := e.surjective k
  · rw [twoBlockWeight_inl]
    have hj : (e (Sum.inl j)).val = j.val := by
      simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        finSumFinEquiv_apply_left, Fin.val_castAdd]
    have hle : (e (Sum.inl j)).val ≤ c.val := by
      have := j.isLt
      omega
    simp only [oneCutWeight, hle, ite_true]
  · rw [twoBlockWeight_inr]
    have hj : (e (Sum.inr j)).val = (c.val + 1) + j.val := by
      simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        finSumFinEquiv_apply_right, Fin.val_natAdd]
    have hnle : ¬ (e (Sum.inr j)).val ≤ c.val := by omega
    simp only [oneCutWeight, hnle, ite_false]

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

local notation "RF" => CommRingCat.of F

local instance datumPeriodGLAffine (m : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin m) (CommRingCat.of F)

local instance datumPeriodGLSmooth (m : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin m) (CommRingCat.of F)

local instance datumPeriodBlockLocallyCompact (m : ℕ) (e : Fin m → ℤ) :
    LocallyCompactSpace (adelicPoints F (groupScheme (Fin m) RF) (blockUnipotent (Fin m) RF e)) :=
  (GeneralLinearBlockSemidirect.isClosed_adelicPoints_blockUnipotent F e).locallyCompactSpace

local instance datumPeriodContinuousAddCommGroup (d : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F d) := Submodule.addCommGroup _

/-- The constant term of `f` along the two-block parabolic `(c + 1, d - (c + 1))` of `GL_d` is the
normalized period over the one-cut radical of the group scheme `GL_d`. -/
theorem constantTerm_eq_oneCutBlockConstantTerm {d : ℕ} (c : Fin (d - 1))
    (f : ContinuousRationalFunctions F d) (x : AdelicGL F d) :
    constantTerm F d (show (c.val + 1) + (d - (c.val + 1)) = d by omega) f x =
      GroupSchemeFunctions.normalizedBlockConstantTerm F (oneCutWeight c)
        ((GroupSchemeFunctions.continuousGeneralLinearEquiv F d).symm f)
        ((GeneralLinearGroupPoints.adelicEquiv F d).symm x) := by
  rw [oneCutWeight_eq_twoBlockWeight_val c]
  let cf := GroupSchemeFunctions.continuousGeneralLinearEquiv F d
  let e := GeneralLinearGroupPoints.adelicHomeomorph F d
  have he := GroupSchemeFunctions.constantTerm_generalLinearBlock_intrinsic F
    (show (c.val + 1) + (d - (c.val + 1)) = d by omega) (cf.symm f) (e.symm x)
  rw [cf.apply_symm_apply, e.apply_symm_apply] at he
  exact he.symm

/-- For a cuspidal continuous rational-invariant function `f` on `GL_d(𝔸)`, the normalized
period of `t ↦ f(t x)` over the one-cut radical of the group scheme `GL_d` vanishes. -/
theorem oneCutPeriod_eq_zero {d : ℕ} (c : Fin (d - 1)) (f : ContinuousRationalFunctions F d)
    (hf : f ∈ (cuspidalSubrepresentation (K := F) (n := d)).toSubmodule) (x : AdelicGL F d) :
    LeftCosetSpace.normalizedFundamentalDomainIntegral
        (rationalSubgroup F (groupScheme (Fin d) RF) (blockUnipotent (Fin d) RF (oneCutWeight c)))
        (isDiscrete_rationalSubgroup F _ _)
        (fun t => ContinuousRationalFunctions.evaluate F d f
          (GeneralLinearGroupPoints.adelicEquiv F d t.val * x)) = 0 := by
  have hc := c.isLt
  calc _ = GroupSchemeFunctions.normalizedBlockConstantTerm F (oneCutWeight c)
        ((GroupSchemeFunctions.continuousGeneralLinearEquiv F d).symm f)
        ((GeneralLinearGroupPoints.adelicEquiv F d).symm x) := by
        rw [GroupSchemeFunctions.normalizedBlockConstantTerm_eq_domain]
        congr 1
        funext t
        change _ = f.val.val (GeneralLinearGroupPoints.adelicEquiv F d
          (t.val * (GeneralLinearGroupPoints.adelicEquiv F d).symm x))
        rw [map_mul, MulEquiv.apply_symm_apply]
        rfl
    _ = constantTerm F d (show (c.val + 1) + (d - (c.val + 1)) = d by omega) f x :=
        (constantTerm_eq_oneCutBlockConstantTerm F c f x).symm
    _ = 0 := hf (c.val + 1) (d - (c.val + 1)) _ (by omega) (by omega) x

variable {n : ℕ} (B : BlockShape n) (S : ∀ i : Fin B.length, OperatorRealization F (B.size i))

omit [CompactSpace (AdeleQuotient F)] in
/-- Multiplying a Levi element on the left by an element of one block changes only that block. -/
theorem mulSingle_mul_eq_update (i : Fin B.length) (y : AdelicGL F (B.size i))
    (m : FullLevi F B) :
    (Pi.mulSingle i y : FullLevi F B) * m = Function.update m i (y * m i) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Pi.mul_apply, Pi.mulSingle_eq_same, Function.update_self]
  · simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne hj, one_mul, Function.update_of_ne hj]

/-- **The single-block period of a realized section.** For cuspidal realizations `S`, a realized
scalar section `f` of the block shape `B` and a position `c` inside the block `i`, the normalized
period of `d ↦ f(ι(d) g)` over the one-cut radical `U` of `GL_{B.size i}` vanishes, where `ι` embeds
`U` into the Levi part of the refined radical (`singleCutLeviAdelicEquiv`). -/
theorem singleCutLeviPeriod_eq_zero (hS : ∀ i, (S i).IsCuspidal) (f : RealizedSections F B S)
    (i : Fin B.length) (c : Fin (B.size i - 1)) (g : AdelicGroupPoints F (groupScheme (Fin n) RF)) :
    LeftCosetSpace.normalizedFundamentalDomainIntegral
        (rationalSubgroup F (groupScheme (Fin (B.size i)) RF)
          (blockUnipotent (Fin (B.size i)) RF (oneCutWeight c)))
        (isDiscrete_rationalSubgroup F _ _)
        (fun t => f.val (GeneralLinearGroupPoints.adelicHomeomorph F n
          ((singleCutLeviAdelicEquiv B F i c t).val * g))) = 0 := by
  obtain ⟨p, k, hpk⟩ := exists_parabolic_mul_standardCompact F B
    (GeneralLinearGroupPoints.adelicHomeomorph F n g)
  obtain ⟨f', hf'c, hf'⟩ := exists_cuspidal_update F B S hS (f.property.2 k)
    (B.leviProjection (Adeles F) p) i
  have hpt : ∀ t : adelicPoints F (groupScheme (Fin (B.size i)) RF)
      (blockUnipotent (Fin (B.size i)) RF (oneCutWeight c)),
      f.val (GeneralLinearGroupPoints.adelicHomeomorph F n
          ((singleCutLeviAdelicEquiv B F i c t).val * g)) =
        (parabolicHalfCharacter F B p : ℂ) *
          ContinuousRationalFunctions.evaluate F (B.size i) f'
            (GeneralLinearGroupPoints.adelicEquiv F (B.size i) t.val *
              B.leviProjection (Adeles F) p i) := by
    intro t
    have hy : GeneralLinearGroupPoints.adelicEquiv F (B.size i) t.val ∈
        blockUnipotentSubgroup (Adeles F) (oneCutWeight c) :=
      (mem_ofMatrixSubgroups_affinePoints_iff
        (H := fun A => blockUnipotentSubgroup A (oneCutWeight c))
        (hH := fun f _ hg => map_mem_blockUnipotentSubgroup _ f.hom hg) RF
        (CommAlgCat.of F (AdeleRing (𝓞 F) F)) t.val).mp t.property
    set y := GeneralLinearGroupPoints.adelicEquiv F (B.size i) t.val
    have h1 : GeneralLinearGroupPoints.adelicHomeomorph F n (singleCutLeviAdelicEquiv B F i c t).val =
        B.leviEmbedding (Adeles F) (Pi.mulSingle i y) :=
      singleCutLeviAdelicEquiv_val B F i c t
    rw [map_mul, h1, hpk, ← mul_assoc]
    have h2 : B.leviEmbedding (Adeles F) (Pi.mulSingle i y) * p.val =
        (B.leviInParabolic (Adeles F) (Pi.mulSingle i y) * p).val := by
      rw [Subgroup.coe_mul, B.leviInParabolic_val]
    rw [h2, scalarSection_apply_mul, map_mul, parabolicHalfCharacter_section,
      leviHalfCharacter_mulSingle_eq_one F B i c y hy, one_mul, map_mul, B.leviProjection_section,
      mulSingle_mul_eq_update, hf']
  rw [show (fun t : adelicPoints F (groupScheme (Fin (B.size i)) RF)
      (blockUnipotent (Fin (B.size i)) RF (oneCutWeight c)) =>
      f.val (GeneralLinearGroupPoints.adelicHomeomorph F n
        ((singleCutLeviAdelicEquiv B F i c t).val * g))) = _ from funext hpt,
    normalizedFundamentalDomainIntegral_const_mul,
    oneCutPeriod_eq_zero F c f' hf'c, mul_zero]

local instance datumPeriodBlockClosed (m : ℕ) (e : Fin m → ℤ) :
    IsClosed (adelicPoints F (groupScheme (Fin m) RF) (blockUnipotent (Fin m) RF e) :
      Set (AdelicGroupPoints F (groupScheme (Fin m) RF))) :=
  GeneralLinearBlockSemidirect.isClosed_adelicPoints_blockUnipotent F e

local instance datumPeriodLeviLocallyCompact (e w : Fin n → ℤ) :
    LocallyCompactSpace (adelicPoints F (groupScheme (Fin n) RF) (leviUnipotent (Fin n) RF e w)) :=
  (GeneralLinearBlockSemidirect.isClosed_adelicPoints_leviUnipotent F e w).locallyCompactSpace

omit [CompactSpace (AdeleQuotient F)] in
/-- **Refined period through the single-block period.** Let `e` be the weights of the refinement
of `B` by the cut `c` inside the block `i`, and `w` those of `B`. For a continuous function on
`GL_n(𝔸)` that is left invariant under the rational points of the refined radical `N_e` and under
the adelic points of the radical `N_w` of `B`, the normalized period over `N_e` of `x ↦ f₀(x g)`
vanishes as soon as all single-block periods of its left translates vanish. -/
theorem refinedPeriod_eq_zero (i : Fin B.length) (c : Fin (B.size i - 1))
    (f₀ : AdelicGroupPoints F (groupScheme (Fin n) RF) → ℂ) (hc : Continuous f₀)
    (hΓ : ∀ x ∈ rationalSubgroup F (groupScheme (Fin n) RF) (blockUnipotent (Fin n) RF
        (standardBlockWeight (insert (blockShapeSingleCut B i c) B.cuts))),
      ∀ y, f₀ (x.val * y) = f₀ y)
    (hU : ∀ x : adelicPoints F (groupScheme (Fin n) RF)
        (blockUnipotent (Fin n) RF (standardBlockWeight B.cuts)), ∀ y, f₀ (x.val * y) = f₀ y)
    (hL : ∀ g, LeftCosetSpace.normalizedFundamentalDomainIntegral
        (rationalSubgroup F (groupScheme (Fin (B.size i)) RF)
          (blockUnipotent (Fin (B.size i)) RF (oneCutWeight c)))
        (isDiscrete_rationalSubgroup F _ _)
        (fun t => f₀ ((singleCutLeviAdelicEquiv B F i c t).val * g)) = 0)
    (g : AdelicGroupPoints F (groupScheme (Fin n) RF)) :
    LeftCosetSpace.normalizedFundamentalDomainIntegral
        (rationalSubgroup F (groupScheme (Fin n) RF) (blockUnipotent (Fin n) RF
          (standardBlockWeight (insert (blockShapeSingleCut B i c) B.cuts))))
        (isDiscrete_rationalSubgroup F _ _) (fun x => f₀ (x.val * g)) = 0 := by
  set e := standardBlockWeight (insert (blockShapeSingleCut B i c) B.cuts)
  set w := standardBlockWeight B.cuts
  have hw : ∀ a b, e a ≤ e b → w a ≤ w b :=
    standardBlockWeight_refines (cuts_ssubset_insert_blockShapeSingleCut B i c).subset
  have := GroupSchemeFunctions.blockUnipotentRationalQuotientCompactSpace F e
  have := GroupSchemeFunctions.blockUnipotentRationalQuotientCompactSpace F w
  have := GeneralLinearBlockSemidirect.leviRationalQuotientCompactSpace F hw
  have := GroupSchemeFunctions.blockUnipotentRationalQuotientCompactSpace F (oneCutWeight c)
  have h := LeftCosetSpace.Semidirect.normalizedFundamentalDomainIntegral_eq_iterated
    (GeneralLinearBlockSemidirect.normalInclusion F hw)
    (GeneralLinearBlockSemidirect.leviInclusion F e w)
    (GeneralLinearBlockSemidirect.leviProjection F hw)
    (GeneralLinearBlockSemidirect.leviProjection_leviInclusion F hw)
    (GeneralLinearBlockSemidirect.exists_normalInclusion_eq F hw)
    (GeneralLinearBlockSemidirect.leviProjection_normalInclusion F hw)
    (GeneralLinearBlockSemidirect.isEmbedding_normalInclusion F hw)
    (GeneralLinearBlockSemidirect.continuous_leviInclusion F)
    (GeneralLinearBlockSemidirect.continuous_leviProjection F hw)
    (rationalSubgroup F (groupScheme (Fin n) RF) (blockUnipotent (Fin n) RF e))
    (isDiscrete_rationalSubgroup F _ _)
    (rationalSubgroup F (groupScheme (Fin n) RF) (leviUnipotent (Fin n) RF e w))
    (isDiscrete_rationalSubgroup F _ _)
    (GeneralLinearBlockSemidirect.leviInclusion_mem_rationalSubgroup F)
    (GeneralLinearBlockSemidirect.leviProjection_mem_rationalSubgroup F hw)
    (rationalSubgroup F (groupScheme (Fin n) RF) (blockUnipotent (Fin n) RF w))
    (isDiscrete_rationalSubgroup F _ _)
    (GeneralLinearBlockSemidirect.normalInclusion_mem_rationalSubgroup_iff F hw)
    (fun x => f₀ (x.val * g)) (hc.comp (continuous_subtype_val.mul continuous_const))
    (fun r hr x => by
      change f₀ ((r.val * x.val) * g) = _
      rw [mul_assoc]
      exact hΓ r hr _)
  rw [h]
  have hinner : ∀ m : adelicPoints F (groupScheme (Fin n) RF) (leviUnipotent (Fin n) RF e w),
      LeftCosetSpace.normalizedFundamentalDomainIntegral
        (rationalSubgroup F (groupScheme (Fin n) RF) (blockUnipotent (Fin n) RF w))
        (isDiscrete_rationalSubgroup F _ _)
        (fun y => f₀ ((GeneralLinearBlockSemidirect.normalInclusion F hw y *
          GeneralLinearBlockSemidirect.leviInclusion F e w m).val * g)) = f₀ (m.val * g) := by
    intro m
    have hfun : (fun y : adelicPoints F (groupScheme (Fin n) RF) (blockUnipotent (Fin n) RF w) =>
        f₀ ((GeneralLinearBlockSemidirect.normalInclusion F hw y *
          GeneralLinearBlockSemidirect.leviInclusion F e w m).val * g)) =
        fun _ => f₀ (m.val * g) := by
      funext y
      change f₀ ((y.val * m.val) * g) = _
      rw [mul_assoc]
      exact hU y _
    rw [hfun]
    exact normalizedFundamentalDomainIntegral_const _ _
      (EisensteinConstantTerm.haar_fundamentalDomain_ne_zero _)
      (EisensteinConstantTerm.haar_fundamentalDomain_ne_top _) _
  rw [show (fun m : adelicPoints F (groupScheme (Fin n) RF) (leviUnipotent (Fin n) RF e w) =>
      LeftCosetSpace.normalizedFundamentalDomainIntegral
        (rationalSubgroup F (groupScheme (Fin n) RF) (blockUnipotent (Fin n) RF w))
        (isDiscrete_rationalSubgroup F _ _)
        (fun y => f₀ ((GeneralLinearBlockSemidirect.normalInclusion F hw y *
          GeneralLinearBlockSemidirect.leviInclusion F e w m).val * g))) =
      fun m => f₀ (m.val * g) from funext hinner]
  rw [LeftCosetSpace.normalizedFundamentalDomainIntegral_eq_comp_equiv
    (singleCutLeviAdelicEquiv B F i c)
    (rationalSubgroup F (groupScheme (Fin (B.size i)) RF)
      (blockUnipotent (Fin (B.size i)) RF (oneCutWeight c)))
    (rationalSubgroup F (groupScheme (Fin n) RF) (leviUnipotent (Fin n) RF e w))
    (isDiscrete_rationalSubgroup F _ _) (isDiscrete_rationalSubgroup F _ _)
    (singleCutLeviAdelicEquiv_mem_rationalSubgroup_iff B F i c) (fun m => f₀ (m.val * g))
    (fun δ hδ x => by
      change f₀ ((δ.val * x.val) * g) = _
      rw [mul_assoc]
      exact hΓ (GeneralLinearBlockSemidirect.leviInclusion F e w δ)
        (GeneralLinearBlockSemidirect.leviInclusion_mem_rationalSubgroup F δ hδ) _)]
  exact hL g

end Periods

section Bridge

open AdelicSubgroupPoints AdelicGroupPoints GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine H.X.left]

/-- The normalized constant term along a closed subgroup, for a continuous function invariant
under its rational points, is the normalized period on the chosen rational fundamental domain;
the subgroup is given by any subgroup functor equal to the range of the inclusion. -/
theorem subgroupConstantTerm_eq_normalizedFundamentalDomainIntegral (j : H ⟶ G)
    [IsClosedImmersion j.hom.hom.left] (V : SubgroupFunctor G) (hV : SubgroupFunctor.range j = V)
    [IsClosed (adelicPoints F G V : Set (AdelicGroupPoints F G))]
    {f : AdelicGroupPoints F G → ℂ} (hc : Continuous f)
    (hInv : IsLeftInvariantUnder F G (rationalImage F j) f) (g : AdelicGroupPoints F G) :
    subgroupConstantTerm F j f g =
      LeftCosetSpace.normalizedFundamentalDomainIntegral (rationalSubgroup F G V)
        (isDiscrete_rationalSubgroup F G V) (fun x => f (x.val * g)) := by
  subst hV
  have : BorelSpace (RationalQuotient F G (SubgroupFunctor.range j)) :=
    rationalQuotientBorelSpace F G _
  have hf : ∀ q : rationalPoints F G (SubgroupFunctor.range j), ∀ x : AdelicGroupPoints F G,
      f (AdelicGroupPoints.rational F G q.val * x) = f x := fun q x =>
    hInv _ ((AdelicGroupPoints.mem_rationalSubgroup_range_iff j
      (AdelicSubgroupPoints.rational F G _ q)).mp ⟨q, rfl⟩) x
  unfold subgroupConstantTerm
  rw [show (fun x : RationalQuotient F G (SubgroupFunctor.range j) =>
      f (((Quotient.out x : adelicPoints F G (SubgroupFunctor.range j)) :
        AdelicGroupPoints F G) * g)) = invariantIntegrand _ f hf g from
      funext fun x => (invariantIntegrand_out _ f hf g x).symm]
  rw [normalizedRationalQuotientHaarMeasure, integral_smul_measure,
    AdelicSubgroupPoints.rationalQuotientHaarMeasure, LeftCosetSpace.haarQuotientMeasure, LeftCosetSpace.discreteQuotientMeasure,
    LeftCosetSpace.integral_quotientMeasure _ _ _ _
      (continuous_invariantIntegrand _ hc hf g).aestronglyMeasurable]
  unfold LeftCosetSpace.normalizedFundamentalDomainIntegral quotientMassNormalizer
  rw [AdelicSubgroupPoints.rationalQuotientHaarMeasure, LeftCosetSpace.haarQuotientMeasure,
    LeftCosetSpace.discreteQuotientMeasure, LeftCosetSpace.quotientMeasure_univ, ENNReal.toReal_inv]
  rfl

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine H.X.left] in
/-- Invariance under the rational image of `j` gives invariance under the rational points of any
subgroup functor equal to the range of `j`. -/
theorem invariant_rationalSubgroup_of_range_eq (j : H ⟶ G) {V : SubgroupFunctor G}
    (hV : SubgroupFunctor.range j = V) {f : AdelicGroupPoints F G → ℂ}
    (hInv : IsLeftInvariantUnder F G (rationalImage F j) f) :
    ∀ x ∈ rationalSubgroup F G V, ∀ y, f (x.val * y) = f y := by
  subst hV
  exact fun x hx y => hInv _ ((AdelicGroupPoints.mem_rationalSubgroup_range_iff j x).mp hx) y

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine H.X.left] in
/-- Invariance under `U(𝔸) M(F)` gives invariance under the adelic points of any subgroup functor
equal to the range of the radical `U`. -/
theorem invariant_adelicPoints_of_range_eq {P M : GroupScheme (Spec (CommRingCat.of F))}
    (p : P ⟶ G) (iU : H ⟶ P) (l : M ⟶ P) {V : SubgroupFunctor G}
    (hV : SubgroupFunctor.range (iU ≫ p) = V) {f : AdelicGroupPoints F G → ℂ}
    (hInv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l) f) :
    ∀ x : adelicPoints F G V, ∀ y, f (x.val * y) = f y := by
  subst hV
  exact fun x y => hInv _ ((le_sup_left : parabolicUnipotentImage F p iU ≤ _) x.2) y

end Bridge

section Main

open GroupScheme.GeneralLinear AdelicGroupPoints GroupSchemeFunctions AdelicBlockEisensteinGeometry

private local instance datumMainGLAffine (F : Type) [Field F] (m : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin m) (CommRingCat.of F)

private local instance datumMainGLFiniteType (F : Type) [Field F] (m : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin m))
  inferInstance

private local instance datumMainBlockClosed (F : Type) [Field F] [NumberField F] (m : ℕ)
    (e : Fin m → ℤ) :
    IsClosed (AdelicSubgroupPoints.adelicPoints F (groupScheme (Fin m) (CommRingCat.of F))
      (blockUnipotent (Fin m) (CommRingCat.of F) e) :
      Set (AdelicGroupPoints F (groupScheme (Fin m) (CommRingCat.of F)))) :=
  GeneralLinearBlockSemidirect.isClosed_adelicPoints_blockUnipotent F e

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)
  (S : ∀ i : Fin B.length, OperatorRealization F (B.size i))

/-- A realized scalar section of a block shape `B`, read on the points of the group scheme
`GL_n`, is left invariant under `U_P(𝔸) M_P(F)` for the standard parabolic `P` of `B` in the
standard parabolic family of `GL_n`. -/
theorem realizedSection_isLeftInvariantUnder_family (f : RealizedSections F B S) :
    IsLeftInvariantUnder F _ (parabolicQuotientSubgroup F
      ((GeneralLinearStandardFamily.family F n).p (GeneralLinearStandardFamily.blockIndex F n B))
      ((GeneralLinearStandardFamily.family F n).iU (GeneralLinearStandardFamily.blockIndex F n B))
      ((GeneralLinearStandardFamily.family F n).l (GeneralLinearStandardFamily.blockIndex F n B)))
      (f.val ∘ GeneralLinearGroupPoints.adelicHomeomorph F n) := by
  have hUrange : SubgroupFunctor.range (blockUnipotentInclusion F B ≫
      blockParabolicHom (Fin n) (CommRingCat.of F) (blockShapeWeight B)) =
      SubgroupFunctor.range ((GeneralLinearStandardFamily.family F n).iU
          (GeneralLinearStandardFamily.blockIndex F n B) ≫
        (GeneralLinearStandardFamily.family F n).p
          (GeneralLinearStandardFamily.blockIndex F n B)) := by
    rw [GeneralLinearStandardFamily.range_iU_comp_p_blockIndex, blockUnipotentInclusion_comp,
      (isRepresentedBy_blockUnipotent (n := Fin n) (R := CommRingCat.of F)
        (e := blockShapeWeight B)).2, blockUnipotent_blockShapeWeight]
  have hMrange : SubgroupFunctor.range (blockLeviInclusion F B ≫
      blockParabolicHom (Fin n) (CommRingCat.of F) (blockShapeWeight B)) =
      SubgroupFunctor.range ((GeneralLinearStandardFamily.family F n).l
          (GeneralLinearStandardFamily.blockIndex F n B) ≫
        (GeneralLinearStandardFamily.family F n).p
          (GeneralLinearStandardFamily.blockIndex F n B)) := by
    rw [GeneralLinearStandardFamily.range_l_comp_p_blockIndex, blockLeviInclusion_comp,
      (isRepresentedBy_blockLevi (n := Fin n) (R := CommRingCat.of F)
        (e := blockShapeWeight B)).2, blockLevi_blockShapeWeight]
  rw [← parabolicQuotientSubgroup_eq_of_range_eq hUrange hMrange]
  exact realizedSection_isLeftInvariantUnder_parabolic F B S f

/-- **Vanishing along a one-cut refinement.** For cuspidal realizations `S` and a continuous
realized scalar section `f` of `B`, the constant term of `f` (read on the points of the group
scheme `GL_n`) along the standard parabolic of the refinement of `B` by one cut inside one block
vanishes. -/
theorem constantTerm_singleCut_eq_zero [CompactSpace (AdeleQuotient F)]
    (hS : ∀ i, (S i).IsCuspidal) (f : RealizedSections F B S)
    (hc : Continuous (f.val ∘ GeneralLinearGroupPoints.adelicHomeomorph F n))
    (i : Fin B.length) (c : Fin (B.size i - 1)) :
    (GeneralLinearStandardFamily.family F n).constantTerm
      (GeneralLinearStandardFamily.blockIndex F n
        ((BlockShape.cutEquiv n).symm (insert (blockShapeSingleCut B i c) B.cuts)))
      (f.val ∘ GeneralLinearGroupPoints.adelicHomeomorph F n) = 0 := by
  have hQ'range : SubgroupFunctor.range ((GeneralLinearStandardFamily.family F n).iU
        (GeneralLinearStandardFamily.blockIndex F n
          ((BlockShape.cutEquiv n).symm (insert (blockShapeSingleCut B i c) B.cuts))) ≫
      (GeneralLinearStandardFamily.family F n).p
        (GeneralLinearStandardFamily.blockIndex F n
          ((BlockShape.cutEquiv n).symm (insert (blockShapeSingleCut B i c) B.cuts)))) =
      blockUnipotent (Fin n) (CommRingCat.of F)
        (standardBlockWeight (insert (blockShapeSingleCut B i c) B.cuts)) := by
    rw [GeneralLinearStandardFamily.range_iU_comp_p_blockIndex, ← blockUnipotent_blockShapeWeight,
      ← standardBlockWeight_eq_blockShapeWeight, BlockShape.cuts_cutEquiv_symm]
  have hPrange : SubgroupFunctor.range ((GeneralLinearStandardFamily.family F n).iU
        (GeneralLinearStandardFamily.blockIndex F n B) ≫
      (GeneralLinearStandardFamily.family F n).p (GeneralLinearStandardFamily.blockIndex F n B)) =
      blockUnipotent (Fin n) (CommRingCat.of F) (standardBlockWeight B.cuts) := by
    rw [GeneralLinearStandardFamily.range_iU_comp_p_blockIndex, ← blockUnipotent_blockShapeWeight,
      ← standardBlockWeight_eq_blockShapeWeight]
  have hInvP := realizedSection_isLeftInvariantUnder_family B S f
  have hQ'P := (blockIndex_singleCut_lt B F i c).le
  have hInvQ' := fun x (hx : x ∈ rationalImage F
      ((GeneralLinearStandardFamily.family F n).iU
        (GeneralLinearStandardFamily.blockIndex F n
          ((BlockShape.cutEquiv n).symm (insert (blockShapeSingleCut B i c) B.cuts))) ≫
      (GeneralLinearStandardFamily.family F n).p
        (GeneralLinearStandardFamily.blockIndex F n
          ((BlockShape.cutEquiv n).symm (insert (blockShapeSingleCut B i c) B.cuts))))) =>
    hInvP x ((GeneralLinearStandardFamily.family F n).rationalImage_radical_le_parabolicQuotientSubgroup
      hQ'P hx)
  funext g
  change subgroupConstantTerm F _ _ g = 0
  rw [subgroupConstantTerm_eq_normalizedFundamentalDomainIntegral _ _ hQ'range hc hInvQ' g]
  exact refinedPeriod_eq_zero F B i c _ hc
    (invariant_rationalSubgroup_of_range_eq _ hQ'range hInvQ')
    (invariant_adelicPoints_of_range_eq _ _ _ hPrange hInvP)
    (fun g => singleCutLeviPeriod_eq_zero F B S hS f i c g) g

/-- **Cuspidality along the parabolic.** A section of a cuspidal datum of `GL_n`, read on the
points of the group scheme `GL_n`, has vanishing constant terms along every standard parabolic
strictly contained in the standard parabolic of the block shape of the datum. -/
theorem IsCuspidalDatumSection.isCuspidalAlong [CompactSpace (AdeleQuotient F)] {k : ℕ}
    {d : Fin k → ℕ} {hd : ∑ j, (d j + 1) = n} {S : ∀ j, CuspidalOperatorRealization F (d j)}
    {φ : AdelicGL F n → ℂ} (hφ : IsCuspidalDatumSection d hd S φ) :
    (GeneralLinearStandardFamily.family F n).IsCuspidalAlong
      (GeneralLinearStandardFamily.blockIndex F n (cuspidalDatumShape d hd))
      (φ ∘ GeneralLinearGroupPoints.adelicHomeomorph F n) := by
  have hc : Continuous (φ ∘ GeneralLinearGroupPoints.adelicHomeomorph F n) :=
    (continuous_smoothBlockSection F (cuspidalDatumShape d hd) (datumRealizations d hd S)
      hφ.smoothSection).comp (GeneralLinearGroupPoints.adelicHomeomorph F n).continuous
  intro Q hQ
  obtain ⟨i, c, hQQ'⟩ := exists_singleCut_blockIndex (cuspidalDatumShape d hd) F hQ
  have hQ'P := (blockIndex_singleCut_lt (cuspidalDatumShape d hd) F i c).le
  rw [← (GeneralLinearStandardFamily.family F n).constantTerm_constantTerm_of_parabolicQuotient
    hQQ' hQ'P hc (realizedSection_isLeftInvariantUnder_family (cuspidalDatumShape d hd)
      (datumRealizations d hd S) ⟨φ, hφ.mem_realizedSections⟩),
    constantTerm_singleCut_eq_zero (cuspidalDatumShape d hd) (datumRealizations d hd S)
      (fun j => (S j).cuspidal) ⟨φ, hφ.mem_realizedSections⟩ hc i c]
  funext g
  simp only [StandardParabolicFamily.constantTerm, subgroupConstantTerm, Pi.zero_apply,
    integral_zero]

/-- **Sections of a cuspidal datum of `GL_n` are cuspidal along their parabolic.** -/
theorem generalLinearCuspidalDatumSectionCuspidal :
    GeneralLinearCuspidalDatumSectionCuspidalStatement :=
  fun _ _ _ _ _ _ _ _ _ _ hφ => hφ.isCuspidalAlong

end Main

end Langlands.Automorphic.DiscreteHeckeIsolation
