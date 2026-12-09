import Langlands.Covering.KazhdanPatterson.KPRefinedJacquetQuotientLengths
import Langlands.Covering.KazhdanPatterson.KPSegmentProductUniformJacquet
import Langlands.Covering.KazhdanPatterson.KPProductSocleTransfer
import Langlands.Covering.KazhdanPatterson.KPUniformJacquetLengthTwo
import Langlands.Covering.KazhdanPatterson.KPShapeLeviTransport

/-! # The uniform Jacquet module of a pair of segment socles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open Classification (IsIrreducibleSocle IsIrreducibleHead)
open Classification.SegmentSocleJacquetReduction

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

namespace KPMultisegmentOrdering

/-- The ordering with the two indicated segment occurrences. -/
def ofPair {r : ℕ} (A B : Seg) (h : A.val.degree + B.val.degree = r) :
    KPMultisegmentOrdering.{u, u} hn hA K H c D ε r where
  length := 2
  segments := ![A, B]
  degree_sum := by simpa [Fin.sum_univ_two] using h

theorem ofPair_shape {r : ℕ} (A B : Seg) (h : A.val.degree + B.val.degree = r) :
    (ofPair A B h).shape =
      BlockShape.ofPair A.val.degree B.val.degree A.val.degree_pos B.val.degree_pos h := by
  refine BlockShape.ext_of_size (B₁ := (ofPair A B h).shape)
    (B₂ := BlockShape.ofPair A.val.degree B.val.degree A.val.degree_pos B.val.degree_pos h) rfl ?_
  intro i
  change Fin 2 at i
  fin_cases i <;> rfl

private theorem pair_rank {A B : Seg} {r q : ℕ} (h : A.val.degree + B.val.degree = r)
    (hAq : A.val.rank = q) (hBq : B.val.rank = q) (i : Fin (ofPair A B h).length) :
    ((ofPair A B h).segments i).val.rank = q := by
  change Fin 2 at i
  fin_cases i
  · exact hAq
  · exact hBq

private theorem family_heq_of_apply {r : ℕ} {C E : BlockShape r} (h : C = E)
    {π : ∀ i : Fin C.length, 𝓡 (C.size i)} {π' : ∀ i : Fin E.length, 𝓡 (E.size i)}
    (hπ : ∀ i, HEq (π i) (π' (Fin.cast (congrArg BlockShape.length h) i))) :
    HEq π π' := by
  subst h
  exact heq_of_eq (funext fun i => eq_of_heq (hπ i))

set_option maxHeartbeats 1300000 in
/-- The two-factor product of segment socles realizes the corresponding ordering. -/
theorem ofPair_isSocleProduct {A B : Seg} {r : ℕ} {h : A.val.degree + B.val.degree = r}
    {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree}
    {ωA : Subgroup.center (𝒢 A.val.degree).Extension →* ℂˣ}
    {ωB : Subgroup.center (𝒢 B.val.degree).Extension →* ℂˣ}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P : 𝓡 r}
    (hZA : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA)
    (hZB : IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB)
    (hP : IsKPPairProduct (hn := hn) (hA := hA) A.val.degree_pos B.val.degree_pos h ZA ZB ω P) :
    (ofPair A B h).IsSocleProduct ω P := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let d := ofPair A B h
  let π := blockPairFamily (T := fun t => 𝓡 t) A.val.degree_pos B.val.degree_pos h ZA ZB
  let π' : ∀ i : Fin d.shape.length, 𝓡 (d.shape.size i) :=
    Fin.cons ZA (Fin.cons ZB finZeroElim)
  have heπ : HEq π π' := by
    apply family_heq_of_apply (ofPair_shape A B h).symm
    intro i
    change Fin 2 at i
    fin_cases i <;> rfl
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP.of_shape_eq (ofPair_shape A B h).symm Nat.zero_lt_two heπ
  refine Or.inl ⟨Nat.zero_lt_two, π', ?_, m, τ, hτ, ⟨e.symm⟩⟩
  intro i
  change Fin 2 at i
  fin_cases i
  · exact ⟨ωA, hZA⟩
  · exact ⟨ωB, hZB⟩

end KPMultisegmentOrdering

set_option maxHeartbeats 1300000 in
/-- The Jacquet module of a segment socle on the uniform shape of its rank has length one. -/
theorem IsKPSegmentSocle.kpJacquetLength_eq_one (hcalc : KPProductCalculus hn hA K H c D ε)
    {A : Seg} {C : BlockShape A.val.degree} (hC : ∀ i, C.size i = A.val.rank)
    {ZA : 𝓡 A.val.degree} {ωA : Subgroup.center (𝒢 A.val.degree).Extension →* ℂˣ}
    (hZA : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA) :
    kpJacquetLength (𝒢 A.val.degree) (D A.val.degree) hn ε C ZA = 1 := by
  let _ : TopologicalSpace (𝒢 A.val.degree).Extension := (D A.val.degree).topology
  have hshape : C = A.val.shape :=
    blockShape_eq_of_size_eq A.val.rank_pos C A.val.shape hC
      (fun _ => rfl)
  subst C
  let m := fun k hk S => (hcalc.mapData k hk S).choose
  exact repLength_eq_one_iff.mpr (KPCuspidalSegment.isGenuineMetaplecticTensorProduct_socleJacquet
    hcalc.skew hcalc.radical hcalc.torus m A ωA ZA hZA (m _ A.val.degree_pos A.val.shape)).1

set_option maxHeartbeats 1300000 in
/-- For a pair of segment socles, a refinement into the common base rank gives a
binomial Jacquet length, regardless of the choice of shape with that rank. -/
theorem IsKPPairProduct.kpJacquetLength_eq_choose
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hLength : KPMetaplecticTensorJacquetLengthFor hn hA K H c D ε)
    {A B : Seg} {r q : ℕ} (hq : 0 < q) (hAq : A.val.rank = q) (hBq : B.val.rank = q)
    {h : A.val.degree + B.val.degree = r} {C : BlockShape r} (hC : ∀ i, C.size i = q)
    {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree}
    {ωA : Subgroup.center (𝒢 A.val.degree).Extension →* ℂˣ}
    {ωB : Subgroup.center (𝒢 B.val.degree).Extension →* ℂˣ}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P : 𝓡 r}
    (hZA : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA)
    (hZB : IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB)
    (hP : IsKPPairProduct (hn := hn) (hA := hA) A.val.degree_pos B.val.degree_pos h ZA ZB ω P) :
    kpJacquetLength (𝒢 r) (D r) hn ε C P =
      ((A.val.length + B.val.length).choose A.val.length : ℕ∞) := by
  have h₀ : A.val.degree = A.val.length * q := by rw [KPSegment.degree, hAq]
  have h₁ : B.val.degree = B.val.length * q := by rw [KPSegment.degree, hBq]
  have hdeg : r = (A.val.length + B.val.length) * q := by rw [← h, h₀, h₁, Nat.add_mul]
  subst hdeg
  have hU := eq_uniform_of_size_eq hq C hC
  subst C
  let d := KPMultisegmentOrdering.ofPair A B h
  have hr := Nat.mul_pos (Nat.add_pos_left A.val.length_pos B.val.length) hq
  let m := fun k hk S => (hcalc.mapData k hk S).choose
  have hm : ∀ k (hk : 0 < k) S g, (m k hk S).cochain g = 1 :=
    fun k hk S => (hcalc.mapData k hk S).choose_spec
  exact KPMultisegmentOrdering.repLength_uniformJacquet_of_two_socles hLength hcalc.skew hcalc.radical
    hcalc.torus m hm hr hq d (KPMultisegmentOrdering.pair_rank h hAq hBq) rfl h₀ h₁
    (KPMultisegmentOrdering.ofPair_isSocleProduct hZA hZB hP)

set_option maxHeartbeats 1400000 in
/-- If the uniform Jacquet lengths of an irreducible socle and head account for
the uniform Jacquet length of a product of two segment socles, the product has
length two provided the head has smaller uniform Jacquet length. -/
theorem IsKPPairProduct.repLength_eq_two_of_uniformJacquet_bound
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {A B : Seg} {r q : ℕ} (hq : 0 < q) (hAq : A.val.rank = q) (hBq : B.val.rank = q)
    {h : A.val.degree + B.val.degree = r} {C : BlockShape r} (hC : ∀ i, C.size i = q)
    {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree}
    {ωA : Subgroup.center (𝒢 A.val.degree).Extension →* ℂˣ}
    {ωB : Subgroup.center (𝒢 B.val.degree).Extension →* ℂˣ}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P S W : 𝓡 r}
    (hZA : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA)
    (hZB : IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB)
    (hP : IsKPPairProduct (hn := hn) (hA := hA) A.val.degree_pos B.val.degree_pos h ZA ZB ω P)
    (hS : letI := (D r).topology; IsIrreducibleSocle P.obj.representation S.obj.representation)
    (hW : letI := (D r).topology; IsIrreducibleHead P.obj.representation W.obj.representation)
    (hfin : kpJacquetLength (𝒢 r) (D r) hn ε C P ≠ ⊤)
    (hproper : kpJacquetLength (𝒢 r) (D r) hn ε C W < kpJacquetLength (𝒢 r) (D r) hn ε C P)
    (hbound : kpJacquetLength (𝒢 r) (D r) hn ε C P ≤
      kpJacquetLength (𝒢 r) (D r) hn ε C S + kpJacquetLength (𝒢 r) (D r) hn ε C W) :
    letI := (D r).topology
    repLength P.obj.representation = 2 := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let d := KPMultisegmentOrdering.ofPair A B h
  let I := BlockShape.leviRootSubsetEquiv r (d.shape.flatten d.cuspidalRefinement)
  have hI : kpRootShape r I = d.shape.flatten d.cuspidalRefinement :=
    kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : I ⊆ BlockShape.leviRootSubsetEquiv r d.shape :=
    leviRootSubsetEquiv_flatten_subset d.shape d.cuspidalRefinement
  have hirank : ∀ i : Fin (kpRootShape r I).length, (kpRootShape r I).size i = q := by
    rw [hI, d.flatten_cuspidalRefinement]
    intro i
    exact KPMultisegmentOrdering.pair_rank h hAq hBq (d.cuspidalIndex i).1
  have hIC := blockShape_eq_of_size_eq hq (kpRootShape r I) C hirank hC
  have hr : 0 < r := h ▸ Nat.add_pos_left A.val.degree_pos _
  let e := kpWholeLeviEquiv (𝒢 r) (D r)
  let V := fun Z : 𝓡 r => SmoothRep.pullback e Z.obj
  let J := kpLeviJacquet (𝒢 r) (D r) hn (Finset.subset_univ I)
  let m := fun k hk S => (hcalc.mapData k hk S).choose
  have hm : ∀ k (hk : 0 < k) S g, (m k hk S).cochain g = 1 :=
    fun k hk S => (hcalc.mapData k hk S).choose_spec
  obtain ⟨X, hX, f, hf⟩ := KPMultisegmentOrdering.exists_injective_kpLeviInduction_of_isSocleProduct
    hcalc.skew hcalc.radical hcalc.torus m hm hr d I hI hIJ (d.cuspidalShape_length_pos Nat.zero_lt_two)
    ω P (KPMultisegmentOrdering.ofPair_isSocleProduct hZA hZB hP)
  have hRange : KPCuspidalInductionSubquotient (𝒢 r) (D r) hn (Finset.subset_univ I) (V P) :=
    ⟨_, isKPStandardCuspidal_of_shape _ _ hn I hI X.obj
      (kpMetaplecticTensor_quasicuspidal (hτ := hX) (hFactors := d.cuspidalFamily_isKPQuasicuspidal)),
      SmoothRep.isSubquotient_iff_exists.mpr ⟨V P, f, 𝟙 _, hf, Function.surjective_id⟩⟩
  have hcomp (Z : 𝓡 r) : repLength ((J.obj (V Z)).representation) =
      kpJacquetLength (𝒢 r) (D r) hn ε C Z := by
    let E := kpShapeLeviEquiv (𝒢 r) (D r) I hIC
    exact (repLength_congr (SmoothRep.equivOfIso
      (kpNormalizedJacquetShapeIso (𝒢 r) (D r) hn ε I hIC Z).symm)).trans
      (repLength_comp_surjective _ E.toMonoidHom E.surjective)
  have hcomp₀ (Z : 𝓡 r) : repLength (V Z).representation = repLength Z.obj.representation :=
    repLength_comp_surjective _ e.toMonoidHom e.surjective
  have hPfin : (V P).HasFiniteLength := by
    apply (Derivative.hasFiniteLength_iff_repLength_ne_top _).mpr
    rw [hcomp₀]
    exact (Derivative.hasFiniteLength_iff_repLength_ne_top _).mp hP.hasFiniteLength
  have hS' : IsIrreducibleSocle (V P).representation (V S).representation :=
    hS.comp_groupMulEquiv e.toMulEquiv
  obtain ⟨hWi, p, hp, _⟩ := hW
  have hWi' : (V W).IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hWi
  let p' : V P ⟶ V W := (SmoothRep.pullbackFunctor e).map (SmoothRep.ofHom p)
  have hp' : Function.Surjective (SmoothRep.hom p') := hp
  rw [← hcomp₀]
  exact hS'.repLength_eq_two_of_exactFunctor_length_bound J
    (kpLeviJacquet_isExact (𝒢 r) (D r) hn (Finset.subset_univ I))
    hPfin hWi' p' hp' (hRange.uniformJacquet_nontrivial (𝒢 r) (D r) hn hq hirank)
    (by simpa only [hcomp] using hfin) (by simpa only [hcomp] using hproper)
    (by simpa only [hcomp] using hbound)

end Langlands.KazhdanPatterson
