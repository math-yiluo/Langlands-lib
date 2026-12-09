import Langlands.Covering.KazhdanPatterson.KPSingletonCaseBTools
import Langlands.Covering.KazhdanPatterson.KPUnitaryPairProduct

/-! # Products on a cuspidal line: the descending socle and its unitary product with `ρ` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open CuspidalSupport.LeviAdmissibility (oneBlock)

attribute [local instance] trivialCoefficientAction

universe u

section KPFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "𝒢" => fun s : ℕ => CentralTwoCocycle.pointwiseMul
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) (determinantTwist H c)
local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)
local notation "LT" => kpLineTwist H hn hA c hc ψ ε D
local notation "RC" => rankCastRep (KK) H c ε D (Nat.one_mul _).symm

omit [NeZero n] in
/-- A metaplectic tensor product of a family is one of every equal family. -/
theorem IsGenuineMetaplecticTensorProduct.congr_family_kp {r : ℕ} {B : BlockShape r}
    {m : KPShapeComparison (K := KK) (H := H) (c := c) B} {hB : 0 < B.length}
    {fam fam' : ∀ i : Fin B.length, KPFamilyRep (KK) H c ε D (B.size i)}
    {ω : Subgroup.center ((𝒢) r).Extension →* ℂˣ}
    {τ : KPGenuineLeviSmoothRep.{u, u} ((𝒢) r) (D r).topology ε B} (h : fam = fam')
    (hτ : IsGenuineMetaplecticTensorProduct B n ((𝒢) r) hn (D r) ε (fun i => (KK) (B.size i)) H c
      m hA (fun i => D (B.size i)) hB fam ω τ) :
    IsGenuineMetaplecticTensorProduct B n ((𝒢) r) hn (D r) ε (fun i => (KK) (B.size i)) H c
      m hA (fun i => D (B.size i)) hB fam' ω τ :=
  h ▸ hτ

/-- The lifted `n`-th power of the uniformizer acts on the line `ρ ν ^ x` by scalars that are
pairwise distinct for distinct `x`. -/
theorem exists_kpLine_scalar_injective {d : ℕ} (hd : 0 < d) (ρ : KPFamilyRep (KK) H c ε D d)
    (hirr : letI := (D d).topology; ρ.obj.IsIrreducible) :
    ∃ zf : ℝ → ℂ, Function.Injective zf ∧ ∀ x : ℝ, letI := (D d).topology;
      ∀ v : (LT x ρ).obj,
        (LT x ρ).obj.representation (coverScalarPower ((𝒢) d) n (ϖ)) v = zf x • v := by
  obtain ⟨z₁, hz₁0, hz₁⟩ := exists_coverScalarPower_scalar H hn hA c hc ψ ε D ρ hirr (ϖ)
  let B := LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ) : F) ^ (n * d))
  refine ⟨fun x => ((B ^ x : ℝ) : ℂ) * z₁, ?_,
    fun x v => kpLineTwist_coverScalarPower H hn hA c hc ψ ε D ρ (ϖ) z₁ hz₁ x v⟩
  have hϖ := residueNormalizedAbsoluteValue_uniformizerUnit_lt_one (F := F)
  have hnd : n * d ≠ 0 := Nat.mul_ne_zero (NeZero.ne n) (by omega)
  have hB0 : 0 < B := AbsoluteValue.pos _ (pow_ne_zero _ (Units.ne_zero _))
  have hB1 : B < 1 := by
    change LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ) : F) ^ (n * d)) < 1
    rw [AbsoluteValue.map_pow]
    exact pow_lt_one₀ (AbsoluteValue.nonneg _ _) hϖ hnd
  intro x y hxy
  have h1 : ((B ^ x : ℝ) : ℂ) = ((B ^ y : ℝ) : ℂ) := mul_right_cancel₀ hz₁0 hxy
  have h2 : B ^ x = B ^ y := Complex.ofReal_injective h1
  have hlog : Real.log B ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with h0 | h0 | h0 <;> linarith
  have h3 := congrArg Real.log h2
  rw [Real.log_rpow hB0, Real.log_rpow hB0] at h3
  exact mul_right_cancel₀ hlog h3

omit [NeZero n] in
/-- A property of representations of rank `d` transports to rank `t = d`. -/
theorem rankCastRep_prop {d t : ℕ} (h : d = t)
    (Pr : ∀ s, KPFamilyRep (KK) H c ε D s → Prop) (z : KPFamilyRep (KK) H c ε D d)
    (hz : Pr d z) : Pr t (rankCastRep (KK) H c ε D h z) := by
  subst h
  exact hz

set_option maxHeartbeats 16000000 in
include hζ hH hψ in
/-- **The descending socle inside `L(ρν^{s+s₀}, ρν^s) × ρν^{s-s₀}`.** Let `ρ` be an irreducible
quasicuspidal genuine representation of rank `d` with a central character of norm `|det| ^ (-s)`,
and let `s₀ > 0` be a reducibility point of `ρ`. Let `y` be irreducible of rank `2 d` whose uniform
Jacquet module is a metaplectic tensor product of `(ρ ν ^ (s + s₀), ρ ν ^ s)`, and let `I₂` be a
product of `y` and `ρ ν ^ (s - s₀)`. Then `I₂` contains an irreducible, admissible, unitarizable
subrepresentation `π` whose uniform Jacquet module is a metaplectic tensor product of the
descending line `(ρ ν ^ (s + s₀), ρ ν ^ s, ρ ν ^ (s - s₀))`. -/
theorem exists_kpLine_descending_socle {d : ℕ} (hd : 0 < d)
    (ρ : KPFamilyRep (KK) H c ε D d) (hirr : letI := (D d).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D d).topology; IsKPQuasicuspidal ((𝒢) d) (D d) hn ρ.obj.representation)
    (s : ℝ) (χ₀ : Subgroup.center ((𝒢) d).Extension →* ℂˣ)
    (hχ₀ : letI := (D d).topology; ρ.obj.HasCentralCharacter χ₀)
    (hnorm₀ : ∀ z, ‖(χ₀ z : ℂ)‖ = (LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((𝒢) d) z) : F)) ^ (-s))
    {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hred : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks d d hd hd)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) hd hd ρ
        (LT s₀ ρ)))
    (y : KPFamilyRep (KK) H c ε D (2 * d)) (hy : letI := (D (2 * d)).topology; y.obj.IsIrreducible)
    (my : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform 2 d hd))
    (ωy : Subgroup.center ((𝒢) (2 * d)).Extension →* ℂˣ)
    (hJy : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n ((𝒢) (2 * d)) hn
      (D (2 * d)) ε (fun i => (KK) ((BlockShape.uniform 2 d hd).size i)) H c my hA
      (fun i => D ((BlockShape.uniform 2 d hd).size i)) Nat.two_pos
      (fun j => LT (![s + s₀, s] j) ρ) ωy
      ((kpNormalizedJacquet ((𝒢) (2 * d)) (D (2 * d)) hn ε (BlockShape.uniform 2 d hd)).obj y))
    (ω₂ : Subgroup.center ((𝒢) ((2 + 1) * d)).Extension →* ℂˣ)
    (I₂ : KPFamilyRep (KK) H c ε D ((2 + 1) * d))
    (hI₂ : IsKPInducedProduct hn hA (KK) H c D ε
      (kpPairCoarseShape (p := 2) (q := 1) Nat.two_pos Nat.one_pos hd) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos Nat.two_pos hd) (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum 2 1 d) y
        (RC (LT (s - s₀) ρ))) ω₂ I₂) :
    ∃ π : KPFamilyRep (KK) H c ε D ((2 + 1) * d),
      (letI := (D ((2 + 1) * d)).topology; π.obj.IsIrreducible) ∧
      (letI := (D ((2 + 1) * d)).topology; π.obj.IsAdmissible) ∧
      (letI := (D ((2 + 1) * d)).topology; IsUnitarizable π.obj.representation) ∧
      (letI := (D ((2 + 1) * d)).topology; π.obj.IsSubrepresentation I₂.obj) ∧
      ∃ ωπ : Subgroup.center ((𝒢) ((2 + 1) * d)).Extension →* ℂˣ,
        IsGenuineMetaplecticTensorProduct (BlockShape.uniform (2 + 1) d hd) n
          ((𝒢) ((2 + 1) * d)) hn (D ((2 + 1) * d)) ε
          (fun i => (KK) ((BlockShape.uniform (2 + 1) d hd).size i)) H c
          (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos (by norm_num) hd)
            (BlockShape.uniform (2 + 1) d hd)) hA
          (fun i => D ((BlockShape.uniform (2 + 1) d hd).size i)) (by norm_num)
          (fun j => LT (![s + s₀, s, s - s₀] j) ρ) ωπ
          ((kpNormalizedJacquet ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn ε
            (BlockShape.uniform (2 + 1) d hd)).obj π) := by
  let : TopologicalSpace ((𝒢) ((2 + 1) * d)).Extension := (D ((2 + 1) * d)).topology
  let : IsTopologicalGroup ((𝒢) ((2 + 1) * d)).Extension := (D ((2 + 1) * d)).isTopologicalGroup
  let : TopologicalSpace ((𝒢) d).Extension := (D d).topology
  have hLirr : ∀ x : ℝ, letI := (D d).topology; (LT x ρ).obj.IsIrreducible := fun x =>
    (kpRealPowerTwist_isIrreducible_iff (inl ((𝒢) d)) (projection ((𝒢) d))
      (D d).continuous_projection (projection_inl ((𝒢) d)) ε _ ρ).mpr hirr
  have hLq : ∀ x : ℝ, IsKPQuasicuspidal ((𝒢) d) (D d) hn (LT x ρ).obj.representation := fun x =>
    (isKPQuasicuspidal_realPowerTwist_iff ((𝒢) d) (D d) hn _ ρ.obj.representation).mpr hq
  obtain ⟨zf, -, hzf⟩ := exists_kpLine_scalar_injective H hn hA c hc ψ D ε hd ρ hirr
  have ha₁ := hLirr (s - s₀)
  obtain ⟨ωa, hJa⟩ := rankCastRep_uniformOne_tensor hζ H hH hn hA c hc ψ hψ D ε hd
    (LT (s - s₀) ρ) ha₁
  have hJx : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n ((𝒢) (2 * d)) hn
      (D (2 * d)) ε (fun i => (KK) ((BlockShape.uniform 2 d hd).size i)) H c my hA
      (fun i => D ((BlockShape.uniform 2 d hd).size i)) Nat.two_pos
      (fun j => (fun i : Fin (2 + 1) => LT (![s + s₀, s, s - s₀] i) ρ)
        ⟨j, by have := j.isLt; change (j : ℕ) < 2 at this; omega⟩) ωy
      ((kpNormalizedJacquet ((𝒢) (2 * d)) (D (2 * d)) hn ε (BlockShape.uniform 2 d hd)).obj y) := by
    refine IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε ?_ hJy
    funext j
    obtain ⟨_ | _ | k, hk⟩ := j
    · rfl
    · rfl
    · exact absurd hk (by change ¬ k + 1 + 1 < 2; omega)
  have hJa' : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 1 d hd) n ((𝒢) (1 * d)) hn
      (D (1 * d)) ε (fun i => (KK) ((BlockShape.uniform 1 d hd).size i)) H c
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.one_pos hd)
        (BlockShape.uniform 1 d hd)) hA
      (fun i => D ((BlockShape.uniform 1 d hd).size i)) Nat.one_pos
      (fun j => (fun i : Fin (2 + 1) => LT (![s + s₀, s, s - s₀] i) ρ)
        ⟨2 + j, by have := j.isLt; change (j : ℕ) < 1 at this; omega⟩) ωa
      ((kpNormalizedJacquet ((𝒢) (1 * d)) (D (1 * d)) hn ε (BlockShape.uniform 1 d hd)).obj
        (RC (LT (s - s₀) ρ))) := by
    refine IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε ?_ hJa
    funext j
    obtain ⟨_ | k, hk⟩ := j
    · rfl
    · exact absurd hk (by change ¬ k + 1 < 1; omega)
  obtain ⟨A0, -, -, ⟨X', hX', ⟨eA⟩⟩, hsubP, -, -, -⟩ := kpPairProduct_words hζ H hH hn hA c hc ψ hψ
    D ε Nat.two_pos Nat.one_pos hd kpMetaplecticTensorJacquetLength
    (fun i : Fin (2 + 1) => LT (![s + s₀, s, s - s₀] i) ρ) (fun _ => hLq _) y _ hy
    (rankCastRep_isIrreducible (KK) H c ε D (Nat.one_mul d).symm _ ha₁) my ωy hJx _ ωa hJa'
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos (by norm_num) hd)
      (BlockShape.uniform (2 + 1) d hd)) (ϖ) (fun i => zf (![s + s₀, s, s - s₀] i))
    (fun i => hzf _) ω₂ I₂ hI₂
  -- the inducing tensor is a tensor of the centered descending line
  have hX'line := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun i : Fin (BlockShape.uniform (2 + 1) d hd).length =>
      LT (s + s₀ - s₀ * ((i : ℕ) : ℝ)) ρ) (by
      funext i
      obtain ⟨_ | _ | _ | k, hk⟩ := i
      · show LT (s + s₀) ρ = LT (s + s₀ - s₀ * ((0 : ℕ) : ℝ)) ρ
        congr 1
        push_cast
        ring
      · show LT s ρ = LT (s + s₀ - s₀ * ((1 : ℕ) : ℝ)) ρ
        congr 1
        push_cast
        ring
      · show LT (s - s₀) ρ = LT (s + s₀ - s₀ * ((2 : ℕ) : ℝ)) ρ
        congr 1
        push_cast
        ring
      · exact absurd hk (by change ¬ k + 1 + 1 + 1 < 2 + 1; omega)) hX'
  have hsum : ∑ i : Fin (2 + 1), (s + s₀ - s₀ * ((i : ℕ) : ℝ) - s) = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp
    ring
  obtain ⟨π, hπirr, hπadm, hπunit, hJπ, huniq⟩ := descendingLine_socle_of_tensor hζ H hH hn hA c
    hc ψ hψ ε D hd (m := 2 + 1) (by norm_num) ρ hirr hq χ₀ hχ₀ s hnorm₀ hs₀ hred (s + s₀) hsum
    _ ω₂ X' hX'line
  -- an irreducible subrepresentation of `I₂` is the socle
  have hI₂fin := hI₂.hasFiniteLength
  have : Nontrivial I₂.obj := hI₂.nontrivial (Nat.mul_pos (by norm_num) hd)
  obtain ⟨T0, hT0, j, hj⟩ :=
    Classification.SegmentHeadSupport.exists_irreducible_subrepresentation hI₂fin
  let Ls : KPFamilyRep (KK) H c ε D ((2 + 1) * d) :=
    ⟨T0, GenuineSmoothRep.property_of_injective _ ε j hj I₂.property⟩
  obtain ⟨g, hg⟩ := hsubP
  have eI := (kpLeviInduction ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn
    (Finset.subset_univ (BlockShape.leviRootSubsetEquiv ((2 + 1) * d)
      (BlockShape.uniform (2 + 1) d hd)))).mapIso eA
  obtain ⟨eL⟩ := huniq Ls hT0
    ((SmoothRep.pullbackFunctor (kpWholeLeviEquiv ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)))).map j ≫
      g ≫ eI.hom) (by
      intro u v huv
      exact hj (hg ((SmoothRep.equivOfIso eI).injective huv)))
  refine ⟨π, hπirr, hπadm, hπunit, ⟨((ObjectProperty.ι _).mapIso eL.symm).hom ≫ j, ?_⟩, ω₂, ?_⟩
  · intro u v huv
    exact (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso eL.symm)).injective (hj huv)
  · refine IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε ?_ hJπ
    funext i
    obtain ⟨_ | _ | _ | k, hk⟩ := i
    · show LT (s + s₀ - s₀ * ((0 : ℕ) : ℝ)) ρ = LT (s + s₀) ρ
      congr 1
      push_cast
      ring
    · show LT (s + s₀ - s₀ * ((1 : ℕ) : ℝ)) ρ = LT s ρ
      congr 1
      push_cast
      ring
    · show LT (s + s₀ - s₀ * ((2 : ℕ) : ℝ)) ρ = LT (s - s₀) ρ
      congr 1
      push_cast
      ring
    · exact absurd hk (by change ¬ k + 1 + 1 + 1 < 2 + 1; omega)

set_option maxHeartbeats 16000000 in
open Classical in
include hζ hH hψ in
/-- **The unitary product `ρ ν ^ s × L(ρν^{s+s₀}, ρν^s, ρν^{s-s₀})` is irreducible.** Let `ρ` be
irreducible quasicuspidal of rank `d` with `ρ ν ^ s` unitarizable, let `s₀ > 0`, and let `π` be
irreducible, admissible and unitarizable of rank `3 d` whose uniform Jacquet module is a
metaplectic tensor product of `(ρ ν ^ (s + s₀), ρ ν ^ s, ρ ν ^ (s - s₀))`. Every product `Y` of
`ρ ν ^ s` (transported to rank `1 * d`) and `π` is irreducible: `Y` is unitarizable and admissible,
hence semisimple, and the uniform Jacquet word `(ρν^s, ρν^{s+s₀}, ρν^s, ρν^{s-s₀})` is carried by
a single pair shuffle. -/
theorem kpLine_unitary_pair_isIrreducible {d : ℕ} (hd : 0 < d)
    (ρ : KPFamilyRep (KK) H c ε D d) (hirr : letI := (D d).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D d).topology; IsKPQuasicuspidal ((𝒢) d) (D d) hn ρ.obj.representation)
    (s : ℝ) (hu : letI := (D d).topology; IsUnitarizable (LT s ρ).obj.representation)
    {s₀ : ℝ} (hs₀ : 0 < s₀)
    (π : KPFamilyRep (KK) H c ε D ((2 + 1) * d))
    (hπirr : letI := (D ((2 + 1) * d)).topology; π.obj.IsIrreducible)
    (hπadm : letI := (D ((2 + 1) * d)).topology; π.obj.IsAdmissible)
    (hπunit : letI := (D ((2 + 1) * d)).topology; IsUnitarizable π.obj.representation)
    (ωπ : Subgroup.center ((𝒢) ((2 + 1) * d)).Extension →* ℂˣ)
    (hJπ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform (2 + 1) d hd) n
      ((𝒢) ((2 + 1) * d)) hn (D ((2 + 1) * d)) ε
      (fun i => (KK) ((BlockShape.uniform (2 + 1) d hd).size i)) H c
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos (by norm_num) hd)
        (BlockShape.uniform (2 + 1) d hd)) hA
      (fun i => D ((BlockShape.uniform (2 + 1) d hd).size i)) (by norm_num)
      (fun j => LT (![s + s₀, s, s - s₀] j) ρ) ωπ
      ((kpNormalizedJacquet ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn ε
        (BlockShape.uniform (2 + 1) d hd)).obj π))
    (ω : Subgroup.center ((𝒢) ((1 + (2 + 1)) * d)).Extension →* ℂˣ)
    (Y : KPFamilyRep (KK) H c ε D ((1 + (2 + 1)) * d))
    (hY : IsKPInducedProduct hn hA (KK) H c D ε
      (kpPairCoarseShape (p := 1) (q := 2 + 1) Nat.one_pos (by norm_num) hd) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos (by norm_num) hd) (kpPair_rank_sum 1 (2 + 1) d)
        (RC (LT s ρ)) π) ω Y) :
    letI := (D ((1 + (2 + 1)) * d)).topology; Y.obj.IsIrreducible := by
  let : TopologicalSpace ((𝒢) d).Extension := (D d).topology
  let : TopologicalSpace ((𝒢) (1 * d)).Extension := (D (1 * d)).topology
  let : TopologicalSpace ((𝒢) ((1 + (2 + 1)) * d)).Extension := (D ((1 + (2 + 1)) * d)).topology
  have hLirr : ∀ x : ℝ, letI := (D d).topology; (LT x ρ).obj.IsIrreducible := fun x =>
    (kpRealPowerTwist_isIrreducible_iff (inl ((𝒢) d)) (projection ((𝒢) d))
      (D d).continuous_projection (projection_inl ((𝒢) d)) ε _ ρ).mpr hirr
  have hLq : ∀ x : ℝ, IsKPQuasicuspidal ((𝒢) d) (D d) hn (LT x ρ).obj.representation := fun x =>
    (isKPQuasicuspidal_realPowerTwist_iff ((𝒢) d) (D d) hn _ ρ.obj.representation).mpr hq
  obtain ⟨zf, hzinj, hzf⟩ := exists_kpLine_scalar_injective H hn hA c hc ψ D ε hd ρ hirr
  have hb₁ := rankCastRep_isIrreducible (KK) H c ε D (Nat.one_mul d).symm _ (hLirr s)
  obtain ⟨ωb, hJb⟩ := rankCastRep_uniformOne_tensor hζ H hH hn hA c hc ψ hψ D ε hd
    (LT s ρ) (hLirr s)
  have hJb' := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 1 d hd).length =>
      (fun i : Fin (1 + (2 + 1)) => LT (![s, s + s₀, s, s - s₀] i) ρ)
        ⟨j, by have := j.isLt; change (j : ℕ) < 1 at this; omega⟩) (by
      funext j
      obtain ⟨_ | k, hk⟩ := j
      · rfl
      · exact absurd hk (by change ¬ k + 1 < 1; omega)) hJb
  have hJπ' := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform (2 + 1) d hd).length =>
      (fun i : Fin (1 + (2 + 1)) => LT (![s, s + s₀, s, s - s₀] i) ρ)
        ⟨1 + j, by have := j.isLt; change (j : ℕ) < 2 + 1 at this; omega⟩) (by
      funext j
      obtain ⟨_ | _ | _ | k, hk⟩ := j
      · rfl
      · rfl
      · rfl
      · exact absurd hk (by change ¬ k + 1 + 1 + 1 < 2 + 1; omega)) hJπ
  -- semisimplicity
  have hLa : ∀ x : ℝ, letI := (D d).topology; (LT x ρ).obj.IsAdmissible := fun x =>
    isAdmissible_of_isKPQuasicuspidal_via_compactCoefficients ((𝒢) d) (D d) hn hd (LT x ρ).obj
      (hLirr x) (hLq x)
  have hss := hY.isSemisimpleRepresentation H hn hA c hc ψ D ε (by
      intro i
      fin_cases i
      · exact rankCastRep_prop H hn hA c hc ψ D ε (Nat.one_mul d).symm
          (fun s z => letI := (D s).topology; z.obj.IsAdmissible) _ (hLa s)
      · exact hπadm) (by
      intro i
      fin_cases i
      · exact rankCastRep_prop H hn hA c hc ψ D ε (Nat.one_mul d).symm
          (fun s z => letI := (D s).topology; IsUnitarizable z.obj.representation) _ hu
      · exact hπunit)
  -- the word of the identity is carried by one shuffle
  have hperm : ∀ e : Equiv.Perm (Fin (1 + (2 + 1))), e 1 = 1 → e 3 = 3 → e.symm 1 < e.symm 2 →
      e = 1 := by decide
  have hk4 : ∀ k : Fin (1 + (2 + 1)), k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hcard : (Finset.univ.filter (fun e : Equiv.Perm (Fin (1 + (2 + 1))) =>
      IsKPUniformBlockShuffle hd (BlockShape.leviRootSubsetEquiv ((1 + (2 + 1)) * d)
        (kpPairCoarseShape (p := 1) (q := 2 + 1) Nat.one_pos (by norm_num) hd)) e.symm ∧
        ∀ i, (fun i : Fin (1 + (2 + 1)) => zf (![s, s + s₀, s, s - s₀] i)) (e i) =
          (fun i : Fin (1 + (2 + 1)) => zf (![s, s + s₀, s, s - s₀] i)) i)).card ≤ 1 := by
    have hsub : Finset.univ.filter (fun e : Equiv.Perm (Fin (1 + (2 + 1))) =>
        IsKPUniformBlockShuffle hd (BlockShape.leviRootSubsetEquiv ((1 + (2 + 1)) * d)
          (kpPairCoarseShape (p := 1) (q := 2 + 1) Nat.one_pos (by norm_num) hd)) e.symm ∧
          ∀ i, (fun i : Fin (1 + (2 + 1)) => zf (![s, s + s₀, s, s - s₀] i)) (e i) =
            (fun i : Fin (1 + (2 + 1)) => zf (![s, s + s₀, s, s - s₀] i)) i) ⊆ {1} := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨hsh, hz⟩ := he
      have h12 := IsKPUniformBlockShuffle.pair_lt Nat.one_pos (by norm_num) hd hsh (i := 1) (j := 2)
        (by decide) (Or.inr (by decide))
      have he1 : e 1 = 1 := by
        have h := hzinj (hz 1)
        rcases hk4 (e 1) with h' | h' | h' | h' <;> rw [h'] at h
        · change s = s + s₀ at h
          linarith
        · exact h'
        · change s = s + s₀ at h
          linarith
        · change s - s₀ = s + s₀ at h
          linarith
      have he3 : e 3 = 3 := by
        have h := hzinj (hz 3)
        rcases hk4 (e 3) with h' | h' | h' | h' <;> rw [h'] at h
        · change s = s - s₀ at h
          linarith
        · change s + s₀ = s - s₀ at h
          linarith
        · change s = s - s₀ at h
          linarith
        · exact h'
      rw [Finset.mem_singleton]
      exact hperm e he1 he3 h12
    exact (Finset.card_le_card hsub).trans (by simp)
  exact kpPairProduct_isIrreducible_of_semisimple hζ H hH hn hA c hc ψ hψ D ε Nat.one_pos
    (by norm_num) hd (fun i : Fin (1 + (2 + 1)) => LT (![s, s + s₀, s, s - s₀] i) ρ)
    (fun _ => hLq _) _ π hb₁ hπirr _ ωb hJb' _ ωπ hJπ'
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos (by norm_num) hd)
      (BlockShape.uniform (1 + (2 + 1)) d hd)) (ϖ)
    (fun i : Fin (1 + (2 + 1)) => zf (![s, s + s₀, s, s - s₀] i)) (fun i => hzf _) hcard ω Y hY
    hss

end KPFamily

end Langlands.KazhdanPatterson
