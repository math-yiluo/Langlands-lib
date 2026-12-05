import Langlands.Covering.KazhdanPatterson.KPComparisonWordFamily
import Langlands.Covering.KazhdanPatterson.KPCentralUnitarization
import Langlands.Representation.Category.CentralCharacterRegularity

/-! # Common shifts of reducible pairs on a Kazhdan–Patterson cuspidal line -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "GG" => fun s =>
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)

/-- Twisting twice by real determinant powers commutes up to isomorphism. -/
def kpLineTwistCommIso {r : ℕ} (s x : ℝ) (ρ : KPFamilyRep (KK) H c ε D r) :
    kpLineTwist H hn hA c hc ψ ε D x (kpLineTwist H hn hA c hc ψ ε D s ρ) ≅
      kpLineTwist H hn hA c hc ψ ε D s (kpLineTwist H hn hA c hc ψ ε D x ρ) :=
  letI := (D r).topology
  kpRealPowerTwistAddIso (inl ((GG) r)) (projection ((GG) r)) (D r).continuous_projection
      (projection_inl ((GG) r)) ε x s ρ ≪≫
    eqToIso (by rw [add_comm]) ≪≫
    (kpRealPowerTwistAddIso (inl ((GG) r)) (projection ((GG) r)) (D r).continuous_projection
      (projection_inl ((GG) r)) ε s x ρ).symm

omit [NeZero n] in
/-- **Common shift of a reducible pair.** If some metaplectic tensor product of `(ρ, ρ ν ^ s)` on
the shape `(r, r)` has reducible normalized induction, then for every real `x` so does some
metaplectic tensor product of `(ρ ν ^ x, (ρ ν ^ x) ν ^ s)`. -/
theorem hasReducibleTensorInduction_shift {r : ℕ} (h : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (s x : ℝ)
    (hred : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
        (kpLineTwist H hn hA c hc ψ ε D s ρ))) :
    HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h) Nat.zero_lt_two
      (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h
        (kpLineTwist H hn hA c hc ψ ε D x ρ)
        (kpLineTwist H hn hA c hc ψ ε D s (kpLineTwist H hn hA c hc ψ ε D x ρ))) := by
  obtain ⟨m, ω, τ, hτ, ht⟩ := hred
  let B := Shahidi.twoBlocks r r h h
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  let : TopologicalSpace ((GG) (r + r)).Extension := (D (r + r)).topology
  let τ' := (coveredLeviBlockRealPowerTwist B ((GG) (r + r)) (D (r + r)) ε (fun _ => x)).obj τ
  let ω' := (coveredLeviBlockRealPowerCharacter B ((GG) (r + r)) (fun _ => x)).comp
    (Subgroup.inclusion (center_le_leviPreimage B ((GG) (r + r)))) * ω
  have hτ' := IsGenuineMetaplecticTensorProduct.blockRealPowerTwist B ((GG) (r + r))
    (D (r + r)) ε n hn (fun i => (KK) (B.size i)) H c m hA (fun i => D (B.size i))
    Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h
      ρ (kpLineTwist H hn hA c hc ψ ε D s ρ)) (fun _ => x) ω τ hτ
  refine ⟨m, ω', τ', ?_, fun hI => ht
    ((kpNormalizedInduction_isIrreducible_blockRealPowerTwist_const_iff
      ((GG) (r + r)) (D (r + r)) hn B ε x τ).mp hI)⟩
  apply IsGenuineMetaplecticTensorProduct.of_block_isos B n ((GG) (r + r)) hn (D (r + r)) ε
    (fun i => (KK) (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two _ hτ'
  intro i
  refine Fin.cases (n := 1) ?_ (fun j => ?_) i
  · exact Iso.refl _
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact kpLineTwistCommIso H hn hA c hc ψ ε D s x ρ

/-- **Centering a cuspidal line.** For an irreducible genuine `ρ` of the Kazhdan–Patterson cover of
rank `r > 0`, a unit `b` and a real `c₀`, some real twist `ρ ν ^ t` has a scalar `z₀` at the
`n`-th power of the lifted scalar `b` with `‖z₀‖ = |b ^ (n r)| ^ c₀`. -/
theorem exists_kpLineTwist_coverScalarPower_norm {r : ℕ} (hr : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (b : Fˣ) (c₀ : ℝ) :
    ∃ (t : ℝ) (z₀ : ℂ), (letI := (D r).topology; ∀ v : (kpLineTwist H hn hA c hc ψ ε D t ρ).obj,
      (kpLineTwist H hn hA c hc ψ ε D t ρ).obj.representation
        (coverScalarPower ((GG) r) n b) v = z₀ • v) ∧
      ‖z₀‖ = (LocalField.residueNormalizedAbsoluteValue F ((b : F) ^ (n * r))) ^ c₀ := by
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  let : IsTopologicalGroup ((GG) r).Extension := (D r).isTopologicalGroup
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover ((GG) r) (D r) ρ.obj hirr
  have hnt : Nontrivial ρ.obj := by
    let : ρ.obj.representation.IsIrreducible := hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ ((GG) r).Extension) ρ.obj.representation.asModule
  have hopen : IsOpen (χ.ker : Set (Subgroup.center ((GG) r).Extension)) :=
    SmoothRep.HasCentralCharacter.isOpen_ker (π := ρ.obj) hχ
  obtain ⟨tu, ⟨u⟩⟩ := exists_kpRealPowerCharacter_unitaryCentralCharacter ((GG) r) (D r) hr hn
    ρ.obj.representation χ hopen hχ
  let cs : Subgroup.center ((GG) r).Extension :=
    ⟨coverScalarPower ((GG) r) n b, coverScalarPower_mem_center ((GG) r) n hA b⟩
  let base := LocalField.residueNormalizedAbsoluteValue F ((b : F) ^ (n * r))
  have hdet : GeneralLinear.determinant (projection ((GG) r) (coverScalarPower ((GG) r) n b)) =
      b ^ (n * r) := by
    rw [projection_coverScalarPower, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
      pow_mul]
  have hbase : LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) (coverScalarPower ((GG) r) n b)) : F) =
        base := by
    rw [hdet, Units.val_pow_eq_pow_val]
  have hbase0 : 0 < base := AbsoluteValue.pos _ (pow_ne_zero _ b.ne_zero)
  obtain ⟨v, hv⟩ := exists_ne (0 : ρ.obj)
  -- the unitary character at `cs`
  have hu : (u.character cs : ℂ) = ((base ^ tu : ℝ) : ℂ) * (χ cs : ℂ) := by
    have h1 := u.acts cs v
    have h2 : Langlands.twist (kpRealPowerCharacter (projection ((GG) r)) tu)
        ρ.obj.representation (cs : ((GG) r).Extension) v =
          (((base ^ tu : ℝ) : ℂ) * (χ cs : ℂ)) • v := by
      change (kpRealPowerCharacter (projection ((GG) r)) tu (cs : ((GG) r).Extension) : ℂ) •
        ρ.obj.representation (cs : ((GG) r).Extension) v = _
      rw [coe_kpRealPowerCharacter, hbase, hχ cs v, smul_smul]
    rw [h2] at h1
    exact (smul_left_injective ℂ hv h1).symm
  have hχn : ‖(χ cs : ℂ)‖ = base ^ (-tu) := by
    have h1 := u.norm_eq_one cs
    rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hbase0.le _)] at h1
    rw [Real.rpow_neg hbase0.le]
    exact eq_inv_of_mul_eq_one_right h1
  refine ⟨tu + c₀, ((base ^ (tu + c₀) : ℝ) : ℂ) * (χ cs : ℂ), ?_, ?_⟩
  · intro w
    let w' : ρ.obj := w
    change (((LocalField.residueNormalizedAbsoluteValue F
        (GeneralLinear.determinant (projection ((GG) r) (coverScalarPower ((GG) r) n b)) : F)) ^
          (tu + c₀) : ℝ) : ℂ) • ρ.obj.representation (cs : ((GG) r).Extension) w' = _
    rw [hbase, hχ cs w', smul_smul]
    rfl
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hbase0.le _),
      hχn, ← Real.rpow_add hbase0]
    congr 1
    ring

end Langlands.KazhdanPatterson
