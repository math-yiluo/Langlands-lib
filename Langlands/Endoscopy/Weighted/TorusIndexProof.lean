import Langlands.Endoscopy.Weighted.TorusIndex
import Langlands.Endoscopy.Weighted.TameOperatorProof
import Langlands.Endoscopy.Weighted.TorusPositiveCharactersProof
import Langlands.Endoscopy.Weighted.ReductionHaarProof
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.GroupScheme.Lie.RootOrbitCharacterDescent
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence

/-! # Reduction of compact torus points in tame coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Ngo.Nonstandard Langlands.LocalGalois Langlands.LocalGalois.Separable
open Langlands.Henniart.Laumon
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

universe u v w r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace TorusIndex

variable {k : Type v} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} (B : TameFrame A)

local notation "Ω" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "κ" => AlgebraicClosure k

section

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

private def red : O →+* κ := B.extensionIntegersResidue.toRingHom.comp (residue O)

private theorem red_unramified (x : fixedFieldIntegers F) :
    red B (fixedFieldIntegerInclusion F x) = B.residue (residue _ x) := by
  change B.residue ((fixedFieldResidueEquiv F).symm (fixedFieldResidueEquiv F (residue _ x))) = _
  rw [RingEquiv.symm_apply_apply]

private theorem red_galois (g : Gal(Ω/F)) (x y : O) (h : (y : Ω) = g (x : Ω)) :
    red B y = B.residueAut g (red B x) := by
  have he : integerAut F Ω g x = y := Subtype.ext h.symm
  change B.extensionIntegersResidue (residue O y) = B.extensionIntegersResidue
    (residueHom F Ω g (B.extensionIntegersResidue.symm (B.extensionIntegersResidue (residue O x))))
  rw [RingEquiv.symm_apply_apply, ← he]
  rfl

private theorem red_one_iff (x : O) :
    red B x = 1 ↔ sepClosureValuation F ((x : Ω) - 1) < 1 := by
  change B.extensionIntegersResidue (residue O x) = 1 ↔ _
  rw [← map_one B.extensionIntegersResidue, B.extensionIntegersResidue.injective.eq_iff]
  change residue O x = 1 ↔ _
  rw [← sub_eq_zero, ← map_one (residue O), ← map_sub, residue_eq_zero_iff,
    mem_maximalIdeal_iff_lt]
  rfl

end

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
  {X : Type r} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T) (hT : IsTorus T.toGrp)

local notation "K" => Plancherel.rationalCommonNormKernel T.toGrp

private def ev (x : X) : rationalPoints T.toGrp →* Ωˣ :=
  (rationalCharacterEval (baseChangedCharacter F Ω T (e x))).comp (rationalExtend F Ω T.toGrp)

section
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffine T.X.left]

private theorem ev_eq (x : X) (t : rationalPoints T.toGrp) :
    (ev e x t : Ω) = Lie.characterValue (e x)
      (rationalBaseChangePoint F Ω T (rationalCoeffEquiv F T.toGrp t)) :=
  rationalCharacterEval_baseChangedCharacter F Ω T (e x) t

private theorem ev_add (x y : X) (t : rationalPoints T.toGrp) :
    ev e (x + y) t = ev e x t * ev e y t := by
  simp only [ev, MonoidHom.comp_apply, baseChangedCharacter, map_add, rationalCharacterEval_add]

private theorem ev_galois (g : Gal(Ω/F)) (x : X) (t : rationalPoints T.toGrp) :
    (ev e (latticeAction e g x) t : Ω) = g (ev e x t : Ω) := by
  rw [ev_eq, ev_eq]
  simp only [latticeAction, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact characterValue_galoisRepresentation_rationalBaseChangePoint F Ω T g (e x) _

end

private theorem positive_iff (t : rationalPoints T.toGrp) :
    t ∈ torusPositive T hT ↔ ∀ x, sepClosureValuation F ((ev e x t : Ω) - 1) < 1 := by
  rw [torusPositiveCharacters T hT t]
  constructor
  · exact fun h x => h (baseChangedCharacter F Ω T (e x))
  · intro h χ
    let TL := (CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj T
    obtain ⟨y, rfl⟩ := (rationalCharacters.equivCharacterLattice TL).symm.surjective χ
    obtain ⟨x, rfl⟩ := e.surjective y
    exact h x

include e in
private theorem index_pos : 0 < (torusPositive T hT).relIndex K := by
  obtain ⟨_, _, hc, hp, hv⟩ := reductionHaar e hT
  exact (hv K hc).2 hp |>.1

include hT in
private theorem ev_unit (x : X) (t : K) :
    sepClosureValuation F (ev e x t.val : Ω) = 1 := by
  let : IsCommMonObj T.toGrp.X := T.comm
  let P := torusPositive T hT
  let n := P.relIndex K
  have hn : 0 < n := index_pos e hT
  have ht : t.val ^ n ∈ P := (P.subgroupOf K).pow_index_mem t
  have h := (positive_iff e hT _).mp ht x
  rw [map_pow, Units.val_pow_eq_pow_val, ← map_one (sepClosureValuation F)] at h
  apply (pow_eq_one_iff_of_nonneg zero_le hn.ne').mp
  rw [← map_pow]
  exact ((sepClosureValuation F).map_eq_of_sub_lt h).trans (map_one _)

private def integer (x : X) (t : K) : O :=
  ⟨ev e x t.val, (ev_unit e hT x t).le⟩

private def reduction : K →* (X → κˣ) where
  toFun t x := Units.map (red B).toMonoidHom
    ((isUnit_iff_eq_one (sepClosureValuation F) (integer e hT x t)).mpr (ev_unit e hT x t)).unit
  map_one' := by
    funext x
    apply Units.ext
    have h : integer e hT x 1 = 1 := Subtype.ext (congrArg Units.val (map_one (ev e x)))
    change red B (integer e hT x 1) = 1
    rw [h, map_one]
  map_mul' t u := by
    funext x
    apply Units.ext
    have h : integer e hT x (t * u) = integer e hT x t * integer e hT x u :=
      Subtype.ext (congrArg Units.val (map_mul (ev e x) t.val u.val))
    change red B (integer e hT x (t * u)) = red B (integer e hT x t) * red B (integer e hT x u)
    rw [h, map_mul]

private theorem ker_reduction :
    (reduction B e hT).ker = (torusPositive T hT).subgroupOf K := by
  ext t
  change reduction B e hT t = 1 ↔ t.val ∈ torusPositive T hT
  rw [funext_iff, positive_iff e hT]
  apply forall_congr'
  intro x
  rw [Units.ext_iff]
  exact red_one_iff B (integer e hT x t)

private def Equivariant (f : X → κˣ) : Prop :=
  ∀ (g : Gal(Ω/F)) (x : X), (f (latticeAction e g x) : κ) = B.residueAut g (f x : κ)

private theorem reduction_equivariant (t : K) : Equivariant B e (reduction B e hT t) :=
  fun g x => red_galois B g (integer e hT x t) (integer e hT (latticeAction e g x) t)
    (ev_galois e g x t.val)

private theorem reduction_add (t : K) (x y : X) :
    reduction B e hT t (x + y) = reduction B e hT t x * reduction B e hT t y := by
  have h : integer e hT (x + y) t = integer e hT x t * integer e hT y t :=
    Subtype.ext (congrArg Units.val (ev_add e x y t.val))
  apply Units.ext
  change red B (integer e hT (x + y) t) = red B (integer e hT x t) * red B (integer e hT y t)
  rw [h, map_mul]

private theorem tame_exponent (t : K) :
    ∃ n : TameIndex (ringChar k), ∀ x, (reduction B e hT t x : κ) ^ n.val = 1 := by
  let : IsCommMonObj T.toGrp.X := T.comm
  let P := (torusPositive T hT).subgroupOf K
  have hp : (reduction B e hT t) ^ P.index = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, ker_reduction]
    exact P.pow_index_mem t
  have hn : P.index ≠ 0 := (index_pos e hT).ne'
  have hc : (ringChar k).Prime := CharP.char_is_prime k _
  obtain ⟨a, n, hd, hn'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn _ hc.ne_one
  have hn₀ : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [hn', h, mul_zero])
  refine ⟨⟨n, hn₀, hd⟩, fun x => ?_⟩
  have : Fact (Nat.Prime (ringChar k)) := ⟨hc⟩
  have : CharP κ (ringChar k) := charP_of_injective_algebraMap (algebraMap k κ).injective _
  apply iterateFrobenius_inj κ (ringChar k) a
  rw [map_one, iterateFrobenius_def]
  change ((reduction B e hT t x : κ) ^ n) ^ ringChar k ^ a = 1
  rw [← pow_mul, mul_comm n, ← hn', ← Units.val_pow_eq_pow_val]
  exact congrArg Units.val (congrFun hp x)

private theorem mem_compact_of_pow {t : rationalPoints T.toGrp} {n : ℕ} (hn : n ≠ 0)
    (ht : t ^ n ∈ torusPositive T hT) : t ∈ K := by
  have h : t ^ n ∈ K := (torusPositive_properties T hT).2.2.1 ht
  rw [← Plancherel.rationalCharacterValuation_ker, MonoidHom.mem_ker, map_pow] at h
  rw [← Plancherel.rationalCharacterValuation_ker, MonoidHom.mem_ker]
  have h' := congrArg Multiplicative.toAdd h
  rw [toAdd_pow, toAdd_one] at h'
  apply Multiplicative.toAdd.injective
  apply AddMonoidHom.ext
  intro χ
  have hv : n • (Plancherel.rationalCharacterValuation T.toGrp t).toAdd χ = (0 : ℤ) :=
    DFunLike.congr_fun h' χ
  exact (smul_eq_zero.mp hv).resolve_left hn

omit [IsAffine T.X.left] in
private theorem lift (f : X → κˣ) (hf : ∀ x y, f (x + y) = f x * f y)
    (he : Equivariant B e f) (n : TameIndex (ringChar k)) (hn : ∀ x, (f x : κ) ^ n.val = 1) :
    ∃ u : X →+ Additive Ωˣ,
      (∀ x, (u x).toMul ^ n.val = 1) ∧
      (∀ (g : Gal(Ω/F)) x, ((u (latticeAction e g x)).toMul : Ω) = g ((u x).toMul : Ω)) ∧
      ∀ x (y : O), (y : Ω) = ((u x).toMul : Ω) → red B y = (f x : κ) := by
  choose v hv hr using fun x => B.exists_rootOfUnity_lift (e := n) (hn x)
  let w := fun x => ((v x : inertiaFixedField F) : Ω)
  have hw (x : X) : w x ^ n.val = 1 := congrArg (fun z : fixedFieldIntegers F =>
    ((z : inertiaFixedField F) : Ω)) (hv x)
  have hw₀ (x : X) : w x ≠ 0 := fun h => by
    have := hw x
    rw [h, zero_pow n.prop.1.ne'] at this
    exact zero_ne_one this
  have hmul (x y : X) : v (x + y) = v x * v y := by
    apply B.eq_of_residue_eq (e := n) (hv _) (by rw [mul_pow, hv, hv, one_mul])
    rw [map_mul, map_mul, hr, hr, hr, hf, Units.val_mul]
  let u : X →+ Additive Ωˣ := AddMonoidHom.mk'
    (fun x => Additive.ofMul (Units.mk0 (w x) (hw₀ x))) (by
      intro x y
      apply Additive.toMul.injective
      apply Units.ext
      exact congrArg (fun z : fixedFieldIntegers F => ((z : inertiaFixedField F) : Ω)) (hmul x y))
  refine ⟨u, fun x => Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hw x), ?_, ?_⟩
  · intro g x
    have hv' : unramifiedIntegerMap g (v x) ^ n.val = 1 := by
      apply fixedFieldIntegers_ext
      change ((unramifiedIntegerMap g (v x) : inertiaFixedField F) : Ω) ^ n.val = 1
      rw [coe_unramifiedIntegerMap, ← map_pow]
      exact (congrArg g (hw x)).trans (map_one g)
    have heq : v (latticeAction e g x) = unramifiedIntegerMap g (v x) := by
      apply B.eq_of_residue_eq (e := n) (hv _) hv'
      rw [← B.residueAut_apply g (coe_unramifiedIntegerMap g (v x)), hr, hr, he g x]
    change ((v (latticeAction e g x) : inertiaFixedField F) : Ω) = g (w x)
    rw [heq, coe_unramifiedIntegerMap]
  · intro x y hy
    have heq : y = fixedFieldIntegerInclusion F (v x) := Subtype.ext hy
    rw [heq, red_unramified, hr]

private theorem mem_range_iff (f : X → κˣ) :
    f ∈ (reduction B e hT).range ↔ (∀ x y, f (x + y) = f x * f y) ∧
      Equivariant B e f ∧ ∃ n : TameIndex (ringChar k), ∀ x, (f x : κ) ^ n.val = 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨reduction_add B e hT t, reduction_equivariant B e hT t, tame_exponent B e hT t⟩
  rintro ⟨hf, he, n, hn⟩
  obtain ⟨u, hu, hg, hr⟩ := lift B e f hf he n hn
  let φ := u.comp e.symm.toAddEquiv.toAddMonoidHom
  have hφ (x : X) : φ (e x) = u x := congrArg u (e.symm_apply_apply x)
  obtain ⟨a, ha⟩ := exists_rationalPoint_characterValue_eq_of_equivariant F Ω T
    (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := Ω) T hT) φ (by
      intro g χ
      obtain ⟨x, rfl⟩ := e.surjective χ
      rw [hφ]
      exact hg g x)
  let t := (rationalCoeffEquiv F T.toGrp).symm a
  have ht (x : X) : ev e x t = (u x).toMul := by
    apply Units.ext
    rw [ev_eq]
    unfold t
    rw [MulEquiv.apply_symm_apply, ha, hφ]
  have hp : t ^ n.val ∈ torusPositive T hT := by
    rw [positive_iff e hT]
    intro x
    rw [map_pow, ht, hu, Units.val_one, sub_self, map_zero]
    exact zero_lt_one
  have hk := mem_compact_of_pow hT n.prop.1.ne' hp
  exact ⟨⟨t, hk⟩, funext fun x => Units.ext
    (hr x (integer e hT x ⟨t, hk⟩) (congrArg Units.val (ht x)))⟩

/-- Compute the compact index by any description of the equivariant
residue characters of bounded prime-to-characteristic exponent. -/
theorem index_eq_card (s : Set (X → κˣ))
    (hs : ∀ f, f ∈ s ↔ (∀ x y, f (x + y) = f x * f y) ∧
      (∀ (g : Gal(Ω/F)) (x : X), (f (latticeAction e g x) : κ) = B.residueAut g (f x : κ)) ∧
      ∃ n : TameIndex (ringChar k), ∀ x, (f x : κ) ^ n.val = 1) :
    (torusPositive T hT).relIndex K = Nat.card s := by
  have hr : ((reduction B e hT).range : Set (X → κˣ)) = s :=
    Set.ext fun f => (mem_range_iff B e hT f).trans (hs f).symm
  unfold Subgroup.relIndex
  rw [← ker_reduction B e hT, Subgroup.index_ker, ← hr]
  rfl

end TorusIndex

open TorusIndex in
/-- Matched Galois actions give the same subgroup of residue character values. -/
theorem torusIndex {k : Type v} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} (B : TameFrame A)
    {L : Type w} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A' : FieldFrame k L} (C : TameFrame A')
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    {U : CommGroupScheme (Spec (CommRingCat.of L))} [IsAffine U.X.left]
    {X : Type r} [AddCommGroup X] [Module.Finite ℤ X]
    (e : X ≃ₗ[ℤ] geometricCharacters T) (d : X ≃ₗ[ℤ] geometricCharacters U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) : TorusIndexStatement B C e d hT hU := by
  unfold TorusIndexStatement
  intro R hB hC hact
  have hres (g g') (h : R g g') : B.residueAut g = C.residueAut g' := by
    obtain ⟨τ, ⟨σ, hσ, hg⟩, ⟨σ', hσ', hg'⟩⟩ := h
    exact ((B.realizes_iff τ σ g fun x => (hg x).symm).mp hσ).1.trans
      ((C.realizes_iff τ σ' g' fun x => (hg' x).symm).mp hσ').1.symm
  have heq (f : X → (AlgebraicClosure k)ˣ) : Equivariant B e f ↔ Equivariant C d f := by
    constructor
    · intro h g' x
      obtain ⟨g, hg⟩ := hC g'
      rw [← hact g g' hg, ← hres g g' hg]
      exact h g x
    · intro h g x
      obtain ⟨g', hg⟩ := hB g
      rw [hact g g' hg, hres g g' hg]
      exact h g' x
  have hr : (reduction B e hT).range = (reduction C d hU).range := by
    ext f
    rw [mem_range_iff, mem_range_iff, heq]
  unfold Subgroup.relIndex
  rw [← ker_reduction B e hT, ← ker_reduction C d hU, Subgroup.index_ker,
    Subgroup.index_ker, hr]

end Langlands.Endoscopy.Weighted
