import Langlands.Global.Factors.CuspidalPairEisensteinPadicSection

/-! # Levi slices of a cuspidal-pair section at finitely many finite places

For a finite set `S` of finite places, `semilocalAt F n S x` is the adelic matrix with component
`x v` at each `v ∈ S` and the identity at every other place, and `blockSemilocal S y` is its
two-block version. For a section `φ` whose normalized compact Levi slices lie in the product
span of two finite realizations, `semilocalSlice` is the tensor of the two realizations that
represents the twisted Levi slice of `φ` at `blockSemilocal S y * k₀`. It is covariant for the
local Levi action at each place of `S` and right invariant under a compact open subgroup at each
place of `S`. -/

noncomputable section

open scoped TensorProduct Classical

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein.Semilocal

open Automorphic AdelicBlockParabolic FiniteAdelicGL FiniteTensor NumberField PrimitiveAdelicHeight
  Shahidi Oneplace

universe u w

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "B" => blockShape r t
local notation "Bv" => Shahidi.UnramifiedSection.shape r t
local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))

section Geometry

variable (F) in
/-- The finite adelic matrix with component `x v` at each place `v ∈ S` and the identity at every
other finite place. -/
def finiteAt (n : ℕ) (S : Finset (FinitePlace F)) (x : ∀ v : S, FiniteLocalGL F n v.1) :
    FiniteAdelicGL F n :=
  FiniteAdelicGL.fromRestrictedProduct F n
    (⟨fun w => if h : w ∈ S then x ⟨w, h⟩ else 1, by
      refine Filter.eventually_cofinite.mpr (S.finite_toSet.subset fun w hw => ?_)
      by_contra h
      simp only [Finset.mem_coe] at h
      exact hw (by simp only [h, ↓reduceDIte]; exact (localIntegral F n w).one_mem)⟩ :
      LocalRestrictedProduct F n)

variable (F) in
/-- The adelic matrix with component `x v` at each place `v ∈ S` and the identity at every
other place. -/
def semilocalAt (n : ℕ) (S : Finset (FinitePlace F)) (x : ∀ v : S, FiniteLocalGL F n v.1) :
    AdelicGL F n :=
  AdelicGL.ofFinite F n (finiteAt F n S x)

theorem localProjection_finiteAt (n : ℕ) (S : Finset (FinitePlace F))
    (x : ∀ v : S, FiniteLocalGL F n v.1) (v : S) :
    FiniteAdelicGL.localProjection F n v.1 (finiteAt F n S x) = x v := by
  refine (localProjection_fromRestrictedProduct F n _ v.1).trans ?_
  change (if h : v.1 ∈ S then x ⟨v.1, h⟩ else 1) = x v
  simp [v.2]

theorem localProjection_finiteAt_of_notMem (n : ℕ) (S : Finset (FinitePlace F))
    (x : ∀ v : S, FiniteLocalGL F n v.1) {w : FinitePlace F} (hw : w ∉ S) :
    FiniteAdelicGL.localProjection F n w (finiteAt F n S x) = 1 := by
  refine (localProjection_fromRestrictedProduct F n _ w).trans ?_
  change (if h : w ∈ S then x ⟨w, h⟩ else 1) = (1 : FiniteLocalGL F n w)
  simp [hw]

theorem comp_semilocalAt (n : ℕ) (S : Finset (FinitePlace F))
    (x : ∀ v : S, FiniteLocalGL F n v.1) (v : S) :
    comp F n v.1 (semilocalAt F n S x) = x v := by
  change FiniteAdelicGL.localProjection F n v.1
    (AdelicGL.finite F n (AdelicGL.ofFinite F n (finiteAt F n S x))) = x v
  rw [RankinSelbergGlobal.LocalPointFactorization.finite_ofFinite, localProjection_finiteAt]

theorem comp_semilocalAt_of_notMem (n : ℕ) (S : Finset (FinitePlace F))
    (x : ∀ v : S, FiniteLocalGL F n v.1) {w : FinitePlace F} (hw : w ∉ S) :
    comp F n w (semilocalAt F n S x) = 1 := by
  change FiniteAdelicGL.localProjection F n w
    (AdelicGL.finite F n (AdelicGL.ofFinite F n (finiteAt F n S x))) = 1
  rw [RankinSelbergGlobal.LocalPointFactorization.finite_ofFinite,
    localProjection_finiteAt_of_notMem n S x hw]

theorem infinite_semilocalAt (n : ℕ) (S : Finset (FinitePlace F))
    (x : ∀ v : S, FiniteLocalGL F n v.1) :
    AdelicGL.infinite F n (semilocalAt F n S x) = 1 :=
  RankinSelbergGlobal.LocalPointFactorization.infinite_ofFinite F n _

/-- Two adelic matrices with the same components at the places of `S`, trivial elsewhere, are
equal. -/
private theorem semilocal_ext {n : ℕ} (S : Finset (FinitePlace F)) {g h : AdelicGL F n}
    (hinf : AdelicGL.infinite F n g = AdelicGL.infinite F n h)
    (hS : ∀ v : S, comp F n v.1 g = comp F n v.1 h)
    (hout : ∀ w ∉ S, comp F n w g = comp F n w h) : g = h := by
  refine adelic_ext hinf fun w => ?_
  by_cases hw : w ∈ S
  · exact hS ⟨w, hw⟩
  · exact hout w hw

theorem semilocalAt_mul (n : ℕ) (S : Finset (FinitePlace F))
    (x y : ∀ v : S, FiniteLocalGL F n v.1) :
    semilocalAt F n S (x * y) = semilocalAt F n S x * semilocalAt F n S y := by
  refine semilocal_ext S ?_ (fun v => ?_) (fun w hw => ?_)
  · rw [map_mul, infinite_semilocalAt, infinite_semilocalAt, infinite_semilocalAt, mul_one]
  · rw [map_mul, comp_semilocalAt, comp_semilocalAt, comp_semilocalAt, Pi.mul_apply]
  · rw [map_mul, comp_semilocalAt_of_notMem n S _ hw, comp_semilocalAt_of_notMem n S _ hw,
      comp_semilocalAt_of_notMem n S _ hw, mul_one]

theorem semilocalAt_one (n : ℕ) (S : Finset (FinitePlace F)) :
    semilocalAt F n S 1 = 1 := by
  refine semilocal_ext S ?_ (fun v => ?_) (fun w hw => ?_)
  · rw [infinite_semilocalAt, map_one]
  · rw [comp_semilocalAt, map_one, Pi.one_apply]
  · rw [comp_semilocalAt_of_notMem n S _ hw, map_one]

theorem semilocalAt_mulSingle (n : ℕ) (S : Finset (FinitePlace F)) (v : S)
    (x : FiniteLocalGL F n v.1) :
    semilocalAt F n S (Pi.mulSingle v x) = adelicAt F n v.1 x := by
  refine semilocal_ext S ?_ (fun w => ?_) (fun w hw => ?_)
  · rw [infinite_semilocalAt, infinite_adelicAt]
  · rw [comp_semilocalAt]
    by_cases hw : w = v
    · subst hw
      rw [Pi.mulSingle_eq_same, comp_adelicAt]
    · rw [Pi.mulSingle_eq_of_ne hw, comp_adelicAt_of_ne n (fun h => hw (Subtype.ext h))]
  · have hne : w ≠ v.1 := fun h => hw (h ▸ v.2)
    rw [comp_semilocalAt_of_notMem n S _ hw, comp_adelicAt_of_ne n hne]

theorem semilocalAt_update_mul_left (n : ℕ) (S : Finset (FinitePlace F))
    (x : ∀ v : S, FiniteLocalGL F n v.1) (v : S) (p : FiniteLocalGL F n v.1) :
    semilocalAt F n S (Function.update x v (p * x v)) =
      adelicAt F n v.1 p * semilocalAt F n S x := by
  classical
  have h : Function.update x v (p * x v) = Pi.mulSingle v p * x := by
    funext w
    by_cases hw : w = v
    · subst hw
      rw [Function.update_self, Pi.mul_apply, Pi.mulSingle_eq_same]
    · rw [Function.update_of_ne hw, Pi.mul_apply, Pi.mulSingle_eq_of_ne hw, one_mul]
  rw [h, semilocalAt_mul, semilocalAt_mulSingle]

theorem semilocalAt_update_mul_right (n : ℕ) (S : Finset (FinitePlace F))
    (x : ∀ v : S, FiniteLocalGL F n v.1) (v : S) (j : FiniteLocalGL F n v.1) :
    semilocalAt F n S (Function.update x v (x v * j)) =
      semilocalAt F n S x * adelicAt F n v.1 j := by
  classical
  have h : Function.update x v (x v * j) = x * Pi.mulSingle v j := by
    funext w
    by_cases hw : w = v
    · subst hw
      rw [Function.update_self, Pi.mul_apply, Pi.mulSingle_eq_same]
    · rw [Function.update_of_ne hw, Pi.mul_apply, Pi.mulSingle_eq_of_ne hw, mul_one]
  rw [h, semilocalAt_mul, semilocalAt_mulSingle]

theorem semilocalAt_mem_standardCompact (n : ℕ) (S : Finset (FinitePlace F))
    (x : ∀ v : S, FiniteLocalGL F n v.1) (hx : ∀ v, x v ∈ localIntegral F n v.1) :
    semilocalAt F n S x ∈ standardCompact F n := by
  rw [mem_standardCompact_iff]
  refine ⟨?_, ?_⟩
  · rw [infinite_semilocalAt]
    exact one_mem _
  · change AdelicGL.finite F n (AdelicGL.ofFinite F n (finiteAt F n S x)) ∈ _
    rw [RankinSelbergGlobal.LocalPointFactorization.finite_ofFinite,
      FiniteAdelicGL.mem_standardIntegral_iff_local]
    intro w
    by_cases hw : w ∈ S
    · rw [localProjection_finiteAt n S x ⟨w, hw⟩]
      exact hx ⟨w, hw⟩
    · rw [localProjection_finiteAt_of_notMem n S x hw]
      exact (localIntegral F n w).one_mem

/-- An adelic matrix with trivial components at the places of `S` commutes with every matrix
supported at `S`. -/
theorem commute_semilocalAt {n : ℕ} (S : Finset (FinitePlace F)) {g : AdelicGL F n}
    (hg : ∀ v ∈ S, comp F n v g = 1) (x : ∀ v : S, FiniteLocalGL F n v.1) :
    Commute g (semilocalAt F n S x) := by
  refine semilocal_ext S ?_ (fun v => ?_) (fun w hw => ?_)
  · rw [map_mul, map_mul, infinite_semilocalAt, mul_one, one_mul]
  · rw [map_mul, map_mul, hg v.1 v.2, one_mul, mul_one]
  · rw [map_mul, map_mul, comp_semilocalAt_of_notMem n S _ hw, mul_one, one_mul]

variable (r t) in
/-- The adelic matrix of size `r + t + 2` with component `y v ∈ GL_((r+1)+(t+1))(F_v)` at each
`v ∈ S` and the identity at every other place. -/
abbrev blockSemilocal (S : Finset (FinitePlace F)) (y : ∀ v : S, FiniteLocalGL F Nv v.1) :
    AdelicGL F N :=
  semilocalAt F N S fun v => GeneralLinear.reindex (blockEquiv r t) (y v)

theorem comp_blockSemilocal (S : Finset (FinitePlace F)) (y : ∀ v : S, FiniteLocalGL F Nv v.1)
    (v : S) :
    comp F N v.1 (blockSemilocal r t S y) = GeneralLinear.reindex (blockEquiv r t) (y v) :=
  comp_semilocalAt N S _ v

theorem blockSemilocal_mul (S : Finset (FinitePlace F)) (x y : ∀ v : S, FiniteLocalGL F Nv v.1) :
    blockSemilocal r t S (x * y) = blockSemilocal r t S x * blockSemilocal r t S y := by
  rw [blockSemilocal, blockSemilocal, blockSemilocal, ← semilocalAt_mul]
  congr 1
  funext v
  exact map_mul _ (x v) (y v)

theorem blockSemilocal_update_mul_left (S : Finset (FinitePlace F))
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) (v : S) (p : FiniteLocalGL F Nv v.1) :
    blockSemilocal r t S (Function.update y v (p * y v)) =
      blockAt F r t v.1 p * blockSemilocal r t S y := by
  classical
  have h : (fun w => GeneralLinear.reindex (blockEquiv r t) (Function.update y v (p * y v) w)) =
      Function.update (fun w => GeneralLinear.reindex (blockEquiv r t) (y w)) v
        (GeneralLinear.reindex (blockEquiv r t) p *
          (fun w => GeneralLinear.reindex (blockEquiv r t) (y w)) v) := by
    funext w
    by_cases hw : w = v
    · subst hw
      rw [Function.update_self, Function.update_self, map_mul]
    · rw [Function.update_of_ne hw, Function.update_of_ne hw]
  rw [blockSemilocal, h, semilocalAt_update_mul_left]

theorem blockSemilocal_update_mul_right (S : Finset (FinitePlace F))
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) (v : S) (j : FiniteLocalGL F Nv v.1) :
    blockSemilocal r t S (Function.update y v (y v * j)) =
      blockSemilocal r t S y * blockAt F r t v.1 j := by
  classical
  have h : (fun w => GeneralLinear.reindex (blockEquiv r t) (Function.update y v (y v * j) w)) =
      Function.update (fun w => GeneralLinear.reindex (blockEquiv r t) (y w)) v
        ((fun w => GeneralLinear.reindex (blockEquiv r t) (y w)) v *
          GeneralLinear.reindex (blockEquiv r t) j) := by
    funext w
    by_cases hw : w = v
    · subst hw
      rw [Function.update_self, Function.update_self, map_mul]
    · rw [Function.update_of_ne hw, Function.update_of_ne hw]
  rw [blockSemilocal, h, semilocalAt_update_mul_right]

theorem blockSemilocal_mem_standardCompact (S : Finset (FinitePlace F))
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) (hy : ∀ v, y v ∈ localIntegral F Nv v.1) :
    blockSemilocal r t S y ∈ standardCompact F N := by
  apply semilocalAt_mem_standardCompact
  intro v
  obtain ⟨h, hi⟩ := (FiniteAdelicGL.mem_localIntegral F Nv v.1 (y v)).mp (hy v)
  apply (FiniteAdelicGL.mem_localIntegral F N v.1 _).mpr
  refine ⟨fun i j => h _ _, fun i j => ?_⟩
  rw [← map_inv]
  exact hi _ _

private theorem adelicAt_comp_mem_parabolic' {n : ℕ} (C : GeneralLinear.BlockShape n)
    (v : FinitePlace F) (p : Full F C) :
    adelicAt F n v (comp F n v p.val) ∈ C.parabolic (Adeles F) := by
  rw [GeneralLinear.BlockShape.mem_parabolic_iff]
  intro i j a b hji
  apply adelicAt_apply_eq_zero
  · intro he
    exact (ne_of_gt hji) (congrArg Sigma.fst (C.indexEquiv.injective he))
  · have h := (C.mem_parabolic_iff _ _).mp p.property i j a b hji
    rw [comp_eq_map]
    change finiteProjection F v (p.val (C.index i a) (C.index j b)) = 0
    rw [h, map_zero]

/-- In the adelic Iwasawa decomposition, both factors can be taken trivial at every place of a
finite set at which the input matrix is trivial. -/
theorem exists_parabolic_compact_away_finset (S : Finset (FinitePlace F)) (h : AdelicGL F N)
    (hh : ∀ v ∈ S, comp F N v h = 1) :
    ∃ (p : Full F B) (k : standardCompact F N),
      (∀ v ∈ S, comp F N v p.val = 1) ∧ (∀ v ∈ S, comp F N v k.val = 1) ∧ p.val * k.val = h := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨p, k, hk, hpk⟩ := exists_parabolic_factor' F r t h
    exact ⟨p, ⟨k, hk⟩, fun v hv => absurd hv (Finset.notMem_empty v),
      fun v hv => absurd hv (Finset.notMem_empty v), hpk⟩
  | insert a S ha ih =>
    obtain ⟨p, k, hp, hk, hpk⟩ := ih fun v hv => hh v (Finset.mem_insert_of_mem hv)
    have hha : comp F N a h = 1 := hh a (Finset.mem_insert_self a S)
    let erase (g : AdelicGL F N) := g * (adelicAt F N a (comp F N a g))⁻¹
    have herase (g : AdelicGL F N) : comp F N a (erase g) = 1 := by
      change comp F N a (g * (adelicAt F N a (comp F N a g))⁻¹) = 1
      rw [map_mul, map_inv, comp_adelicAt, mul_inv_cancel]
    have herase_ne (g : AdelicGL F N) {w : FinitePlace F} (hw : w ≠ a) :
        comp F N w (erase g) = comp F N w g := by
      change comp F N w (g * (adelicAt F N a (comp F N a g))⁻¹) = _
      rw [map_mul, map_inv, comp_adelicAt_of_ne N hw, inv_one, mul_one]
    have hp' : erase p.val ∈ (B).parabolic (Adeles F) :=
      mul_mem p.property (inv_mem (adelicAt_comp_mem_parabolic' B a p))
    have hk' : erase k.val ∈ standardCompact F N := mul_mem k.property (inv_mem
      (adelicAt_mem_standardCompact a (comp_mem_localIntegral_of_mem_standardCompact a k.property)))
    refine ⟨⟨erase p.val, hp'⟩, ⟨erase k.val, hk'⟩, fun v hv => ?_, fun v hv => ?_, ?_⟩
    · by_cases hva : v = a
      · subst hva
        exact herase _
      · rw [herase_ne _ hva]
        exact hp v ((Finset.mem_insert.mp hv).resolve_left hva)
    · by_cases hva : v = a
      · subst hva
        exact herase _
      · change comp F N v (erase k.val) = 1
        rw [herase_ne _ hva]
        exact hk v ((Finset.mem_insert.mp hv).resolve_left hva)
    · apply adelic_ext
      · change AdelicGL.infinite F N (erase p.val * erase k.val) = _
        simpa only [erase, map_mul, map_inv, infinite_adelicAt, inv_one, mul_one] using
          congrArg (AdelicGL.infinite F N) hpk
      · intro w
        change comp F N w (erase p.val * erase k.val) = _
        by_cases hw : w = a
        · subst w
          rw [map_mul, herase, herase, one_mul, hha]
        · rw [map_mul, herase_ne _ hw, herase_ne _ hw, ← map_mul, hpk]

end Geometry

section Slice

private local instance (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (C : FiniteRealization F n) : AddCommGroup C.Space :=
  Submodule.addCommGroup _

variable (C₁ : FiniteRealization F (r + 1)) (C₂ : FiniteRealization F (t + 1))

/-- `z` represents the twisted Levi slice of `φ` at `g`: for every adelic Levi element `M`,
`twisted φ s (M g) = levFactor s M · (z evaluated at M)`. -/
def RepresentsSlice (φ : AdelicGL F N → ℂ) (s : ℂ) (g : AdelicGL F N)
    (z : ⨂[ℂ] i, pairCarrier C₁.Space C₂.Space i) : Prop :=
  ∀ M : FullLevi F B,
    twisted (r := r) (t := t) φ s ((B).leviEmbedding (Adeles F) M * g) =
      levFactor s M * finiteSliceEvaluation C₁ C₂ z M

variable {C₁ C₂}

private theorem levFactor_ne_zero' (s : ℂ) (M : FullLevi F B) : levFactor s M ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (Complex.exp_ne_zero _)

theorem RepresentsSlice.unique {φ : AdelicGL F N → ℂ} {s : ℂ} {g : AdelicGL F N}
    {z z' : ⨂[ℂ] i, pairCarrier C₁.Space C₂.Space i}
    (hz : RepresentsSlice C₁ C₂ φ s g z) (hz' : RepresentsSlice C₁ C₂ φ s g z') : z = z' := by
  apply finiteSliceEvaluation_injective C₁ C₂
  funext M
  exact mul_left_cancel₀ (levFactor_ne_zero' s M) ((hz M).symm.trans (hz' M))

theorem RepresentsSlice.congr_point {φ : AdelicGL F N → ℂ} {s : ℂ} {g g' : AdelicGL F N}
    {z : ⨂[ℂ] i, pairCarrier C₁.Space C₂.Space i} (hz : RepresentsSlice C₁ C₂ φ s g z)
    (h : g = g') : RepresentsSlice C₁ C₂ φ s g' z :=
  h ▸ hz

theorem RepresentsSlice.mul_right {φ : AdelicGL F N → ℂ} {s : ℂ} {g c : AdelicGL F N}
    {z : ⨂[ℂ] i, pairCarrier C₁.Space C₂.Space i}
    (hc : ∀ x, twisted (r := r) (t := t) φ s (x * c) = twisted (r := r) (t := t) φ s x)
    (hz : RepresentsSlice C₁ C₂ φ s g z) : RepresentsSlice C₁ C₂ φ s (g * c) z := fun M =>
  (congrArg (twisted (r := r) (t := t) φ s) (mul_assoc _ g c).symm).trans ((hc _).trans (hz M))

set_option maxHeartbeats 600000 in
theorem exists_representsSlice_compact {φ : AdelicGL F N → ℂ}
    (hspan : HasFiniteSliceSpan C₁ C₂ φ) (s : ℂ) (k : standardCompact F N) :
    ∃ z, RepresentsSlice C₁ C₂ φ s k.val z := by
  have hm := hspan k
  rw [← finiteSliceEvaluation_range C₁ C₂] at hm
  obtain ⟨z, hz⟩ := hm
  refine ⟨z, fun M => ?_⟩
  let a := ((AdelicBlockDeterminantCharacter.leviHalfCharacter F B M : ℂˣ) : ℂ)
  let b := Complex.exp (s / ((N : ℕ) : ℂ) *
    (Real.log ((AdelicBlockDeterminantCharacter.leviCharacter F B M : NNReal) : ℝ) : ℂ))
  let g := (B).leviEmbedding (Adeles F) M * k.val
  have e : finiteSliceEvaluation C₁ C₂ z M = a⁻¹ * φ g := congrFun hz M
  have hb : heightPower F r t s g = b := heightPower_levi_mul s M k.val k.property
  have hscale (a b c : ℂ) (ha : a ≠ 0) : c * b = (a * b) * (a⁻¹ * c) := by
    rw [mul_comm a b, mul_assoc, mul_inv_cancel_left₀ ha, mul_comm b c]
  calc
    _ = φ g * b := congrArg (φ g * ·) hb
    _ = (a * b) * (a⁻¹ * φ g) := hscale a b (φ g) (Units.ne_zero _)
    _ = _ := congrArg ((a * b) * ·) e.symm

variable [CompactSpace (AdeleQuotient F)]
variable {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}

set_option maxHeartbeats 600000 in
/-- Left translation by a local parabolic element at `v` acts on the represented slice by the
local Levi action at `v`, weighted by `levFactor`. -/
theorem RepresentsSlice.blockAt_parabolic {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    {s : ℂ} {g : AdelicGL F N} {z : ⨂[ℂ] i, pairCarrier C₁.Space C₂.Space i}
    (hz : RepresentsSlice C₁ C₂ φ s g z) (v : FinitePlace F)
    (p : (Bv).parabolic (FiniteCompletion F v)) :
    RepresentsSlice C₁ C₂ φ s (blockAt F r t v p.val * g)
      (levFactor s (localLevi F r t v ((Bv).leviProjection (FiniteCompletion F v) p 0)
          ((Bv).leviProjection (FiniteCompletion F v) p 1)) •
        finiteSliceAction C₁ C₂ v ((Bv).leviProjection (FiniteCompletion F v) p) z) := by
  intro M
  let l := (Bv).leviProjection (FiniteCompletion F v) p
  let q := localLevi F r t v (l 0) (l 1)
  let c := levFactor s q
  let w := finiteSliceAction C₁ C₂ v l z
  let E := finiteSliceEvaluation C₁ C₂
  have e : E (c • w) M = c * E w M := congrFun (E.map_smul c w) M
  calc
    _ = twisted (r := r) (t := t) φ s ((B).leviEmbedding (Adeles F) (M * q) * g) :=
      twisted_levi_blockAt_parabolic hφ s v M p g
    _ = levFactor s (M * q) * E z (M * q) := hz (M * q)
    _ = (levFactor s M * c) * E w M :=
      congrArg₂ (· * ·) (levFactor_mul s M q) (finiteSliceEvaluation_action C₁ C₂ v l z M).symm
    _ = levFactor s M * (c * E w M) := mul_assoc _ _ _
    _ = levFactor s M * E (c • w) M := congrArg (levFactor s M * ·) e.symm

variable (S : Finset (FinitePlace F))

set_option maxHeartbeats 800000 in
theorem exists_semilocalSlice {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan C₁ C₂ φ) (s : ℂ) (k₀ : standardCompact F N)
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) :
    ∃ z, RepresentsSlice C₁ C₂ φ s (blockSemilocal r t S y * k₀.val) z := by
  classical
  choose p k hy using fun v : S => FiniteAdelicGL.exists_local_parabolic_mul_integral F Bv v.1 (y v)
  let kv : ∀ v : S, FiniteLocalGL F Nv v.1 := fun v => (k v).val
  let κ : standardCompact F N := ⟨blockSemilocal r t S kv * k₀.val,
    mul_mem (blockSemilocal_mem_standardCompact S kv fun v => (k v).property) k₀.property⟩
  obtain ⟨z₀, hz₀⟩ := exists_representsSlice_compact hspan s κ
  let pB (C : Finset S) (v : S) : FiniteLocalGL F Nv v.1 := if v ∈ C then (p v).val else 1
  have hstep : ∀ C : Finset S, ∃ z, RepresentsSlice C₁ C₂ φ s
      (blockSemilocal r t S (pB C) * κ.val) z := by
    intro C
    induction C using Finset.induction_on with
    | empty =>
      have h1 : pB ∅ = 1 := by
        funext v
        simp [pB]
      refine ⟨z₀, ?_⟩
      rw [h1, blockSemilocal, show (fun v : S => GeneralLinear.reindex (blockEquiv r t)
        ((1 : ∀ v : S, FiniteLocalGL F Nv v.1) v)) = 1 from funext fun v => map_one _,
        semilocalAt_one, one_mul]
      exact hz₀
    | insert a C ha ih =>
      obtain ⟨z, hz⟩ := ih
      have harg : pB (insert a C) = Function.update (pB C) a ((p a).val * pB C a) := by
        funext v
        by_cases hv : v = a
        · subst hv
          simp [pB, ha]
        · simp [pB, hv]
      rw [harg, blockSemilocal_update_mul_left S (pB C) a (p a).val, mul_assoc]
      exact ⟨_, hz.blockAt_parabolic hφ a.1 (p a)⟩
  obtain ⟨z, hz⟩ := hstep Finset.univ
  refine ⟨z, ?_⟩
  have hp : pB Finset.univ = fun v => (p v).val := by
    funext v
    simp [pB]
  have hyk : y = (fun v => (p v).val) * kv := by
    funext v
    exact hy v
  rw [hp] at hz
  rw [hyk, blockSemilocal_mul, mul_assoc]
  exact hz

/-- The tensor representing the twisted Levi slice of `φ` at `blockSemilocal S y * k₀`. -/
def semilocalSlice {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan C₁ C₂ φ) (s : ℂ) (k₀ : standardCompact F N)
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) : ⨂[ℂ] i, pairCarrier C₁.Space C₂.Space i :=
  (exists_semilocalSlice S hφ hspan s k₀ y).choose

theorem semilocalSlice_spec {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan C₁ C₂ φ) (s : ℂ) (k₀ : standardCompact F N)
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) :
    RepresentsSlice C₁ C₂ φ s (blockSemilocal r t S y * k₀.val)
      (semilocalSlice S hφ hspan s k₀ y) :=
  (exists_semilocalSlice S hφ hspan s k₀ y).choose_spec

set_option maxHeartbeats 600000 in
theorem semilocalSlice_covariant {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan C₁ C₂ φ) (s : ℂ) (k₀ : standardCompact F N)
    (v : S) (p : (Bv).parabolic (FiniteCompletion F v.1))
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) :
    semilocalSlice S hφ hspan s k₀ (Function.update y v (p.val * y v)) =
      levFactor s (localLevi F r t v.1 ((Bv).leviProjection (FiniteCompletion F v.1) p 0)
          ((Bv).leviProjection (FiniteCompletion F v.1) p 1)) •
        finiteSliceAction C₁ C₂ v.1 ((Bv).leviProjection (FiniteCompletion F v.1) p)
          (semilocalSlice S hφ hspan s k₀ y) := by
  have e : blockAt F r t v.1 p.val * (blockSemilocal r t S y * k₀.val) =
      blockSemilocal r t S (Function.update y v (p.val * y v)) * k₀.val := by
    rw [blockSemilocal_update_mul_left S y v p.val, mul_assoc]
  exact (semilocalSlice_spec S hφ hspan s k₀ (Function.update y v (p.val * y v))).unique
    (((semilocalSlice_spec S hφ hspan s k₀ y).blockAt_parabolic hφ v.1 p).congr_point e)

set_option maxHeartbeats 600000 in
/-- The finite adelic stabilizer of the section gives, at each place of `S`, a compact open
subgroup under which the semilocal slice is right invariant in that variable. -/
theorem semilocalSlice_right_invariant {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan C₁ C₂ φ) (s : ℂ) (k₀ : standardCompact F N)
    (hk₀ : ∀ v ∈ S, comp F N v k₀.val = 1) :
    ∃ J : ∀ v : S, OpenSubgroup (FiniteLocalGL F Nv v.1),
      (∀ v, ∀ j ∈ J v, j ∈ FiniteAdelicGL.localIntegral F Nv v.1) ∧
      ∀ v, ∀ j ∈ J v, ∀ y : ∀ v : S, FiniteLocalGL F Nv v.1,
        semilocalSlice S hφ hspan s k₀ (Function.update y v (y v * j)) =
          semilocalSlice S hφ hspan s k₀ y := by
  obtain ⟨J₀, hJ₀⟩ := hφ.2.1
  let ιf (v : FinitePlace F) := (FiniteAdelicGL.localInclusion F N v).toMonoidHom.comp
    (GeneralLinear.reindex (R := FiniteCompletion F v) (blockEquiv r t)).toMonoidHom
  have hιf (v : FinitePlace F) : Continuous (ιf v) :=
    (FiniteAdelicGL.localInclusion F N v).continuous.comp
      (GeneralLinear.reindexContinuous (R := FiniteCompletion F v) (blockEquiv r t)).continuous
  let J (v : S) : OpenSubgroup (FiniteLocalGL F Nv v.1) :=
    J₀.comap (ιf v.1) (hιf v.1) ⊓ FiniteAdelicGL.localIntegral F Nv v.1
  refine ⟨J, fun v j hj => hj.2, fun v j hj y => ?_⟩
  have hjJ₀ : ιf v.1 j ∈ J₀ := hj.1
  have hint : j ∈ FiniteAdelicGL.localIntegral F Nv v.1 := hj.2
  have hb : blockAt F r t v.1 j ∈ standardCompact F N :=
    adelicAt_mem_standardCompact v.1 (by
      obtain ⟨h, hi⟩ := (FiniteAdelicGL.mem_localIntegral F Nv v.1 j).mp hint
      apply (FiniteAdelicGL.mem_localIntegral F N v.1 _).mpr
      refine ⟨fun i j => h _ _, fun i j => ?_⟩
      rw [← map_inv]
      exact hi _ _)
  have hinv (x : AdelicGL F N) :
      twisted (r := r) (t := t) φ s (x * blockAt F r t v.1 j) =
        twisted (r := r) (t := t) φ s x :=
    congrArg₂ (· * ·) (hJ₀ (⟨ιf v.1 j, hjJ₀⟩ : J₀) x)
      (heightPower_mul_compact (r := r) (t := t) s x (blockAt F r t v.1 j) hb)
  have hcomm : blockAt F r t v.1 j * k₀.val = k₀.val * blockAt F r t v.1 j :=
    (commute_adelicAt v.1 (hk₀ v.1 v.2) _).eq.symm
  have e : blockSemilocal r t S y * k₀.val * blockAt F r t v.1 j =
      blockSemilocal r t S (Function.update y v (y v * j)) * k₀.val := by
    rw [blockSemilocal_update_mul_right S y v j, mul_assoc, mul_assoc, hcomm]
  exact (semilocalSlice_spec S hφ hspan s k₀ (Function.update y v (y v * j))).unique
    (((semilocalSlice_spec S hφ hspan s k₀ y).mul_right hinv).congr_point e)

end Slice

end Langlands.Global.CuspidalPairEisenstein.Semilocal
