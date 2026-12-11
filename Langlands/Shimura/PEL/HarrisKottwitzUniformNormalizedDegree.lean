import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalNormalizedDegree
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalSourceResidues

/-! # A normalized degree index independent of the prime -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace Langlands.AbelianScheme.Tate

local notation "nMul[" n ", " M "]" => AddMonoidHom.range (n • AddMonoidHom.id M)

section Comparison

variable {L M Z Z' : Type*} [AddCommGroup L] [AddCommGroup M] [AddCommGroup Z]
  [AddCommGroup Z']

/-- Two pairings related by an additive map `ι` that is bijective modulo `n`, and whose
divisibility by `n` conditions correspond, have right radicals modulo `n` of the same size. -/
theorem natCard_rightRadicalMod_eq_of_comparison (β : L → L → Z) (ψ : M → M → Z')
    (ι : L →+ M) (c : Z →+ Z') (n : ℕ)
    (hc : ∀ x y, ψ (ι x) (ι y) = c (β x y))
    (hadd : ∀ w y y', ψ w (y + y') = ψ w y + ψ w y')
    (hsurj : ∀ w : M, ∃ y : L, ∃ w' : M, w = ι y + n • w')
    (hinj : ∀ (x : L) (w : M), ι x = n • w → ∃ x' : L, n • x' = x)
    (hdiv : ∀ z : Z, (∃ t : Z', n • t = c z) → ∃ t : Z, n • t = z)
    (hext : ∀ y : L, (∀ x : L, ∃ t : Z, n • t = β x y) →
      ∀ w : M, ∃ t : Z', n • t = ψ w (ι y)) :
    Nat.card (RightRadicalMod β n) = Nat.card (RightRadicalMod ψ n) := by
  have hιn : nMul[n, L] ≤ (nMul[n, M]).comap ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ι x, by simp⟩
  let q : L ⧸ nMul[n, L] →+ M ⧸ nMul[n, M] := QuotientAddGroup.map _ _ ι hιn
  have hq : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff] at ha
    obtain ⟨w, hw⟩ := ha
    obtain ⟨x', hx'⟩ := hinj x w (by simpa using hw.symm)
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨x', by simpa using hx'⟩
  let F : RightRadicalMod β n → RightRadicalMod ψ n := fun y =>
    ⟨q y.1, by
      obtain ⟨y₀, hy₀, hrad⟩ := y.2
      exact ⟨ι y₀, by rw [← hy₀, QuotientAddGroup.map_mk], hext y₀ hrad⟩⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨fun a b hab => Subtype.ext (hq ?_), fun w => ?_⟩)
  · exact congrArg Subtype.val hab
  · obtain ⟨w₀, hw₀, hrad⟩ := w.2
    obtain ⟨y, w', hyw⟩ := hsurj w₀
    let ψa (x : M) : M →+ Z' := AddMonoidHom.mk' (ψ x) (hadd x)
    refine ⟨⟨QuotientAddGroup.mk y, y, rfl, fun x => hdiv _ ?_⟩, Subtype.ext ?_⟩
    · obtain ⟨t, ht⟩ := hrad (ι x)
      refine ⟨t - ψ (ι x) w', ?_⟩
      rw [← hc, smul_sub, ht, hyw]
      change ψa (ι x) (ι y + n • w') - n • ψa (ι x) w' = ψa (ι x) (ι y)
      rw [_root_.map_add, _root_.map_nsmul, add_sub_cancel_right]
    · change q (QuotientAddGroup.mk y) = w.1
      rw [QuotientAddGroup.map_mk, ← hw₀, hyw, QuotientAddGroup.eq]
      exact ⟨w', by simp⟩

end Comparison

section Integer

variable {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]

/-- For a nondegenerate integer form, a fixed positive multiple of every linear functional is
represented by the form. -/
theorem exists_pos_forall_exists_eq_mul (β : LinearMap.BilinForm ℤ L) (hβ : β.Nondegenerate) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ φ : L →ₗ[ℤ] ℤ, ∃ y : L, ∀ x, β x y = n₀ * φ x := by
  classical
  let b := Module.finBasis ℤ L
  let G := LinearMap.BilinForm.toMatrix b β
  have hdet : G.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hβ
  refine ⟨G.det.natAbs, Int.natAbs_pos.2 hdet, fun φ => ?_⟩
  let Φ : Fin (Module.finrank ℤ L) → ℤ := fun i => φ (b i)
  let Y : Fin (Module.finrank ℤ L) → ℤ := G.det.sign • (G.adjugate.mulVec Φ)
  have hGY : G.mulVec Y = (G.det.natAbs : ℤ) • Φ := by
    simp only [Y, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, Int.sign_mul_self_eq_natAbs]
  refine ⟨b.equivFun.symm Y, fun x => ?_⟩
  have hflip : LinearMap.flip β (b.equivFun.symm Y) = (G.det.natAbs : ℤ) • φ := by
    refine b.ext fun i => ?_
    have h1 := congrFun hGY i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    rw [LinearMap.flip_apply, Module.Basis.equivFun_symm_apply, _root_.map_sum,
      LinearMap.smul_apply, smul_eq_mul]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h1
    simp only [G, LinearMap.BilinForm.toMatrix_apply, LinearMap.map_smul, smul_eq_mul, mul_comm]
  have := LinearMap.congr_fun hflip x
  rwa [LinearMap.flip_apply, LinearMap.smul_apply, smul_eq_mul] at this

/-- For a nondegenerate integer form, multiplication by `c` identifies the right radicals modulo
`n₀` and modulo `c n₀` once `n₀` times every linear functional is represented by the form. -/
theorem natCard_rightRadicalMod_mul_eq (β : LinearMap.BilinForm ℤ L) (hβ : β.Nondegenerate)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (hrep : ∀ φ : L →ₗ[ℤ] ℤ, ∃ y : L, ∀ x, β x y = n₀ * φ x)
    {c : ℕ} (hc : 0 < c) :
    Nat.card (RightRadicalMod (fun x y : L => β x y) (c * n₀)) =
      Nat.card (RightRadicalMod (fun x y : L => β x y) n₀) := by
  have hcz : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  have hnz : ((c * n₀ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hc hn₀).ne'
  have hcancel {u v : L} (h : c • u = c • v) : u = v := by
    rw [← Nat.cast_smul_eq_nsmul ℤ c u, ← Nat.cast_smul_eq_nsmul ℤ c v] at h
    exact smul_right_injective L hcz h
  have hle : nMul[n₀, L] ≤ (nMul[c * n₀, L]).comap (c • AddMonoidHom.id L) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, by simp [mul_smul, smul_comm c n₀]⟩
  let q : L ⧸ nMul[n₀, L] →+ L ⧸ nMul[c * n₀, L] :=
    QuotientAddGroup.map _ _ (c • AddMonoidHom.id L) hle
  have hq : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff] at ha
    obtain ⟨w, hw⟩ := ha
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨w, ?_⟩
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply] at hw ⊢
    exact hcancel (by rw [← hw, mul_smul, smul_comm c n₀])
  let F : RightRadicalMod (fun x y : L => β x y) n₀ →
      RightRadicalMod (fun x y : L => β x y) (c * n₀) := fun y =>
    ⟨q y.1, by
      obtain ⟨y₀, hy₀, hrad⟩ := y.2
      refine ⟨c • y₀, by rw [← hy₀, QuotientAddGroup.map_mk]; rfl, fun x => ?_⟩
      obtain ⟨t, ht⟩ := hrad x
      refine ⟨t, ?_⟩
      have ht' : n₀ • t = β x y₀ := ht
      show (c * n₀) • t = β x (c • y₀)
      rw [_root_.map_nsmul, ← ht', smul_smul]⟩
  refine (Nat.card_congr (Equiv.ofBijective F
    ⟨fun a b hab => Subtype.ext (hq (congrArg Subtype.val hab)), fun w => ?_⟩)).symm
  obtain ⟨Y, hY, hrad⟩ := w.2
  have hdvd (x : L) : (((c * n₀ : ℕ) : ℤ)) ∣ β x Y := by
    obtain ⟨t, ht⟩ := hrad x
    have ht' : (c * n₀) • t = β x Y := ht
    exact ⟨t, by rw [← ht', nsmul_eq_mul]⟩
  let φ : L →ₗ[ℤ] ℤ :=
    { toFun := fun x => β x Y / ((c * n₀ : ℕ) : ℤ)
      map_add' := fun x x' => by
        rw [LinearMap.map_add₂, Int.add_ediv_of_dvd_left (hdvd x)]
      map_smul' := fun r x => by
        rw [LinearMap.map_smul₂, smul_eq_mul, Int.mul_ediv_assoc r (hdvd x),
          RingHom.id_apply, smul_eq_mul] }
  have hφ (x : L) : ((c * n₀ : ℕ) : ℤ) * φ x = β x Y := Int.mul_ediv_cancel' (hdvd x)
  obtain ⟨y, hy⟩ := hrep φ
  have hcy : c • y = Y := by
    have h0 : ∀ x, β x (c • y - Y) = 0 := fun x => by
      rw [_root_.map_sub, _root_.map_nsmul, hy, ← hφ, nsmul_eq_mul]
      push_cast
      ring
    exact sub_eq_zero.1 (hβ.2 _ h0)
  refine ⟨⟨QuotientAddGroup.mk y, y, rfl, fun x => ⟨φ x, by
    show n₀ • φ x = β x y
    rw [hy, nsmul_eq_mul]⟩⟩, ?_⟩
  apply Subtype.ext
  change q (QuotientAddGroup.mk y) = w.1
  rw [QuotientAddGroup.map_mk, ← hY, ← hcy]
  rfl

/-- **Stabilization of right radicals.** For a nondegenerate bilinear form on a free abelian
group of finite rank there is `n₀ > 0` such that the right radical modulo `c n₀` has the same
number of elements as the right radical modulo `n₀`, for every `c > 0`. -/
theorem exists_natCard_rightRadicalMod_mul_eq (β : LinearMap.BilinForm ℤ L)
    (hβ : β.Nondegenerate) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ c : ℕ, 0 < c →
      Nat.card (RightRadicalMod (fun x y : L => β x y) (c * n₀)) =
        Nat.card (RightRadicalMod (fun x y : L => β x y) n₀) := by
  obtain ⟨n₀, hn₀, hrep⟩ := exists_pos_forall_exists_eq_mul β hβ
  exact ⟨n₀, hn₀, fun c hc => natCard_rightRadicalMod_mul_eq β hβ hn₀ hrep hc⟩

end Integer

end Langlands.AbelianScheme.Tate

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Global Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    [Dat.ReferenceLattice]

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "R₀" => Global.primeToIntegralFiniteAdeles p
local notation "V" => R ⊗[ℚ] A
local notation "Λ" => Dat.awayReferenceLattice
local notation "ψ" => D.harrisHodgePELFormBaseChange C R
local notation "Away" => (fun m : ℕ => Nat.Coprime m p)
local notation "bL" => Module.finBasis ℤ Dat.referenceLattice

local instance : Module R₀ V :=
  HarrisKottwitzPrimeLocalDatum.referenceAwayScalarModule (A := A) (p := p)

namespace HarrisKottwitzPrimeLocalDatum

/-- The additive inclusion `x ↦ 1 ⊗ x` of the reference lattice `L ⊆ A` into its integral away
span `Λ ⊆ 𝔸^{∞,p} ⊗_ℚ A`. -/
def referenceInclusion : Dat.referenceLattice →+ Λ where
  toFun x := ⟨(1 : R) ⊗ₜ[ℚ] (x : A), Submodule.subset_span ⟨x, rfl⟩⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [TensorProduct.tmul_add]

/-- The away coordinates of `1 ⊗ y` are the integer coordinates of `y` in the chosen `ℤ`-basis
of the reference lattice. -/
theorem awayReferenceCoordinates_referenceInclusion (y : Dat.referenceLattice)
    (i : Fin (Module.finrank ℤ Dat.referenceLattice)) :
    Dat.awayReferenceCoordinates (referenceInclusion Dat y) i = ((bL).repr y i : R₀) := by
  apply Subtype.ext
  change (Dat.referenceAwayBasis).repr ((1 : R) ⊗ₜ[ℚ] (y : A)) i = (((bL).repr y i : ℤ) : R)
  have hy : (y : A) = ∑ k, ((bL).repr y k : ℚ) • ((bL).extendOfIsLattice ℚ) k := by
    conv_lhs => rw [← (bL).sum_repr y]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Module.Basis.extendOfIsLattice_apply, Submodule.coe_smul, Int.cast_smul_eq_zsmul]
  have hyQ : ((bL).extendOfIsLattice ℚ).repr (y : A) i = ((bL).repr y i : ℚ) := by
    rw [hy, Module.Basis.repr_sum_self]
  simp only [referenceAwayBasis, Module.Basis.baseChange_repr_tmul, hyQ, Algebra.smul_def,
    mul_one, map_intCast]

/-- Transfer of the right radical modulo an invertible level index from the integral away span
of the reference lattice to the reference lattice with its integer trace form. -/
theorem natCard_rightRadicalMod_awayReferencePairing
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) (k : Index Away) :
    Nat.card (Tate.RightRadicalMod Dat.awayReferencePairing k.val) =
      Nat.card (Tate.RightRadicalMod
        (fun x y : Dat.referenceLattice => Dat.referenceLatticePairing x y) k.val) := by
  classical
  let ι := referenceInclusion Dat
  let coords := Dat.awayReferenceCoordinates
  let res := awayIntegralResidue hAway k
  have : NeZero k.val := ⟨k.property.1.ne'⟩
  have hres_int (z : ℤ) : (∃ t : R₀, (k.val : R₀) * t = (z : R₀)) → (k.val : ℤ) ∣ z := by
    rintro ⟨t, ht⟩
    have h0 : res (z : R₀) = 0 := by
      rw [← ht, RingHom.map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [map_intCast] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z k.val).1 h0
  have hc (x y : Dat.referenceLattice) : Dat.awayReferencePairing (ι x) (ι y) =
      Int.castAddHom R₀ (Dat.referenceLatticePairing x y) := by
    apply Subtype.ext
    change ψ ((1 : R) ⊗ₜ[ℚ] (x : A)) ((1 : R) ⊗ₜ[ℚ] (y : A)) = _
    rw [D.harrisHodgePELFormBaseChange_tmul, mul_one, mul_one,
      ← Dat.referenceLatticePairing_cast x y, map_intCast]
    simp
  refine (Tate.natCard_rightRadicalMod_eq_of_comparison _ _ ι (Int.castAddHom R₀) k.val
    hc ?_ ?_ ?_ ?_ ?_).symm
  · intro w y y'
    apply Subtype.ext
    simp [HarrisKottwitzPrimeLocalDatum.awayReferencePairing, map_add]
  · intro w
    let z (i : Fin (Module.finrank ℤ Dat.referenceLattice)) : ℤ := ((res (coords w i)).val : ℤ)
    have hz (i) : ∃ s : R₀, (k.val : R₀) * s = coords w i - (z i : R₀) :=
      (awayIntegralResidue_eq_zero_iff hAway k _).1 (by
        change res (coords w i - (z i : R₀)) = 0
        rw [RingHom.map_sub, map_intCast, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self])
    choose s hs using hz
    refine ⟨(bL).equivFun.symm z, coords.symm s, coords.injective (funext fun i => ?_)⟩
    have hzi : (bL).repr ((bL).equivFun.symm z) i = z i := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [LinearEquiv.map_add, _root_.map_nsmul, LinearEquiv.apply_symm_apply, Pi.add_apply,
      Pi.smul_apply, awayReferenceCoordinates_referenceInclusion, hzi, nsmul_eq_mul, hs,
      add_sub_cancel]
  · intro x w hxw
    have hdiv (i) : (k.val : ℤ) ∣ (bL).repr x i := hres_int _ ⟨coords w i, by
      rw [← awayReferenceCoordinates_referenceInclusion, hxw, _root_.map_nsmul, Pi.smul_apply,
        nsmul_eq_mul]⟩
    refine ⟨∑ i, ((bL).repr x i / k.val) • (bL) i, ?_⟩
    conv_rhs => rw [← (bL).sum_repr x]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.cast_smul_eq_nsmul ℤ, ← mul_smul, Int.mul_ediv_cancel' (hdiv i)]
  · intro z ⟨t, ht⟩
    obtain ⟨u, hu⟩ := hres_int z ⟨t, by rw [← nsmul_eq_mul, ht]; rfl⟩
    exact ⟨u, by rw [nsmul_eq_mul, hu]⟩
  · intro y hy w
    suffices H : ∀ v ∈ Λ, ∃ t : R₀, (k.val : R) * (t : R) = ψ v ((1 : R) ⊗ₜ[ℚ] (y : A)) by
      obtain ⟨t, ht⟩ := H w.1 w.2
      exact ⟨t, Subtype.ext (by
        change ((k.val • t : R₀) : R) = ψ (w : V) ((1 : R) ⊗ₜ[ℚ] (y : A))
        rw [nsmul_eq_mul]
        push_cast
        exact ht)⟩
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      obtain ⟨t, ht⟩ := hy x
      refine ⟨(t : R₀), ?_⟩
      rw [D.harrisHodgePELFormBaseChange_tmul, mul_one, mul_one,
        ← Dat.referenceLatticePairing_cast x y, map_intCast, ← ht, nsmul_eq_mul]
      push_cast
      rfl
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨t, ht⟩ := hu
      obtain ⟨t', ht'⟩ := hv
      exact ⟨t + t', by rw [LinearMap.map_add₂, ← ht, ← ht']; push_cast; ring⟩
    | smul r v _ hv =>
      obtain ⟨t, ht⟩ := hv
      refine ⟨r * t, ?_⟩
      show (k.val : R) * ((r * t : R₀) : R) = ψ ((r : R) • v) ((1 : R) ⊗ₜ[ℚ] (y : A))
      rw [LinearMap.map_smul₂, ← ht, smul_eq_mul]
      push_cast
      ring

variable (P : Prerequisites.{0}) {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- **A normalized degree index from the integer trace form.** If `n₀ > 0` is prime to `p` and
the right radical of the integer trace form on the reference lattice modulo `c n₀` has `M`
elements for every `c > 0`, then `max 1 ⌊√M⌋` is a normalized degree index of the datum. -/
theorem isNormalizedDegreeIndex_of_natCard_rightRadicalMod {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hn₀p : n₀.Coprime p) {M : ℕ}
    (hM : ∀ c : ℕ, 0 < c → Nat.card (Tate.RightRadicalMod
      (fun x y : Dat.referenceLattice => Dat.referenceLatticePairing x y) (c * n₀)) = M) :
    Dat.IsNormalizedDegreeIndex P hAway compatibility (max 1 (Nat.sqrt M)) := by
  intro S _ _ _ s X a η Mr N
  obtain ⟨k, g, hf, hg⟩ := N.exists_integralInverse
  let m : Index Away := ⟨k.val * n₀, Nat.mul_pos k.property.1 hn₀,
    Nat.Coprime.mul_left k.property.2 hn₀p⟩
  have hdeg : N.geometricDegree = M :=
    (N.geometricDegree_eq_card m (n₀ • g)
      (by simp only [m, Preadditive.comp_nsmul, hf, smul_smul, Nat.mul_comm n₀ k.val])
      (by simp only [m, Preadditive.nsmul_comp, hg, smul_smul, Nat.mul_comm n₀ k.val])).trans
      ((Dat.natCard_rightRadicalMod_awayReferencePairing hAway m).trans (hM k.val k.property.1))
  obtain ⟨d, hd, hds⟩ := Mr.dualWitness.exists_pos_hasDegreeSquare P
    Mr.prescribedRelativeDimension N.isPolarization a.hom
  have hsq : M = d ^ 2 := hdeg.symm.trans (N.hasDegreeSquare_iff.mp hds)
  have hmax : max 1 (Nat.sqrt M) = d := by
    rw [hsq, Nat.sqrt_eq']
    exact max_eq_right hd
  rw [hmax]
  exact hds

end HarrisKottwitzPrimeLocalDatum

end Langlands.Shimura.CentralSimpleUnitaryData
