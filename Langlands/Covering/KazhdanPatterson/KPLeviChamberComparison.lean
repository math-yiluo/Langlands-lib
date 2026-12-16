import Langlands.Covering.KazhdanPatterson.KPUnipotentConjugacy
import Langlands.Covering.KazhdanPatterson.KPChamberSum

/-! # Power comparison for chamber sums of Levi root factors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape)
open _root_.Algebra
open scoped Classical

variable {r n : ℕ} {c : ℤ} (B : BlockShape r) {F : Type} [Field F] [CharZero F]
local notation "I" => Fin B.length

def semisimpleCentralizer (x : B.Levi F) : Set (GeneralLinear r F) :=
  {g | Commute g (B.leviEmbedding F (kpLeviSemisimple B x))}

def unipotentOrbit (x : B.Levi F) : Set (B.Levi F) :=
  {v | ∃ a : B.Levi F, Commute (kpLeviSemisimple B x) a ∧
    a * (fun i => kpUnipotentPart (x i)) = v * a}

/-- Detect the pair of blocks in the ambient centralizer by a nonzero entry. -/
def hasBlock (Z : Set (GeneralLinear r F)) (i j : I) : Prop :=
  ∃ g ∈ Z, ∃ p q, g (B.index i p) (B.index j q) ≠ 0

/-- A product family with one factor per ordered block pair, depending on
the semisimple centralizer and the orbit of the unipotent part. -/
abbrev RootFactors (F : Type) [Field F] :=
  Set (GeneralLinear r F) → Set (B.Levi F) → I → I → ℂ

def chamberValue (w : RootFactors B F) (z : I → ℂ) (x : B.Levi F) : ℂ :=
  let Z := semisimpleCentralizer B x
  Chambers.chamberSum z (fun i j => if hasBlock B Z i j then w Z (unipotentOrbit B x) i j else 1)
    Finset.univ

private theorem semisimple_pow (x : B.Levi F) (n : ℕ) :
    kpLeviSemisimple B (x ^ n) = kpLeviSemisimple B x ^ n :=
  funext fun i => kpSemisimplePart_pow (x i) n

private theorem unipotent_pow (x : GeneralLinear r F) (n : ℕ) :
    kpUnipotentPart (x ^ n) = kpUnipotentPart x ^ n := by
  have hc : Commute x (kpSemisimplePart x) := Units.ext (commute_of_mem_adjoin_self
    (matrixSemisimplePart_mem_adjoin x.val)).eq
  unfold kpUnipotentPart
  rw [kpSemisimplePart_pow, hc.symm.inv_left.mul_pow, inv_pow]

private theorem unipotent_scalar (x : GeneralLinear r F) (a : Fˣ) :
    kpUnipotentPart (GeneralLinear.scalar a * x) = kpUnipotentPart x := by
  unfold kpUnipotentPart
  rw [kpSemisimplePart_scalar, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

private theorem unipotent_translate (x : B.Levi F) (a : I → rootsOfUnity n F) :
    (fun i => kpUnipotentPart (translate B x a i)) = fun i => kpUnipotentPart (x i) :=
  funext fun i => unipotent_scalar (x i) (a i).val

theorem unipotentOrbit_translate (x : B.Levi F) (a : I → rootsOfUnity n F) :
    unipotentOrbit B (translate B x a) = unipotentOrbit B x := by
  unfold unipotentOrbit
  rw [unipotent_translate, kpLeviSemisimple_translate]
  ext v
  refine exists_congr fun g => and_congr_left' ?_
  let d := B.blockScalarLevi F (fun i => (a i).val)
  have hd : Commute d g := B.blockScalarLevi_commute F _ _
  change Commute (d * kpLeviSemisimple B x) g ↔ Commute (kpLeviSemisimple B x) g
  exact ⟨fun h => by simpa only [inv_mul_cancel_left] using hd.inv_left.mul_left h,
    fun h => hd.mul_left h⟩

variable [NeZero n]

theorem unipotentOrbit_pow (hζ : (primitiveRoots n F).Nonempty) (h1 : KPMezoAssumptionOne n r c)
    {x : B.Levi F} (hx : KPPrimaryLevi B x) : unipotentOrbit B (x ^ n) = unipotentOrbit B x := by
  obtain ⟨a, ha, he⟩ := kpLeviUnipotent_pow_conjugate B x n
  let u : B.Levi F := fun i => kpUnipotentPart (x i)
  change a * u = u ^ n * a at he
  have hu : (fun i => kpUnipotentPart ((x ^ n) i)) = u ^ n :=
    funext fun i => unipotent_pow (x i) n
  unfold unipotentOrbit
  rw [hu, semisimple_pow]
  ext v
  have hc (b : B.Levi F) : Commute (kpLeviSemisimple B x ^ n) b ↔ Commute (kpLeviSemisimple B x) b :=
    ⟨fun h => ((hx.commute_semisimple_pow_iff B hζ h1 b).mp h.symm).symm,
     fun h => h.pow_left n⟩
  simp only [Set.mem_ofPred_eq, hc]
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨b * a, hb.mul_right ha, by rw [mul_assoc, he, ← mul_assoc, h, mul_assoc]⟩
  · rintro ⟨b, hb, h⟩
    have hi : a⁻¹ * u ^ n = u * a⁻¹ := by
      rw [← mul_left_cancel_iff (a := a), mul_inv_cancel_left, ← mul_assoc, he, mul_inv_cancel_right]
    exact ⟨b * a⁻¹, hb.mul_right ha.inv_right, by rw [mul_assoc, hi, ← mul_assoc, h, mul_assoc]⟩

omit [NeZero n] in
theorem semisimpleCentralizer_translate (x : B.Levi F) (a : I → rootsOfUnity n F)
    (ha : IsAligned B n (translate B (kpLeviSemisimple B x) a)) :
    semisimpleCentralizer B (translate B x a) = semisimpleCentralizer B (x ^ n) := by
  unfold semisimpleCentralizer
  rw [kpLeviSemisimple_translate, semisimple_pow,
    ← translate_pow B (kpLeviSemisimple B x) a, map_pow]
  ext g
  exact ⟨fun h => h.pow_right n, fun h =>
    Units.ext (commute_of_mem_adjoin_singleton_of_commute ha
      (show Commute g.val ((B.leviEmbedding F (translate B (kpLeviSemisimple B x) a)) ^ n).val
        from congrArg Units.val h.eq)).eq⟩

omit [NeZero n] in
/-- A nonzero centralizer block forces equality of the scalar ratios at its endpoints. -/
theorem hasBlock_ratio (x : B.Levi F) (a b : I → rootsOfUnity n F)
    (ha : IsAligned B n (translate B (kpLeviSemisimple B x) a)) {i j : I}
    (h : hasBlock B (semisimpleCentralizer B (translate B x b)) i j) :
    b i / a i = b j / a j := by
  obtain ⟨g, hg, p, q, hne⟩ := h
  have ha' : g ∈ semisimpleCentralizer B (translate B x a) := by
    rw [semisimpleCentralizer_translate B x a ha]
    unfold semisimpleCentralizer at hg ⊢
    rw [semisimple_pow, ← translate_pow B (kpLeviSemisimple B x) b, map_pow]
    rw [kpLeviSemisimple_translate] at hg
    exact Commute.pow_right hg n
  change Commute g (B.leviEmbedding F (kpLeviSemisimple B (translate B x b))) at hg
  change Commute g (B.leviEmbedding F (kpLeviSemisimple B (translate B x a))) at ha'
  rw [kpLeviSemisimple_translate] at hg ha'
  have hc := (hg.mul_right ha'.inv_right).symm
  rw [← div_eq_mul_inv, ← map_div, translate, translate, mul_div_mul_right_eq_div, ← map_div] at hc
  let d := fun k : I => (b k).val / (a k).val
  change Commute (B.blockScalar F d) g at hc
  have he := congrArg (fun y : GeneralLinear r F => y (B.index i p) (B.index j q)) hc.eq
  rw [B.blockScalar_mul_apply, B.mul_blockScalar_apply, mul_comm] at he
  exact Subtype.ext (Units.ext (mul_left_cancel₀ hne he))

/-- The same translate works for all choices of pair factors and generic parameters. -/
theorem exists_chamber_translate (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hx : KPPrimaryLevi B x) (i : I) :
    ∃ a : relativeRoots B i n F, ∀ (w : RootFactors B F) (z : I → ℂ), Function.Injective z →
      ∀ b : relativeRoots B i n F, chamberValue B w z (translate B x b.val) =
        if b = a then chamberValue B w z (x ^ n) else 0 := by
  obtain ⟨a, _, ha⟩ := hx.exists_aligned_jordan B hζ h1 i
  refine ⟨a, ?_⟩
  intro w z hz b
  split
  · subst b
    unfold chamberValue
    rw [semisimpleCentralizer_translate B x a.val ha, unipotentOrbit_translate,
      unipotentOrbit_pow B hζ h1 hx]
  · rename_i hba
    let d := fun k : I => b.val k / a.val k
    have hi : d i = 1 := by simp [d, a.property, b.property]
    obtain ⟨j, hij⟩ : ∃ j, d i ≠ d j := by
      by_contra! he
      exact hba (Subtype.ext (funext fun k => div_eq_one.mp ((he k).symm.trans hi)))
    unfold chamberValue
    apply Chambers.chamberSum_zero_of_separation hz d hij
    intro k l hkl
    exact ite_eq_right (fun h => hkl (hasBlock_ratio B x a.val b.val ha h))

theorem chamberValue_sum (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hx : KPPrimaryLevi B x) (i : I)
    (w : RootFactors B F) {z : I → ℂ} (hz : Function.Injective z) :
    ∑' b : relativeRoots B i n F, chamberValue B w z (translate B x b.val) =
      chamberValue B w z (x ^ n) := by
  obtain ⟨a, ha⟩ := exists_chamber_translate B hζ h1 hx i
  simp_rw [ha w z hz]
  exact (hasSum_ite_eq a (chamberValue B w z (x ^ n))).tsum_eq

open Filter _root_.Topology

/-- Convergence at the power implies convergence on every relative translate,
with the sum of the resulting limits equal to the limit at the power. -/
theorem chamberValue_limits (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hx : KPPrimaryLevi B x) (i : I)
    {T : Type*} {l : Filter T} (w : T → RootFactors B F) (z : T → I → ℂ)
    (hz : ∀ᶠ t in l, Function.Injective (z t)) {v : ℂ}
    (hv : Tendsto (fun t => chamberValue B (w t) (z t) (x ^ n)) l (𝓝 v)) :
    ∃ u : relativeRoots B i n F → ℂ, HasSum u v ∧
      ∀ b : relativeRoots B i n F, Tendsto (fun t => chamberValue B (w t) (z t) (translate B x b.val)) l (𝓝 (u b)) := by
  obtain ⟨a, ha⟩ := exists_chamber_translate B hζ h1 hx i
  refine ⟨fun b => if b = a then v else 0, hasSum_ite_eq a v, ?_⟩
  intro b
  by_cases hb : b = a
  · simp only [ite_eq_left hb]
    exact hv.congr' (hz.mono fun t ht => ((ha (w t) (z t) ht b).trans (ite_eq_left hb)).symm)
  · simp only [ite_eq_right hb]
    exact tendsto_const_nhds.congr' (hz.mono fun t ht => ((ha (w t) (z t) ht b).trans (ite_eq_right hb)).symm)

end Langlands.KazhdanPatterson.KPLeviClass
