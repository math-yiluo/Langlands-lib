import Langlands.Covering.KazhdanPatterson.KPInducedLiftGeometry
import Langlands.Covering.KazhdanPatterson.KPInducedProductLiftStatement
import Langlands.Covering.KazhdanPatterson.KPInductionContragredient
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorAdmissibility
import Langlands.BaseChange.InducedCharacterFormulaFromTwisted
import Langlands.BaseChange.TwistedInducedCharacterFormula
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # The induced lifting identity from the two character expansions -/

noncomputable section

namespace Langlands.KazhdanPatterson.InducedLift

open GeneralLinear (BlockShape)
open BaseChange JacquetLanglands
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (hn : (n : F) ≠ 0) (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

private theorem ratio_eq {x t : GeneralLinear r F} (h : t ^ n = x ^ n) :
    inl (𝒢 r) (kpTwistedStarLiftRatio hn (K r) H c x t) =
      kpTwistedStarMap hn (K r) H c x * (kpTwistedStarMap hn (K r) H c t)⁻¹ := by
  set y := kpTwistedStarMap hn (K r) H c x * (kpTwistedStarMap hn (K r) H c t)⁻¹ with hy
  have hr : y.right = 1 := by
    change projection (𝒢 r) y = 1
    rw [hy, map_mul, map_inv, projection_kpTwistedStarMap, projection_kpTwistedStarMap, h,
      mul_inv_cancel]
  conv_rhs => rw [← NormalizedTwoCocycle.Extension.inl_mul_sectionMap (𝒢 r) y, hr]
  exact (mul_one _).symm

private theorem ratio_conj {x t : GeneralLinear r F} (h : t ^ n = x ^ n)
    (g : GeneralLinear r F) :
    kpTwistedStarLiftRatio hn (K r) H c (g⁻¹ * x * g) (g⁻¹ * t * g) =
      kpTwistedStarLiftRatio hn (K r) H c x t := by
  apply NormalizedTwoCocycle.Extension.inl_injective (𝒢 r)
  rw [ratio_eq hn K H c (by rw [pow_conjugate, pow_conjugate, h]),
    kpTwistedStarMap_conj, kpTwistedStarMap_conj]
  let s := sectionMap (𝒢 r) g
  let a := kpTwistedStarLiftRatio hn (K r) H c x t
  have hc := Subgroup.mem_center_iff.mp ((𝒢 r).inl_mem_center a) s
  calc
    _ = s⁻¹ * inl (𝒢 r) a * s := by
      dsimp only [a, s]
      rw [ratio_eq hn K H c h]
      group
    _ = _ := by rw [mul_assoc, ← hc, inv_mul_cancel_left]

variable (B : BlockShape r)

local notation "κ" => (fun i : Fin B.length => K (B.size i))

/-- The block formula for the star sends ratios to products of ratios, including after
conjugating the two roots by a common element. -/
theorem ratio_blocks (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (p : CentralProductPresentation (powerFactorCoefficientInclusion B n κ H c)
      (powerLeviCoefficientInclusion B n (𝒢 r)))
    (hs : ∀ z : B.Levi F, IsRegularSemisimple ((B.leviEmbedding F z) ^ n) →
      ∃ y : ∀ i, powerFactorPreimage B n κ H c i,
        (∀ i, (y i).val = kpTwistedStarMap hn (K (B.size i)) H c (z i)) ∧
          (p.projection y).val = kpTwistedStarMap hn (K r) H c (B.leviEmbedding F z))
    (x t : GeneralLinear r F) (hx : IsRegularSemisimple (x ^ n)) (ht : t ^ n = x ^ n)
    (g : GeneralLinear r F) (z u : B.Levi F)
    (hz : g⁻¹ * x * g = B.leviEmbedding F z) (hu : g⁻¹ * t * g = B.leviEmbedding F u) :
    (ε.val (kpTwistedStarLiftRatio hn (K r) H c x t) : ℂ) =
      ∏ i, (ε.val (kpTwistedStarLiftRatio hn (K (B.size i)) H c (z i) (u i)) : ℂ) := by
  have hr : IsRegularSemisimple ((B.leviEmbedding F z) ^ n) := by
    rw [← hz, pow_conjugate]
    exact isRegularSemisimple_conj hx g
  have he : u ^ n = z ^ n := by
    apply B.leviEmbedding_injective F
    rw [map_pow, map_pow, ← hu, ← hz, pow_conjugate, pow_conjugate, ht]
  have he' : (B.leviEmbedding F u) ^ n = (B.leviEmbedding F z) ^ n := by
    rw [← map_pow, ← map_pow, he]
  obtain ⟨y, hy, hy'⟩ := hs z hr
  obtain ⟨w, hw, hw'⟩ := hs u (he'.symm ▸ hr)
  let d := fun i => kpTwistedStarLiftRatio hn (K (B.size i)) H c (z i) (u i)
  have hcoeff : (fun i => powerFactorCoefficientInclusion B n κ H c i (d i)) = y * w⁻¹ := by
    funext i
    apply Subtype.ext
    change inl (𝒢 (B.size i)) (d i) = (y i).val * (w i).val⁻¹
    rw [hy, hw]
    exact ratio_eq hn K H c (congrFun he i)
  have hprod := p.project_coefficients d
  rw [hcoeff, map_mul, map_inv] at hprod
  rw [← ratio_conj hn K H c ht g, hz, hu, ← Units.coe_prod, ← map_prod]
  apply congrArg (fun a => (ε.val a : ℂ))
  apply NormalizedTwoCocycle.Extension.inl_injective (𝒢 r)
  rw [ratio_eq hn K H c he', ← hy', ← hw']
  exact congrArg Subtype.val hprod

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {V : Fin B.length → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W)

/-- The linear character expansion, in the chosen realization of the product. -/
theorem linear_value (hr : 0 < r) (hρ : ∀ i, IsAdmissible (ρ i))
    (hirr : ∀ i, (ρ i).IsIrreducible)
    (E : π.Equiv ((LocalFieldData.ofInstances F).normalizedProductInduced B ρ))
    (hπ : IsAdmissible π)
    (t : GeneralLinear r F) (ht : IsRegularSemisimple t)
    {k : ℕ} (u : Fin k → B.Levi F) (hu : IsLeviClassSystem B t u)
    (b : Fin k → Fin B.length → ℂ)
    (hb : ∀ j i, HasCharacterValue (ρ i) (hρ i) (u j i) (b j i)) :
    HasCharacterValue π hπ t (∑ j, relativeDiscriminantWeight B (u j) * ∏ i, b j i) := by
  apply (hasCharacterValue_iff_of_equivariant π hπ _
    (isAdmissible_normalizedProductInduced B ρ hρ) E.toLinearEquiv
    (fun g v => Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap g v) _ _).mpr
  refine inducedCharacterFormula_of_twisted twistedInducedCharacterFormula F r hr B V ρ hρ hirr
    t ht k u hu (fun j => ∏ i, b j i) ?_
  intro j
  have hext := hasTwistedCharacterValue_external ρ hρ (fun _ => 1) (u j) (b j)
    (fun i => (hasTwistedCharacterValue_one_iff _ _ _ _).mpr (hb j i))
  rw [PiTensorProduct.map_one, hasTwistedCharacterValue_one_iff] at hext
  exact hext

variable (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (πt : ∀ i : Fin B.length, KPGenuineSmoothRep.{0, 0} ((K (B.size i)).pointwiseMul (determinantTwist H c)) (D (B.size i)).topology ε)
    (P : KPGenuineSmoothRep.{0, 0} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε)

local notation "Δ" => kpWeylDiscriminantFactor
local notation "S" s:max => kpTwistedStarMap hn (K s) H c
local notation "R" s:max => kpTwistedStarLiftRatio hn (K s) H c
local notation "d" s:max => kpLocalDegreeFactor F (kpCenterDegree s n c)

set_option maxHeartbeats 1500000 in
/-- Combine the block lifting hypotheses with the expansion on the cover and the
factorization of the star ratios. -/
theorem of_expansion [CharZero F] [NeZero n] (hr : 0 < r)
    (E : π.Equiv ((LocalFieldData.ofInstances F).normalizedProductInduced B ρ))
    (hlift : ∀ i, letI := (D (B.size i)).topology
      IsKPCharacterLift hn (K (B.size i)) H c (D (B.size i)) ε (πt i).obj.representation (ρ i))
    (hirr : π.IsIrreducible)
    (hratio : ∀ x t : GeneralLinear r F, IsRegularSemisimple (x ^ n) → t ^ n = x ^ n →
      ∀ (g : GeneralLinear r F) (z u : B.Levi F),
      g⁻¹ * x * g = B.leviEmbedding F z → g⁻¹ * t * g = B.leviEmbedding F u →
      (ε.val ((R r) x t) : ℂ) = ∏ i, (ε.val ((R (B.size i)) (z i) (u i)) : ℂ)) :
    letI := (D r).topology
    haveI := (D r).isTopologicalGroup
    haveI := (D r).t2Space
    haveI := (D r).locallyCompactSpace
    haveI := (D r).totallyDisconnectedSpace
    P.obj.IsIrreducible → ∀ hP : P.obj.IsAdmissible,
    (∀ (x : GeneralLinear r F), IsRegularSemisimple (x ^ n) →
      ∀ (k : ℕ) (g : Fin k → GeneralLinear r F) (z : Fin k → B.Levi F),
      IsLeviClassSystem B (x ^ n) (fun j => z j ^ n) →
      (∀ j, (g j)⁻¹ * x * g j = B.leviEmbedding F (z j)) →
      ∀ A : Fin k → Fin B.length → ℂ,
      (∀ j i, letI := (D (B.size i)).topology
        haveI := (D (B.size i)).isTopologicalGroup
        haveI := (D (B.size i)).t2Space
        haveI := (D (B.size i)).locallyCompactSpace
        haveI := (D (B.size i)).totallyDisconnectedSpace
        ∃ h : (πt i).obj.IsAdmissible,
          HasCharacterValue (πt i).obj.representation h ((S (B.size i)) (z j i)) (A j i)) →
      HasCharacterValue P.obj.representation hP ((S r) x)
        (∑ j, relativeDiscriminantWeight B (z j ^ n) *
          ((((∏ i, d (B.size i)) / d r : ℝ) : ℂ) * ∏ i, A j i))) →
    IsKPCharacterLift hn (K r) H c (D r) ε P.obj.representation π := by
  classical
  let := (D r).topology
  intro hI hP hcov
  have hρ : ∀ i, IsAdmissible (ρ i) := fun i => (hlift i).2.2.2.choose_spec.choose
  have hπ := isAdmissible_of_equiv E.symm (isAdmissible_normalizedProductInduced B ρ hρ)
  refine ⟨hI, P.property, hirr, hP, hπ, ?_⟩
  intro x hx
  obtain ⟨k, M, hM⟩ := exists_isLeviClassSystem B hx
  choose g hg using hM.1
  let T := {t : GeneralLinear r F // t ^ n = x ^ n}
  let U := fun j i => {u : GeneralLinear (B.size i) F // u ^ n = M j i}
  let : Fintype T := @Fintype.ofFinite _ (power_fibre (n := n) hx).1
  have hreg (j) : IsRegularSemisimple (B.leviEmbedding F (M j)) :=
    (hg j) ▸ isRegularSemisimple_conj hx (g j)
  let : ∀ j i, Fintype (U j i) := fun j i => @Fintype.ofFinite _
    (power_fibre (n := n) (isRegularSemisimple_block B (hreg j) i)).1
  choose e he using fun j => fibreEquiv (n := n) B hx (g j) (hg j)
  let u : Fin k → T → B.Levi F := fun j t i => (e j t i).val
  let z := fun j => u j ⟨x, rfl⟩
  have hz (j) : (g j)⁻¹ * x * g j = B.leviEmbedding F (z j) := he j ⟨x, rfl⟩
  have hpow (j) (t : T) : u j t ^ n = M j := funext fun i => (e j t i).property
  have hzpow : (fun j => z j ^ n) = M := funext fun j => hpow j ⟨x, rfl⟩
  have hzi (j i) : z j i ^ n = M j i := congrFun (congrFun hzpow j) i
  have hzreg (j i) : IsRegularSemisimple (z j i ^ n) := by
    rw [hzi]; exact isRegularSemisimple_block B (hreg j) i
  choose A b hA hb hrel using fun j i =>
    (hlift i).2.2.2.choose_spec.choose_spec (z j i) (hzreg j i)
  have hA' := hcov x hx k g z (hzpow.symm ▸ hM) hz A
    (fun j i => ⟨_, hA j i⟩)
  let L : T → ℂ := fun t => ∑ j, relativeDiscriminantWeight B (u j t) *
    ∏ i, b j i (u j t i)
  let l := fun t : GeneralLinear r F => if h : t ^ n = x ^ n then L ⟨t, h⟩ else 0
  have hl (t : T) : l t.val = L t := dite_eq_left t.property
  refine ⟨_, l, hA', ?_, ?_⟩
  · intro t ht
    rw [hl ⟨t, ht⟩]
    exact linear_value B ρ π hr hρ (fun i => (hlift i).2.2.1) E hπ t
      ((power_fibre (n := n) hx).2 t ht) (fun j => u j ⟨t, ht⟩)
      (root_classes B hx hM g hg ht _ (fun j => he j ⟨t, ht⟩))
      (fun j i => b j i (u j ⟨t, ht⟩ i))
      (fun j i => hb j i _ ((e j ⟨t, ht⟩ i).property.trans (hzi j i).symm))
  · let f := fun j i (v : U j i) => (Δ v.val : ℂ) * b j i v.val *
      (ε.val ((R (B.size i)) (z j i) v.val) : ℂ)
    let C := fun j i => (Δ (z j i ^ n) : ℂ) * A j i
    let Q := fun t : T => (Δ t.val : ℂ) * l t.val * (ε.val ((R r) x t.val) : ℂ)
    rw [root_sum (n := n) (a := x ^ n) (fun t => (Δ t : ℂ) * l t * (ε.val ((R r) x t) : ℂ))]
    refine Eq.trans ?_ (assemble_sum (F := F) (n := n) B c (U := U) e f C Q ?_ ?_)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hw := weight B hx (g j) (m := z j ^ n) (by rw [← pow_conjugate, hz, map_pow])
      dsimp only [C]
      rw [← mul_assoc, hw, Finset.prod_mul_distrib]
      simp only [Pi.pow_apply]
      ring
    · intro j i
      refine (hrel j i).trans ?_
      rw [hzi, root_sum (n := n) (a := M j i) (fun t =>
        (Δ t : ℂ) * b j i t * (ε.val ((R (B.size i)) (z j i) t) : ℂ))]
    · intro t
      dsimp only [Q]
      rw [hl]
      dsimp only [L]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, weight B ((power_fibre (n := n) hx).2 t.val t.property) (g j) (he j t),
        hratio x t.val hx t.property (g j) (z j) (u j t) (hz j) (he j t)]
      dsimp only [f]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

end Langlands.KazhdanPatterson.InducedLift
