import Langlands.Covering.KazhdanPatterson.KPWeakLinearLiftUniquenessStatement
import Langlands.Covering.KazhdanPatterson.KPChangeLiftCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftLinearUniquenessProof

/-! # Elliptic comparison for weakly equivalent genuine representations

The fibre and density arguments adapt the private lemmas of `KPEllipticLiftComparison`
and `KPCharacterLiftLinearUniquenessProof`. Here the two scalar characters may differ,
and the genuine character values are compared through an intertwiner after twisting.
-/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
namespace WeakLift
open EllipticStar
open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (inl sectionMap projection)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]

private theorem constant_pos (hn : (n : F) ≠ 0) (r : ℕ) (c : ℤ) :
    0 < kpCharacterLiftConstant F r n c := by
  have hd : 0 < kpCenterDegree r n c := Int.gcd_pos_of_ne_zero_left _
    (Int.natCast_ne_zero.mpr (NeZero.ne n))
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hd) (Real.rpow_pos_of_pos
    ((LocalField.residueNormalizedAbsoluteValue F).pos (Nat.cast_ne_zero.mpr hd.ne')) _))
    (Real.rpow_pos_of_pos ((LocalField.residueNormalizedAbsoluteValue F).pos hn) _)

omit [CharZero F] in
private theorem factor_pos {x : GeneralLinear r F} (hx : IsRegularElliptic x) :
    0 < kpWeylDiscriminantFactor x := by
  have h := det_ordinaryWeylDifferential x hx.1
  have hd : weylDiscriminant x ≠ 0 := h.2 ▸ h.1.ne_zero
  exact Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos hd)

variable (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (hr : 0 < r)
  (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ t u : Fin r → Fˣ, (K.pointwiseMul (determinantTwist H c))
    (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (ω : Fˣ →* ℂˣ) (hω : ∀ a : rootsOfUnity n F, ω a.val = 1)

local notation "G" => GeneralLinear r F
local notation "σ" => K.pointwiseMul (determinantTwist H c)

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

include hH hA hσ hω hr in
private theorem sum_eq {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G W} {hπ : IsAdmissible π} (hχ : HasScalarCharacter π scalar ω)
    {x : G} (hx : IsRegularElliptic x) (hp : IsRegularSemisimple (x ^ n))
    (hR : kpRootSumDiscriminant x.val ≠ 0) (S : Finset G) (hS : ∀ t, t ∈ S ↔ t ^ n = x ^ n)
    (b : G → ℂ) (hb : ∀ t : G, t ^ n = x ^ n → HasCharacterValue π hπ t (b t)) :
    (∑ᶠ (t : G) (_ : t ^ n = x ^ n),
      (kpWeylDiscriminantFactor t : ℂ) * b t * (ε.val (kpTwistedStarLiftRatio hn K H c x t) : ℂ)) =
        (S.card : ℂ) * ((kpWeylDiscriminantFactor x : ℂ) * b x) := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    have he := (hS t).mp ht
    rw [finsum_eq_if, ite_eq_left he]
    obtain ⟨a, rfl⟩ := eq_scalar_mul_of_pow_eq hr hζ hx hp he
    have hb' : b (scalar a.val * x) = b x := by
      have hh := hasCharacterValue_mul_left_of_scalar (hb x rfl) (hχ a.val)
      rw [hω a, Units.val_one, one_mul] at hh
      exact (hb _ he).unique hh
    have hratio : kpTwistedStarLiftRatio hn K H c x (scalar a.val * x) = 1 := by
      rw [kpTwistedStarLiftRatio, star_scalar hζ H hH hn hA hr K c hσ x hx hR a.val a.property,
        mul_inv_cancel]
      rfl
    rw [hb', hratio, map_one, Units.val_one, mul_one, kpWeylDiscriminantFactor,
      weylDiscriminant_scalar_mul]
    rfl
  · intro t ht
    apply (hS t).mpr
    by_contra he
    exact ht (by simp only [finsum_eq_if, ite_eq_right he])

set_option maxHeartbeats 800000 in
include hH hA hσ hω hr in
private theorem common_value (D : LocalSplitData (projection σ))
    {V V' W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ (σ).Extension V} {ρ' : Representation ℂ (σ).Extension V'}
    {π : Representation ℂ G W} {π' : Representation ℂ G W'}
    (e : ρ.Equiv ρ') (ω' : Fˣ →* ℂˣ) (hω' : ∀ a : rootsOfUnity n F, ω' a.val = 1)
    (hχ : HasScalarCharacter π scalar ω) (hχ' : HasScalarCharacter π' scalar ω')
    (hl : IsKPCharacterLift hn K H c D ε ρ π) (hl' : IsKPCharacterLift hn K H c D ε ρ' π')
    (hπ : IsAdmissible π) (hπ' : IsAdmissible π')
    (x : G) (hx : IsRegularElliptic x) (hp : IsRegularSemisimple (x ^ n))
    (hR : kpRootSumDiscriminant x.val ≠ 0) :
    ∃ b, HasCharacterValue π hπ x b ∧ HasCharacterValue π' hπ' x b := by
  classical
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨_, _, _, hρ, _, h⟩ := hl
  obtain ⟨_, _, _, hρ', _, h'⟩ := hl'
  obtain ⟨a, b, ha, hb, he⟩ := h x hp
  obtain ⟨a', b', ha', hb', he'⟩ := h' x hp
  have hfin : {t : G | t ^ n = x ^ n}.Finite := by
    apply (Set.finite_range (fun a : rootsOfUnity n F => scalar a.val * x)).subset
    intro t ht
    obtain ⟨a, ha⟩ := eq_scalar_mul_of_pow_eq hr hζ hx hp ht
    exact ⟨a, ha.symm⟩
  let S := hfin.toFinset
  have hS (t : G) : t ∈ S ↔ t ^ n = x ^ n := hfin.mem_toFinset
  have hcard : S.card ≠ 0 := (Finset.card_pos.mpr ⟨x, (hS x).mpr rfl⟩).ne'
  have heq : a = a' := ha.unique ((hasCharacterValue_iff_of_equivariant ρ hρ ρ' hρ'
    e.toLinearEquiv (fun g v => LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v)
    _ a').mpr ha')
  rw [heq, he', sum_eq hζ hn hA hr K H c hH hσ ε ω hω hχ hx hp hR S hS b hb,
    sum_eq hζ hn hA hr K H c hH hσ ε ω' hω' hχ' hx hp hR S hS b' hb'] at he
  have hd : (kpWeylDiscriminantFactor x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factor_pos hx).ne'
  have hc : (kpCharacterLiftConstant F r n c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (constant_pos hn r c).ne'
  have hbb : b' x = b x := mul_left_cancel₀ hd (mul_left_cancel₀
    (Nat.cast_ne_zero.mpr hcard : (S.card : ℂ) ≠ 0) (mul_left_cancel₀ (inv_ne_zero hc) he))
  exact ⟨b x, hb x rfl, hbb ▸ hb' x rfl⟩
end WeakLift

open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands BaseChange HarmonicAnalysis MeasureTheory
open NormalizedTwoCocycle.Extension (sectionMap)

attribute [local instance] trivialCoefficientAction LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

private theorem WeakLift.equiv_of_common_values {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {π : Representation ℂ (GeneralLinear r F) W} {π' : Representation ℂ (GeneralLinear r F) W'}
    (hi : π.IsIrreducible) (hs : IsEssentiallySquareIntegrable π)
    (hi' : π'.IsIrreducible) (hs' : IsEssentiallySquareIntegrable π')
    (hv : ∀ x : GeneralLinear r F, IsRegularElliptic x → IsRegularSemisimple (x ^ n) →
      kpRootSumDiscriminant x.val ≠ 0 → ∃ b, HasCharacterValue π hs.isAdmissible x b ∧
        HasCharacterValue π' hs'.isAdmissible x b) : Nonempty (π.Equiv π') := by
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let μ : Measure (GeneralLinear r F) := Measure.haar
  have heq (f : SchwartzBruhat (GeneralLinear r F)) (hf : IsEllipticSupported f) :
      Character.distribution μ π hs.isAdmissible f = Character.distribution μ π' hs'.isAdmissible f := by
    apply eq_of_hasLocalValue_of_support μ _ _ f
    intro g hg
    have he := hf g hg
    obtain ⟨a, ha⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r π hs.isAdmissible hi g he.1
    obtain ⟨b, hb⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r π' hs'.isAdmissible hi' g he.1
    obtain ⟨U, hU, hgU, hu⟩ := ha μ
    obtain ⟨V, hV, hgV, hv'⟩ := hb μ
    obtain ⟨x, ⟨⟨hxU, hxV⟩, hx⟩, hp, hR⟩ := EllipticStar.exists_regular_power hn g
      (((hU.inter hV).inter (isOpen_regularElliptic F r)).mem_nhds ⟨⟨hgU, hgV⟩, he⟩)
    obtain ⟨z, h, h'⟩ := hv x hx hp hR
    have hza : z = a := (h μ).unique ⟨U, hU, hxU, hu⟩
    have hzb : z = b := (h' μ).unique ⟨V, hV, hxV, hv'⟩
    exact ⟨z, hza.symm ▸ ha μ, hzb.symm ▸ hb μ⟩
  obtain ⟨_, e⟩ := ellipticDiscreteTraceSeparation F r hr μ Unit (fun _ => W') W
    (fun _ => π') π (fun _ => hs'.isAdmissible) hs.isAdmissible (fun _ => hi') hi
    (fun _ => hs') hs (fun _ => 1)
    (fun f hf => by simpa only [Fintype.sum_unique, one_mul] using heq f hf)
  exact e

set_option maxHeartbeats 1300000 in
/-- Compare the two relations after absorbing the weak twist on the genuine side. -/
theorem kpWeakLinearLiftUniqueness : KPWeakLinearLiftUniquenessStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K G D ε L L' hw
    W _ _ π W' _ _ π' ω ω' hs hχ hω hs' hχ' hω' hl hl'
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, hilbertParameter_skew hζ hH x y, inv_inv, inv_mul_cancel]
  have hK (t u : Fin r → Fˣ) : K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun _ => hψ _) hskew t u
  have hG (t u : Fin r → Fˣ) : G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    dsimp only [G]
    rw [CentralTwoCocycle.pointwiseMul_apply, hK, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
      zpow_zero, mul_one, torusPairing_apply]
    rfl
  let := D.topology
  obtain ⟨η, hη, ⟨i⟩⟩ := hw
  let p := NormalizedTwoCocycle.Extension.projection G
  have ht := IsKPCharacterLift.twist_of_determinantPower hn K H c D ε hl
    (kpDeterminantCharacter p η) (isOpen_ker_kpDeterminantCharacter p D.continuous_projection n hn η hη)
    (fun _ hx => comap_determinantPowerSubgroup_le_ker_kpDeterminantCharacter p n η hη hx)
  let e := SmoothRep.equivOfIso ((_root_.CategoryTheory.ObjectProperty.ι _).mapIso i)
  exact WeakLift.equiv_of_common_values (NeZero.ne n) hr hl.2.2.1 hs hl'.2.2.1 hs'
    (WeakLift.common_value hζ hn hA hr K H c hH hG ε ω hω D e ω' hω' hχ hχ' ht hl'
      hs.isAdmissible hs'.isAdmissible)

end Langlands.KazhdanPatterson
