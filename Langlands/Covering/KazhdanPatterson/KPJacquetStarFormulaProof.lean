import Langlands.Covering.KazhdanPatterson.KPJacquetRootSum
import Langlands.Covering.KazhdanPatterson.KPJacquetLinearValues
import Langlands.Covering.KazhdanPatterson.KPJacquetFiniteLength
import Langlands.Covering.KazhdanPatterson.KPContractingBlockGeometry
import Langlands.Covering.KazhdanPatterson.KPContractingJacquetCharacterProof
import Langlands.Covering.KazhdanPatterson.KPRegularBlockStarProof

/-! # The Jacquet star formula on regular block powers -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open NormalizedTwoCocycle.Extension (projection)
open JacquetLanglands (IsRegularSemisimple HasCharacterValue)
open Filter LocalFieldTopology JacquetStar

attribute [local instance] trivialCoefficientAction

private theorem contractingScalars (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (l n : ℕ) [NeZero n] :
    ∃ a : Fin l → Fˣ,
      StrictMono (fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F)) ∧
      StrictMono (fun i => LocalField.residueNormalizedAbsoluteValue F ((a ^ n) i : F)) := by
  obtain ⟨b,hb⟩ := exists_scalar_abs_lt_one (F := F)
  have h : 1 < LocalField.residueNormalizedAbsoluteValue F ((b⁻¹ : Fˣ) : F) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact (one_lt_inv₀ ((LocalField.residueNormalizedAbsoluteValue F).pos b.ne_zero)).mpr hb
  refine ⟨fun i => b⁻¹ ^ i.val, ?_, ?_⟩
  · intro i j hij
    simp only [Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_pow_right₀ h hij
  · intro i j hij
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow, ← pow_mul]
    exact pow_lt_pow_right₀ h (Nat.mul_lt_mul_of_pos_right hij (NeZero.pos n))

set_option maxHeartbeats 2400000 in
/-- Descent of the ambient lifting formula by contracting translation. -/
theorem kpJacquetStarFormula_of (hgeo : KPContractingBlockGeometryStatement)
    (hcass : KPContractingJacquetCharacterStatement) (hstar : KPRegularBlockStarStatement) :
    KPJacquetStarFormulaStatement := by
  classical
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε T r B hB π L hlift J Jt x hx
  let _ := (D r).topology
  have := t2Space F
  have := generalLinear_t2Space F r
  have := generalLinear_locallyCompactSpace F r
  have := generalLinear_totallyDisconnectedSpace F r
  have := (D r).isTopologicalGroup
  have := (D r).t2Space
  have := (D r).locallyCompactSpace
  have := (D r).totallyDisconnectedSpace
  have : LocallyCompactSpace (leviPreimage B (G r)) :=
    ((B.isClosed_leviSubgroup F).preimage (D r).continuous_projection).locallyCompactSpace
  have : ∀ i, T2Space (GeneralLinear (B.size i) F) := fun _ => generalLinear_t2Space F _
  have : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) := fun _ =>
    generalLinear_locallyCompactSpace F _
  have : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) := fun _ =>
    generalLinear_totallyDisconnectedSpace F _
  obtain ⟨hirr, _, _, hL, hπ, hrel⟩ := hlift
  obtain ⟨a, ha, han⟩ := contractingScalars F B.length n
  let z := B.blockScalarLevi F a
  let zn := B.blockScalarLevi F (a ^ n)
  have hzn : zn = z ^ n := map_pow (B.blockScalarLevi F) a n
  obtain ⟨Z, hZ, _, hshift⟩ := kpLeviStar_translates hζ hn hA H hH c hc ψ hψ B hB a
  have hblock := hstar F n hζ hn hA H hH c hc ψ hψ r B hB
  have hg := hgeo F n
  let : ∀ i, Fintype {t : GeneralLinear (B.size i) F // t ^ n = x i ^ n} :=
    fun i => (hg.1 _ _ (hx i)).1.fintype
  have hreg (t : Roots B n x) (i : Fin B.length) : IsRegularSemisimple (tuple B t i) :=
    (hg.1 _ _ (hx i)).2 _ (t i).property
  let ρ : Representation ℂ (B.Levi F) (B.JacquetModule π.representation) :=
    T.normalizedJacquet B π.representation
  suffices general : ∀ (d : B.Levi F → ℂ) (u : ℂˣ) (hJ : IsAdmissible ρ),
      (∀ t : Roots B n x, ∀ j : ℕ, HasCharacterValue ρ hJ (z ^ j * tuple B t)
        ((u : ℂ) ^ j * d (tuple B t))) →
      HasKPLeviStarValue hn K H c (D r) ε B Jt x
        ((kpCharacterLiftConstant F r n c : ℂ)⁻¹ * traceSum B hn K H c ε x d) by
    let J₀ : SmoothRep.{0, 0, 0} ℂ (B.Levi F) := J
    constructor
    · intro hzero
      have : Subsingleton J₀ := hzero
      obtain ⟨hJ,hv⟩ := kpLinearValues_zero (G := B.Levi F) J₀
      have hh := general (fun _ => 0) 1 hJ (fun t j => by rw [mul_zero]; exact hv _)
      simpa only [traceSum, mul_zero, zero_mul, finsum_zero] using hh
    · rintro τ ⟨e⟩ hi
      obtain ⟨hJ, u, hv⟩ := kpLinearValues_external (B := B) (F := F) J₀ τ e hi a
      have hh := general (fun t => ∏ i, kpLinearCharacter (τ i) (t i)) u hJ
        (fun t => hv _ (hreg t))
      rw [traceSum_external] at hh
      exact hh
  intro d u hJ hd
  have hlinear : ∀ᶠ j : ℕ in atTop, ∀ (t : Roots B n x) (b : ℂ),
      HasCharacterValue π.representation hπ (B.leviEmbedding F (z ^ j * tuple B t)) b →
      (kpWeylDiscriminantFactor (B.leviEmbedding F (z ^ j * tuple B t)) : ℂ) * b =
        (∏ i, (kpWeylDiscriminantFactor (t i).val : ℂ)) * ((u : ℂ) ^ j * d (tuple B t)) := by
    apply eventually_all.mpr
    intro t
    filter_upwards [hg.2 r B hB a ha _ (hreg t),
      (hcass F r B hB a ha _ (hreg t)).2 π hπ hJ] with j hj hj'
    intro b hb
    rw [hj' b _ hb (hd t j), ← mul_assoc]
    exact congrArg (· * _) hj.2.2
  let v := (kpCharacterLiftConstant F r n c : ℂ)⁻¹ * traceSum B hn K H c ε x d
  have htail : ∀ᶠ j : ℕ in atTop, ∃ hV : IsAdmissible Jt.obj.representation,
      HasCharacterValue Jt.obj.representation hV (Z ^ j * kpLeviStar hn K H c B x)
        ((u : ℂ) ^ j * v) := by
    filter_upwards [hg.2 r B hB (a ^ n) han (x ^ n) hx,
      (hcass F r B hB (a ^ n) han (x ^ n) hx).1 n hn (G r) (D r) ε L hL,
      hlinear] with j hj hcov hlin
    let y := B.leviEmbedding F (z ^ j * x)
    have hp : y ^ n = B.leviEmbedding F (zn ^ j * x ^ n) := by
      rw [hzn, ← translate_pow B a j n x, map_pow]
    have hy : IsRegularSemisimple (y ^ n) := hp.symm ▸ hj.1
    have hs : kpTwistedStarMap hn (K r) H c y = (Z ^ j * kpLeviStar hn K H c B x).val := by
      rw [← hshift x hx j]
      exact kpLeviStar_ambient hn K H c B _ (hblock _ hy)
    obtain ⟨b, f, hb, hf, he⟩ := hrel y hy
    rw [hs] at hb
    have hp' : projection (G r) (Z ^ j * kpLeviStar hn K H c B x).val =
        B.leviEmbedding F (zn ^ j * x ^ n) := by
      rw [← hs, projection_kpTwistedStarMap, hp]
    obtain ⟨hV, hval⟩ := hcov _ hp' b hb
    refine ⟨hV, ?_⟩
    have ht (t : Roots B n x) : B.leviEmbedding F (z ^ j * tuple B t) ^ n = y ^ n := by
      rw [← map_pow, translate_pow, tuple_pow, hp, hzn]
    have eq := JacquetStar.compare B hn K H c ε x hx a j d ((u : ℂ) ^ j) b f
      (T.leviHalfModulus B (zn ^ j * x ^ n)) (fun g hg' => hj.2.1 g (hg'.trans hp))
      (by rw [hp]; exact hj.2.2) (fun t => hlin t _ (hf _ (ht t)))
      (fun t => kpLeviStar_ratio hn K H c B x (tuple B t) (fun i => (t i).property)
        (Z ^ j) ((Subgroup.center _).pow_mem hZ j) _ _ hs (by
          have hrt (i) : IsRegularSemisimple (tuple B t i ^ n) := (t i).property.symm ▸ hx i
          rw [← hshift _ hrt j]
          exact kpLeviStar_ambient hn K H c B _ (hblock _ ((ht t).symm ▸ hy)))) he
    rw [← eq]
    exact hval
  obtain ⟨_, hV, _⟩ := htail.exists
  refine ⟨hV, hasCharacterValue_of_central_tail Jt.obj hV
    (kpNormalizedJacquet_hasFiniteLength_of_isIrreducible (G r) (D r) hn ε B L hirr) Z _ hZ u v ?_⟩
  exact htail.mono fun _ h => h.choose_spec

/-- The normalized Jacquet character formula for regular block powers. -/
theorem kpJacquetStarFormula : KPJacquetStarFormulaStatement :=
  kpJacquetStarFormula_of kpContractingBlockGeometry kpContractingJacquetCharacter kpRegularBlockStar

end Langlands.KazhdanPatterson
