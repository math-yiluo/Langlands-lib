import Langlands.Covering.KazhdanPatterson.KPLinearJacquetDecay
import Langlands.Covering.KazhdanPatterson.KPJacquetStarDecay
import Langlands.Covering.KazhdanPatterson.KPJacquetStarFormulaProof
import Langlands.Covering.KazhdanPatterson.KPComparisonCenteredTensor
import Langlands.Covering.KazhdanPatterson.KPEllipticPowerFibre

/-! # Square integrability from a finite character comparison -/

namespace Langlands.KazhdanPatterson

open MeasureTheory
open scoped _root_.Topology
open GeneralLinear (BlockShape scalar)
open NormalizedTwoCocycle.Extension (projection)
open JacquetLanglands (IsRegularSemisimple HasCharacterValue)
open Filter LocalFieldTopology JacquetStar

attribute [local instance] trivialCoefficientAction

/-- The comparison has an arbitrary scalar, which can be absorbed into the
function on the linear root fiber before applying the Jacquet star formula. -/
private theorem rescale {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]
    (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (y : GeneralLinear r F) (f : GeneralLinear r F → ℂ) (C : ℂ) :
    let A := (kpCharacterLiftConstant F r n c : ℂ)
    C * (∑ᶠ (v : GeneralLinear r F) (_ : v ^ n = y ^ n),
      (kpWeylDiscriminantFactor v : ℂ) * f v * (ε.val (kpTwistedStarLiftRatio hn κ H c y v) : ℂ)) =
    A⁻¹ * (∑ᶠ (v : GeneralLinear r F) (_ : v ^ n = y ^ n),
      (kpWeylDiscriminantFactor v : ℂ) * (A * C * f v) *
        (ε.val (kpTwistedStarLiftRatio hn κ H c y v) : ℂ)) := by
  intro A
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.mpr (kpCharacterLiftConstant_pos F r n c).ne'
  rw [← finsum_subtype_eq_finsum_cond, ← finsum_subtype_eq_finsum_cond,
    mul_finsum, mul_finsum]
  apply congrArg finsum
  funext v
  field_simp

/-- A finite sum of genuine irreducible characters proportional on regular
stars to the root sum for one linear discrete series forces square integrability
of every member with unitary central character. -/
def KPFiniteCharacterDiscreteStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (r : ℕ), 0 < r →
    ∀ (π : SmoothRep.{0,0,0} ℂ (GeneralLinear r F)) (hπ : IsAdmissible π.representation),
      π.representation.IsIrreducible → JacquetLanglands.IsSquareIntegrable π.representation →
    ∀ (ι : Type) [Fintype ι] (L : ι → KPGenuineSmoothRep.{0,0} (G r) (D r).topology ε),
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    haveI := generalLinear_t2Space F r
    haveI := generalLinear_locallyCompactSpace F r
    haveI := generalLinear_totallyDisconnectedSpace F r
    haveI := (D r).t2Space
    haveI := (D r).locallyCompactSpace
    haveI := (D r).totallyDisconnectedSpace
    ∀ (hL : ∀ i, IsAdmissible (L i).obj.representation) (C : ℂ),
      (∀ i, (L i).obj.IsIrreducible) →
      (∀ y : GeneralLinear r F, IsRegularSemisimple (y ^ n) →
        ∃ (b : ι → ℂ) (f : GeneralLinear r F → ℂ),
          (∀ i, HasCharacterValue (L i).obj.representation (hL i)
            (kpTwistedStarMap hn (K r) H c y) (b i)) ∧
          (∀ t, t ^ n = y ^ n → HasCharacterValue π.representation hπ t (f t)) ∧
          (kpWeylDiscriminantFactor (y ^ n) : ℂ) * (∑ i, b i) =
            C * ∑ᶠ (v : GeneralLinear r F) (_ : v ^ n = y ^ n),
              (kpWeylDiscriminantFactor v : ℂ) * f v *
                (ε.val (kpTwistedStarLiftRatio hn (K r) H c y v) : ℂ)) →
    let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ],
      ∀ i, Nonempty (UnitaryCentralCharacter (L i).obj.representation) →
        (L i).obj.IsSquareIntegrableModuloCenter μ

set_option maxHeartbeats 3200000 in
theorem kpFiniteCharacterDiscrete : KPFiniteCharacterDiscreteStatement := by
  classical
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r hr π hπ hi hsq ι _ L
  let _ := (D r).topology
  have := t2Space F
  have := generalLinear_t2Space F r
  have := generalLinear_locallyCompactSpace F r
  have := generalLinear_totallyDisconnectedSpace F r
  have := (D r).isTopologicalGroup
  have := (D r).t2Space
  have := (D r).locallyCompactSpace
  have := (D r).totallyDisconnectedSpace
  let : MeasurableSpace ((G r).Extension ⧸ Subgroup.center (G r).Extension) := borel _
  have : BorelSpace ((G r).Extension ⧸ Subgroup.center (G r).Extension) := ⟨rfl⟩
  intro hL C hir hrel Q μ _ i hu
  refine kpJacquetStarDecay F n hζ hn hA H hH c hc ψ hψ D ε r hr ι L μ hL hir ?_ i hu
  intro l B x hx
  have hB : 0 < B.length := Nat.zero_lt_two
  have hlen : B.length = 2 := rfl
  let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
  have : LocallyCompactSpace (leviPreimage B (G r)) :=
    ((B.isClosed_leviSubgroup F).preimage (D r).continuous_projection).locallyCompactSpace
  have : ∀ i, T2Space (GeneralLinear (B.size i) F) := fun _ => generalLinear_t2Space F _
  have : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) := fun _ =>
    generalLinear_locallyCompactSpace F _
  have : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) := fun _ =>
    generalLinear_totallyDisconnectedSpace F _
  let a : Fin B.length → Fˣ := fun k => if k.val < 1 then
    (LocalFieldData.ofInstances F).uniformizerUnit else 1
  have ha : StrictMono (fun k => LocalField.residueNormalizedAbsoluteValue F (a k : F)) := by
    intro p q hpq
    simp only [a, ite_eq_left (show p.val < 1 by omega), ite_eq_right (show ¬ q.val < 1 by omega),
      Units.val_one, map_one]
    exact residueNormalizedAbsoluteValue_uniformizerUnit_lt_one (F := F)
  have han : StrictMono (fun k => LocalField.residueNormalizedAbsoluteValue F ((a ^ n) k : F)) := by
    intro p q hpq
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_pow_left₀ (ha hpq) ((LocalField.residueNormalizedAbsoluteValue F).nonneg _) (NeZero.ne n)
  let z := B.blockScalarLevi F a
  let zn := B.blockScalarLevi F (a ^ n)
  have hzn : zn = z ^ n := map_pow (B.blockScalarLevi F) a n
  obtain ⟨Z, hZ, _, hshift⟩ := kpLeviStar_translates hζ hn hA H hH c hc ψ hψ B hB a
  have hblock := kpRegularBlockStar F n hζ hn hA H hH c hc ψ hψ r B hB
  have hg := kpContractingBlockGeometry F n
  let : ∀ i, Fintype {t : GeneralLinear (B.size i) F // t ^ n = x i ^ n} :=
    fun i => (hg.1 _ _ (hx i)).1.fintype
  have hreg (t : Roots B n x) (i : Fin B.length) : IsRegularSemisimple (tuple B t i) :=
    (hg.1 _ _ (hx i)).2 _ (t i).property
  obtain ⟨hJ,u,d,hu',hd⟩ := kpLinearJacquetDecay F r hr B (by omega) π hi hsq
  have hcass := kpContractingJacquetCharacter
  have hlinear : ∀ᶠ j : ℕ in atTop, ∀ (t : Roots B n x) (b : ℂ),
      HasCharacterValue π.representation hπ (B.leviEmbedding F (z ^ j * tuple B t)) b →
      (kpWeylDiscriminantFactor (B.leviEmbedding F (z ^ j * tuple B t)) : ℂ) * b =
        (∏ i, (kpWeylDiscriminantFactor (t i).val : ℂ)) * (u ^ j * d (tuple B t)) := by
    apply eventually_all.mpr
    intro t
    filter_upwards [hg.2 r B hB a ha _ (hreg t),
      (hcass F r B hB a ha _ (hreg t)).2 π hπ hJ] with j hj hj'
    intro b hb
    rw [hj' b _ hb (hd _ (hreg t) j), ← mul_assoc]
    exact congrArg (· * _) hj.2.2
  let v := (kpCharacterLiftConstant F r n c : ℂ)⁻¹ * traceSum B hn K H c ε x d
  let A := (kpCharacterLiftConstant F r n c : ℂ) * C
  refine ⟨fun j => A * u ^ j * v, ?_, ?_⟩
  · simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu').const_mul A).mul_const v
  filter_upwards [hg.2 r B hB (a ^ n) han (x ^ n) hx,
    eventually_all.mpr (fun k => (hcass F r B hB (a ^ n) han (x ^ n) hx).1
      n hn (G r) (D r) ε (L k) (hL k)), hlinear] with j hj hcov hlin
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
  have ht (t : Roots B n x) : B.leviEmbedding F (z ^ j * tuple B t) ^ n = y ^ n := by
    rw [← map_pow, translate_pow, tuple_pow, hp, hzn]
  let M := T.leviHalfModulus B (zn ^ j * x ^ n)
  refine ⟨fun k => ((M⁻¹ : ℂˣ) : ℂ) * b k, ?_, ?_⟩
  · intro k
    change ∃ hV, HasCharacterValue _ hV (kpLeviStar hn K H c B (z ^ j * x)) _
    rw [hshift x hx j]
    exact hcov k _ hp' _ (hb k)
  rw [← Finset.mul_sum]
  refine JacquetStar.compare B hn K H c ε x hx a j d (A * u ^ j) (∑ k, b k)
    (fun g => A * f g) M (fun g hg' => hj.2.1 g (hg'.trans hp))
    (by rw [hp]; exact hj.2.2) ?_ ?_ (he.trans (rescale hn (K r) H c ε y f C))
  · intro t
    rw [mul_left_comm _ A, hlin t _ (hf _ (ht t))]
    ring
  · intro t
    exact kpLeviStar_ratio hn K H c B x (tuple B t) (fun k => (t k).property)
      (Z ^ j) ((Subgroup.center _).pow_mem hZ j) _ _ hs (by
        have hrt (k) : IsRegularSemisimple (tuple B t k ^ n) := (t k).property.symm ▸ hx k
        rw [← hshift _ hrt j]
        exact kpLeviStar_ambient hn K H c B _ (hblock _ ((ht t).symm ▸ hy)))

end Langlands.KazhdanPatterson
