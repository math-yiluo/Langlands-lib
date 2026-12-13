import Langlands.Representation.Clifford.FiniteIndexTransferCoinvariants
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.LinearAlgebra.FiniteRankTraceExact
import Langlands.JacquetLanglands.LocalCharacter
import Langlands.Representation.Hecke.NormalQuotientBalance
import Langlands.Representation.Hecke.RenardTestDecompositionProof
import Langlands.HarmonicAnalysis.Distribution.Haar
import Langlands.Topology.LocallyProfiniteProof
import Langlands.Covering.KazhdanPatterson.BlockTensorTransfer
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorAdmissibility
import Langlands.Covering.KazhdanPatterson.BlockPowerComparison
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons
import Langlands.Covering.KazhdanPatterson.KPTensorStarTraceStatement
import Langlands.BaseChange.ExternalTensorTwistedCharacter

/-! # Character proportionality on block stars

Compare finite-rank traces by averaging a splitting, then transfer local character values
through the product of the determinant-power covers.
-/

noncomputable section
namespace Langlands.KazhdanPatterson.StarTrace
open Representation Clifford

variable {G Γ V W : Type} [Group G] [Group Γ] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (N : Subgroup G) [N.Normal] [N.FiniteIndex] (M : Subgroup Γ) [M.FiniteIndex]
  (ρ : Representation ℂ Γ V) (T : Representation ℂ N V) (τ : Representation ℂ G W)

local notation "R" => τ.comp N.subtype

private theorem splitting (hρ : ρ.IsIrreducible) (hτ : τ.IsIrreducible)
    (hm : ∀ x : M, ∃ h : N, ρ x = T h) (g : Γ → G)
    (hg : ∀ (w : Γ) (h h' : N), (h' : G) = g w * h * (g w)⁻¹ → ρ w * T h = T h' * ρ w)
    (f : IntertwiningMap T R) (hf : f ≠ 0) :
    ∃ (a : (Γ ⧸ M) → IntertwiningMap T R) (b : (Γ ⧸ M) → IntertwiningMap R T),
      letI := Fintype.ofFinite (Γ ⧸ M)
      ∀ v, ∑ i, b i (a i v) = v := by
  classical
  let Q := Γ ⧸ M
  let : Fintype Q := Fintype.ofFinite Q
  let : IsSemisimpleModule (MonoidAlgebra ℂ N) (asModule R) :=
    FiniteIndexRestriction.isSemisimpleModule_asModule τ N hτ
  let a := fun q : Q => translateIntertwiner N ρ T τ f q.out (g q.out) (hg q.out)
  let j : asModule T →ₗ[MonoidAlgebra ℂ N] (Q → asModule R) :=
    LinearMap.pi fun q => IntertwiningMap.equivLinearMapAsModule _ _ (a q)
  have hj : Function.Injective j := by
    intro x y he
    apply T.asModuleEquiv.injective
    apply translateIntertwinerToProduct_injective N M ρ T τ f g hg hρ hm hf
    funext q
    exact congrArg (asModuleEquiv R) (congrFun he q)
  obtain ⟨l, hl⟩ := IsSemisimpleModule.extension_property j hj
    (LinearMap.id : asModule T →ₗ[MonoidAlgebra ℂ N] asModule T)
  let b := fun q : Q => (IntertwiningMap.equivLinearMapAsModule R T).symm
    (l ∘ₗ LinearMap.single (MonoidAlgebra ℂ N) (fun _ : Q => asModule R) q)
  refine ⟨a, b, fun v => ?_⟩
  let x := T.asModuleEquiv.symm v
  have he : l (j x) = x := DFunLike.congr_fun hl x
  rw [← Finset.univ_sum_single (j x), map_sum] at he
  have he' := congrArg T.asModuleEquiv he
  rw [map_sum, show T.asModuleEquiv x = v from T.asModuleEquiv.apply_symm_apply v] at he'
  exact he'

variable [TopologicalSpace G]

private theorem scalar_sum (hτ : τ.IsIrreducible) (ha : IsAdmissible τ)
    (A : IntertwiningMap R R) :
    letI := Fintype.ofFinite (G ⧸ N)
    ∃ c : ℂ, ∀ w : W, ∑ q : G ⧸ N, τ q.out (A (τ q.out⁻¹ w)) = c • w := by
  classical
  let := Fintype.ofFinite (G ⧸ N)
  let D (x : G) := τ x ∘ₗ A.toLinearMap ∘ₗ τ x⁻¹
  have hD (x : G) : D (QuotientGroup.mk x : G ⧸ N).out = D x := by
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N x
    rw [hn]
    ext w
    change τ (x * n) (A (τ (x * n : G)⁻¹ w)) = τ x (A (τ x⁻¹ w))
    rw [mul_inv_rev, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    have he := A.isIntertwining _ _ n⁻¹ (τ x⁻¹ w)
    change A (τ (n : G)⁻¹ _) = τ (n : G)⁻¹ _ at he
    rw [he, ← Module.End.mul_apply (τ (n : G)), ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  let P := ∑ q : G ⧸ N, D q.out
  have hp (x : G) (w : W) : P (τ x w) = τ x (P w) := by
    simp only [P, LinearMap.sum_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk x : G ⧸ N)).symm _ _ ?_
    intro q
    change D q.out _ = τ x (D ((QuotientGroup.mk x)⁻¹ * q : G ⧸ N).out w)
    have he : (QuotientGroup.mk x)⁻¹ * q = QuotientGroup.mk (x⁻¹ * q.out) := by simp
    rw [he, hD]
    simp only [D, LinearMap.comp_apply, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
    rw [← Module.End.mul_apply (τ x), ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  let U := P.intertwiningMap_of_isIntertwiningMap τ τ hp
  obtain ⟨c, hc⟩ := (admissibleSchur_scalarEndomorphism τ ha hτ U).exists
  refine ⟨c, fun w => ?_⟩
  have he : P w = c • w := congrArg (fun z : IntertwiningMap τ τ => z w) hc
  simp only [P, D, LinearMap.sum_apply, LinearMap.comp_apply] at he
  exact he

private def trWith (P : finiteRankEnd V) : Module.End ℂ V →ₗ[ℂ] ℂ :=
  FiniteRankEnd.trace.comp (show Module.End ℂ V →ₗ[ℂ] finiteRankEnd V from {
    toFun := fun A => ⟨A.comp P.val, LinearMap.HasNoetherianRange.comp_left P.property A⟩
    map_add' := fun _ _ => Subtype.ext rfl
    map_smul' := fun _ _ => Subtype.ext rfl })

private theorem trWith_id (P : finiteRankEnd V) :
    trWith P LinearMap.id = FiniteRankEnd.trace P := rfl

private theorem trWith_pair (P : finiteRankEnd V) (S : finiteRankEnd W)
    (a : V →ₗ[ℂ] W) (b : W →ₗ[ℂ] V) (ha : ∀ v, a (P.val v) = S.val (a v)) :
    trWith S (a ∘ₗ b) = trWith P (b ∘ₗ a) := by
  have hf : (b.comp S.val).HasNoetherianRange :=
    LinearMap.HasNoetherianRange.comp_left S.property b
  refine (FiniteRankEnd.trace_comp_of_hasNoetherianRange _ hf a).trans ?_
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  ext v
  exact congrArg b (ha v).symm

omit [TopologicalSpace G] [N.FiniteIndex] in
private theorem conjugate_trace {ι : Type} [Fintype ι]
    (a : ι → IntertwiningMap T R) (b : ι → IntertwiningMap R T)
    (hab : ∀ v, ∑ i, b i (a i v) = v)
    (w : Γ) (x : G) (hx : ∀ h h' : N, (h' : G) = x * h * x⁻¹ → ρ w * T h = T h' * ρ w)
    (P : finiteRankEnd V) (S : finiteRankEnd W)
    (hPS : ∀ (f : IntertwiningMap T R) v, f (P.val v) = S.val (f v)) :
    trWith S (τ x ∘ₗ (∑ i, (a i).toLinearMap ∘ₗ (b i).toLinearMap) ∘ₗ τ x⁻¹) =
      FiniteRankEnd.trace P := by
  let a' (i : ι) := translateIntertwiner N ρ T τ (a i) w x hx
  let b' (i : ι) := ρ w ∘ₗ (b i).toLinearMap ∘ₗ τ x⁻¹
  have h₁ : ∑ i, (a' i).toLinearMap ∘ₗ b' i =
      τ x ∘ₗ (∑ i, (a i).toLinearMap ∘ₗ (b i).toLinearMap) ∘ₗ τ x⁻¹ := by
    ext z
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change τ x (a i (ρ w⁻¹ (ρ w (b i (τ x⁻¹ z))))) = _
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rfl
  have h₂ : ∑ i, b' i ∘ₗ (a' i).toLinearMap = LinearMap.id := by
    ext v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
    calc
      _ = ∑ i, ρ w (b i (a i (ρ w⁻¹ v))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change ρ w (b i (τ x⁻¹ (τ x (a i (ρ w⁻¹ v))))) = _
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      _ = _ := by rw [← map_sum, hab, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
        map_one, Module.End.one_apply]
  rw [← h₁, ← trWith_id, ← h₂, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => trWith_pair P S _ _ (hPS (a' i))

/-- The same proportionality holds for any two finite-rank operators compatible
with all restriction intertwiners. -/
theorem proportional (hρ : ρ.IsIrreducible) (hτ : τ.IsIrreducible) (ha : IsAdmissible τ)
    (hm : ∀ x : M, ∃ h : N, ρ x = T h) (g : Γ → G)
    (hg : ∀ (w : Γ) (h h' : N), (h' : G) = g w * h * (g w)⁻¹ → ρ w * T h = T h' * ρ w)
    (hl : ∀ x : G, ∃ w : Γ, ∀ h h' : N, (h' : G) = x * h * x⁻¹ → ρ w * T h = T h' * ρ w)
    (f : IntertwiningMap T R) (hf : f ≠ 0) :
    ∃ c : ℂ, ∀ (P : finiteRankEnd V) (S : finiteRankEnd W),
      (∀ (a : IntertwiningMap T R) v, a (P.val v) = S.val (a v)) →
      c * FiniteRankEnd.trace S = FiniteRankEnd.trace P := by
  classical
  let : Fintype (G ⧸ N) := Fintype.ofFinite _
  let : Fintype (Γ ⧸ M) := Fintype.ofFinite _
  obtain ⟨a, b, hab⟩ := splitting N M ρ T τ hρ hτ hm g hg f hf
  let A : IntertwiningMap R R := ∑ i, (a i).comp (b i)
  obtain ⟨c, hc⟩ := scalar_sum N τ hτ ha A
  have hA : A.toLinearMap = ∑ i, (a i).toLinearMap ∘ₗ (b i).toLinearMap := by
    ext z
    change (∑ i, (a i).comp (b i)) z = _
    rw [IntertwiningMap.sum_apply, LinearMap.sum_apply]
    rfl
  have hs : ∑ q : G ⧸ N, τ q.out ∘ₗ A.toLinearMap ∘ₗ τ q.out⁻¹ = c • LinearMap.id := by
    ext z
    rw [LinearMap.sum_apply]
    exact hc z
  have hn : (Fintype.card (G ⧸ N) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨c / Fintype.card (G ⧸ N), fun P S hPS => ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hn, mul_comm (FiniteRankEnd.trace P)]
  have he := congrArg (trWith S) hs.symm
  rw [map_smul, trWith_id, smul_eq_mul, map_sum, hA] at he
  rw [he, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨w, hw⟩ := hl q.out
  exact conjugate_trace N ρ T τ a b hab w q.out hw P S hPS

end Langlands.KazhdanPatterson.StarTrace
end

noncomputable section
namespace Langlands.KazhdanPatterson.StarTrace
open MeasureTheory HarmonicAnalysis Hecke JacquetLanglands

variable {G Γ H V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [T2Space Γ] [LocallyCompactSpace Γ] [TotallyDisconnectedSpace Γ]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private theorem na : NonarchimedeanGroup G := by
  refine ⟨fun U hU => ?_⟩
  obtain ⟨J, -, hJ⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
  exact ⟨J, hJ⟩

section Test
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

private def test (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (x : G) : SchwartzBruhat G :=
  TestFunction.leftTranslate x (HeckeAlgebra.normalizedIndicator μ K hK)

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [BorelSpace G]
    [μ.IsHaarMeasure] in
private theorem test_support (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (x : G)
    {U : Set G} (h : ∀ k ∈ K, x * k ∈ U) : Function.support (test μ K hK x) ⊆ U := by
  intro z hz
  have hk : x⁻¹ * z ∈ K := by
    by_contra hn
    apply hz
    change HeckeAlgebra.normalizedIndicator μ K hK (x⁻¹ * z) = 0
    rw [HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hn, mul_zero]
  simpa using h _ hk

private theorem test_mass (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (x : G) :
    Distribution.ofMeasure μ (test μ K hK x) = 1 := by
  let : NonarchimedeanGroup G := na
  rw [Distribution.ofMeasure_apply, ← integral_mul_left_eq_self (fun z => test μ K hK x z) x]
  change (∫ z, HeckeAlgebra.normalizedIndicator μ K hK (x⁻¹ * (x * z)) ∂μ) = 1
  simp only [inv_mul_cancel_left]
  exact Homomorphism.integral_normalizedIndicator μ K hK

omit [BorelSpace G] in
private theorem expand (f : SchwartzBruhat G) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hf : ∀ k : K, TestFunction.rightTranslate (k : G) f = f) :
    ∃ (n : ℕ) (g : Fin n → G) (d : Fin n → ℂ), (∀ i, g i ∈ Function.support f) ∧
      f = ∑ i, d i • test μ K hK (g i) := by
  obtain ⟨n, g, c, -, -, hs, he⟩ := RenardTestDecomposition.rightInvariantExpansion G K hK f hf
  let m := (μ.real (K : Set G) : ℂ)
  have hm : m ≠ 0 := HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hK
  refine ⟨n, g, fun i => c i * m, fun i => ?_, ?_⟩
  · rw [hs]
    exact Set.mem_iUnion.mpr ⟨i, 1, (mul_one _).symm⟩
  ext z
  let ev : SchwartzBruhat G →ₗ[ℂ] ℂ := ⟨⟨fun φ => φ z, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change f z = ev _
  rw [he, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = c i * m * (m⁻¹ * (K : Set G).indicator (fun _ => 1) ((g i)⁻¹ * z))
  rw [← mul_assoc, mul_assoc (c i), mul_inv_cancel₀ hm, mul_one]
  have h : (∃ k : K, z = g i * (k : G)) ↔ (g i)⁻¹ * z ∈ K := by
    constructor
    · rintro ⟨k, rfl⟩
      simp
    · exact fun hz => ⟨⟨_, hz⟩, (mul_inv_cancel_left _ _).symm⟩
  by_cases hz : (g i)⁻¹ * z ∈ K
  · rw [Set.indicator_of_mem (show z ∈ {y | ∃ k : K, y = g i * (k : G)} from h.mpr hz),
      Set.indicator_of_mem (show (g i)⁻¹ * z ∈ (K : Set G) from hz)]
  · rw [Set.indicator_of_notMem (show z ∉ {y | ∃ k : K, y = g i * (k : G)} from mt h.mp hz),
      Set.indicator_of_notMem (show (g i)⁻¹ * z ∉ (K : Set G) from hz)]

private theorem nonzero (ρ : Representation ℂ G V) (ha : IsAdmissible ρ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (v : V) (hv : v ≠ 0)
    (hk : v ∈ fixedVectors ρ K.toSubgroup) :
    Character.distribution μ ρ ha (test μ K hK 1) ≠ 0 := by
  let E := fixedVectors ρ K.toSubgroup
  let : FiniteDimensional ℂ E := ha.2 K
  have : Nontrivial E := ⟨⟨⟨v, hk⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  let p := fixedProjection μ ρ ha.1 K hK
  have he : (Character.finiteRankIntegratedAction μ ρ ha (test μ K hK 1)).val = E.subtype.comp p := by
    ext w
    have he := integratedAction_leftTranslate μ ρ ha.1 1 (HeckeAlgebra.normalizedIndicator μ K hK) w
    rw [map_one] at he
    exact he
  have hid : p.comp E.subtype = LinearMap.id := LinearMap.ext (fixedProjection_fixed μ ρ ha.1 K hK)
  rw [Character.distribution_apply, FiniteRankEnd.trace_eq_of_factorization _ p E.subtype he,
    hid, LinearMap.trace_id]
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := E)).ne'

end Test

private def imageSub (q : H →* G) (ho : IsOpenMap q) (K : OpenSubgroup H) : OpenSubgroup G :=
  ⟨K.toSubgroup.map q, ho _ K.isOpen⟩

variable (i : H →* Γ) (q : H →* G) (hi : Continuous i) (hio : IsOpenMap i)
  (hq : Continuous q) (hqo : IsOpenMap q)
  (ρ : Representation ℂ Γ V) (τ : Representation ℂ G W)
  (ha : IsAdmissible ρ) (hb : IsAdmissible τ) (c : ℂ)
  (hc : ∀ (P : finiteRankEnd V) (S : finiteRankEnd W),
      (∀ (a : Representation.IntertwiningMap (ρ.comp i) (τ.comp q)) v,
        a (P.val v) = S.val (a v)) → c * FiniteRankEnd.trace S = FiniteRankEnd.trace P)

include hc in
private theorem coset [MeasurableSpace Γ] [BorelSpace Γ] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure Γ) [ν.IsHaarMeasure] (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup H) (hK : IsCompact (K : Set H)) (y : H) :
    c * Character.distribution μ τ hb (test μ (imageSub q hqo K) (hK.image hq) (q y)) =
      Character.distribution ν ρ ha (test ν (imageSub i hio K) (hK.image hi) (i y)) := by
  let : NonarchimedeanGroup Γ := na
  let : NonarchimedeanGroup G := na
  let : NonarchimedeanGroup H := na
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let m : Measure H := Measure.haar
  let I := imageSub i hio K
  let J := imageSub q hqo K
  have hI : IsCompact (I : Set Γ) := hK.image hi
  have hJ : IsCompact (J : Set G) := hK.image hq
  apply hc (Character.finiteRankIntegratedAction ν ρ ha (test ν I hI (i y)))
    (Character.finiteRankIntegratedAction μ τ hb (test μ J hJ (q y)))
  intro a v
  have eI := Homomorphism.heckeAction_comp_normalizedIndicator ν m i hi ρ ha.1 K hK I hI
    (fun k hk => ⟨k, hk, rfl⟩) (fun _ hx => hx) v
  have eJ := Homomorphism.heckeAction_comp_normalizedIndicator μ m q hq τ hb.1 K hK J hJ
    (fun k hk => ⟨k, hk, rfl⟩) (fun _ hx => hx) (a v)
  have em := integratedAction_intertwiner m (isSmooth_comp i hi ha.1) (isSmooth_comp q hq hb.1)
    a (HeckeAlgebra.normalizedIndicator m K hK) v
  have ee : a (heckeAction ν ρ ha.1 (HeckeAlgebra.normalizedIndicator ν I hI) v) =
      heckeAction μ τ hb.1 (HeckeAlgebra.normalizedIndicator μ J hJ) (a v) := by
    rw [← eI, ← eJ]
    exact em
  refine (congrArg a (integratedAction_leftTranslate ν ρ ha.1 (i y)
    (HeckeAlgebra.normalizedIndicator ν I hI) v)).trans ?_
  refine Eq.trans ?_ (integratedAction_leftTranslate μ τ hb.1 (q y)
    (HeckeAlgebra.normalizedIndicator μ J hJ) (a v)).symm
  exact (a.isIntertwining _ _ y _).trans (congrArg (τ (q y)) ee)

include hi hio hq hqo ha hb hc in
/-- Transfer a trace comparison through two open homomorphisms from a common group.
No choice of compatible Haar measures is needed. -/
theorem transfer [Nontrivial V] :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ y : H, ∀ b : ℂ, HasCharacterValue ρ ha (i y) b →
      HasCharacterValue τ hb (q y) (u * b) := by
  classical
  let : MeasurableSpace Γ := borel Γ
  have : BorelSpace Γ := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let ν : Measure Γ := Measure.haar
  have hn : c ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨L, hL⟩ := ha.1 v
    obtain ⟨K, hKL, hK, -⟩ := TestFunction.commonCompactOpenBiInvariance H ∅ (L.comap i hi)
    have hfix : v ∈ fixedVectors ρ (imageSub i hio K).toSubgroup := by
      rintro ⟨_, k, hk, rfl⟩
      exact hL ⟨i k, hKL hk⟩
    have he := coset i q hi hio hq hqo ρ τ ha hb c hc ν Measure.haar K hK 1
    intro h
    rw [h, zero_mul, map_one i] at he
    exact nonzero ν ρ ha _ _ v hv hfix he.symm
  refine ⟨c⁻¹, inv_ne_zero hn, fun y b hy μ _ => ?_⟩
  obtain ⟨U, hU, hyU, hu⟩ := hy ν
  obtain ⟨L, -, hL⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig H).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2
    ((fun k => i (y * k)) ⁻¹' U) ((hU.preimage (hi.comp (continuous_const.mul continuous_id))).mem_nhds
      (show i (y * 1) ∈ U by simpa))
  let J := imageSub q hqo L
  let O := (fun z => q y * z) '' (J : Set G)
  refine ⟨O, (Homeomorph.mulLeft (q y)).isOpenMap _ J.isOpen,
    ⟨1, J.one_mem, mul_one _⟩, fun f hf => ?_⟩
  obtain ⟨K₀, -, -, hbi⟩ := TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  obtain ⟨K, hKL, hK, -⟩ := TestFunction.commonCompactOpenBiInvariance H ∅ (L ⊓ K₀.comap q hq)
  let I := imageSub i hio K
  let D := imageSub q hqo K
  have hD : IsCompact (D : Set G) := hK.image hq
  have hfix (k : D) : TestFunction.rightTranslate (k : G) f = f := by
    obtain ⟨k, a, ha', rfl⟩ := k
    ext z
    exact (hbi f (by simp)).2 ⟨q a, (hKL ha').2⟩ z
  obtain ⟨n, x, d, hx, he⟩ := expand μ f D hD hfix
  have ht (j : Fin n) : Character.distribution μ τ hb (test μ D hD (x j)) = c⁻¹ * b := by
    obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := hf (hx j)
    have hxj : x j = q (y * k) := by rw [map_mul]; exact h.symm
    have hs : Function.support (test ν I (hK.image hi) (i (y * k))) ⊆ U := by
      apply test_support
      rintro _ ⟨l, hl, rfl⟩
      rw [← map_mul, mul_assoc]
      exact hL (L.mul_mem hk (hKL hl).1)
    rw [hxj, ← inv_mul_cancel_left₀ hn (Character.distribution μ τ hb (test μ D hD (q (y * k))))]
    congr 1
    refine (coset i q hi hio hq hqo ρ τ ha hb c hc ν μ K hK (y * k)).trans ?_
    rw [hu _ hs, ← Distribution.ofMeasure_apply, test_mass ν I (hK.image hi) (i (y * k)), mul_one]
  change Character.distribution μ τ hb f = _ * Distribution.ofMeasure μ f
  rw [he, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, ht, test_mass, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

end Langlands.KazhdanPatterson.StarTrace
end

noncomputable section
namespace Langlands.KazhdanPatterson.StarTrace
open Representation JacquetLanglands
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction
set_option backward.isDefEq.respectTransparency false

section Bridge
variable {G Γ H V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [T2Space Γ] [LocallyCompactSpace Γ] [TotallyDisconnectedSpace Γ]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private theorem bridge (N : Subgroup G) [N.Normal] [N.FiniteIndex] (M : Subgroup Γ) [M.FiniteIndex]
    (ρ : Representation ℂ Γ V) (T : Representation ℂ N V) (τ : Representation ℂ G W)
    (hρ : ρ.IsIrreducible) (hτ : τ.IsIrreducible) (ha : IsAdmissible ρ) (hb : IsAdmissible τ)
    (hm : ∀ x : M, ∃ h : N, ρ x = T h) (g : Γ → G)
    (hg : ∀ (w : Γ) (h h' : N), (h' : G) = g w * h * (g w)⁻¹ → ρ w * T h = T h' * ρ w)
    (hl : ∀ x : G, ∃ w : Γ, ∀ h h' : N, (h' : G) = x * h * x⁻¹ → ρ w * T h = T h' * ρ w)
    (f : IntertwiningMap T (τ.comp N.subtype)) (hf : f ≠ 0)
    (i : H →* Γ) (p : H →* N) (hi : Continuous i) (hio : IsOpenMap i)
    (hq : Continuous (N.subtype.comp p)) (hqo : IsOpenMap (N.subtype.comp p))
    (he : ∀ y, T (p y) = ρ (i y)) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ y : H, ∀ b : ℂ, HasCharacterValue ρ ha (i y) b →
      HasCharacterValue τ hb (p y) (u * b) := by
  obtain ⟨c, hc⟩ := proportional N M ρ T τ hρ hτ hb hm g hg hl f hf
  have : ρ.IsIrreducible := hρ
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Γ) ρ.asModule
  apply transfer i (N.subtype.comp p) hi hio hq hqo ρ τ ha hb c
  intro P S hPS
  apply hc P S
  intro a v
  exact hPS (a.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ (by
    intro y z
    change a (ρ (i y) z) = τ (p y) (a z)
    rw [← he]
    exact a.isIntertwining _ _ (p y) z)) v

end Bridge

open NormalizedTwoCocycle.Extension (sectionMap)

private theorem conjugators {F A : Type} [Field F] [CommGroup A] {r : ℕ}
    (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)
    (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
    (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
      (MonoidHom.id A) (B.leviEmbedding F)) (l : leviPreimage B σ) :
    ∃ w, ∀ h : leviPreimage B σ, l * h * l⁻¹ =
      blockCoverLift B κ H c σ m w * h * (blockCoverLift B κ H c σ m w)⁻¹ := by
  obtain ⟨g, hg⟩ := l.property
  let w := fun i => sectionMap (twistedBlockCocycle B κ H c i) (g i)
  let t := blockCoverLift B κ H c σ m w
  have hp : projection σ t = projection σ l := hg
  have hk : ((t⁻¹ * l : leviPreimage B σ) : σ.Extension) ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hp, inv_mul_cancel]
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
  obtain ⟨a, ha⟩ := hk
  have hz : ((t⁻¹ * l : leviPreimage B σ) : σ.Extension) ∈ Subgroup.center σ.Extension :=
    ha ▸ σ.inl_mem_center a
  refine ⟨w, fun h => ?_⟩
  have he : h * (t⁻¹ * l) = (t⁻¹ * l) * h := Subtype.ext (Subgroup.mem_center_iff.mp hz h)
  change l * h * l⁻¹ = t * h * t⁻¹
  calc
    _ = t * ((t⁻¹ * l) * h) * l⁻¹ := by group
    _ = _ := by rw [← he]; group

section Stars
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n r : ℕ} (hn : (n : F) ≠ 0)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (B : BlockShape r)
local notation "κ" => fun i : Fin B.length => K (B.size i)

private def starTuple (x : B.Levi F) : ∀ i, powerFactorPreimage B n (κ) H c i := fun i =>
  ⟨kpTwistedStarMap hn (K (B.size i)) H c (x i), by
    change projection _ (kpTwistedStarMap hn (K (B.size i)) H c (x i)) ∈
      determinantPowerSubgroup n (B.size i) F
    rw [projection_kpTwistedStarMap, mem_determinantPowerSubgroup]
    exact ⟨_, (map_pow _ _ _).symm⟩⟩

private theorem starLift
    (m m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B (κ) H c) ((K r).pointwiseMul (determinantTwist H c))
      (MonoidHom.id _) (B.leviEmbedding F)) (hm' : ∀ g, m'.cochain g = 1)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (x : B.Levi F) :
    blockCoverLift B (κ) H c ((K r).pointwiseMul (determinantTwist H c)) m (fun i => (starTuple hn K H c B x i).val) =
      kpLeviStar hn K H c B x := by
  let y := starTuple hn K H c B x
  have hy : (fun i => (y i).val.right) = x ^ n :=
    funext fun i => projection_kpTwistedStarMap hn (K (B.size i)) H c (x i)
  let z : BlockPowerLevi B n F := fun i => ⟨x i ^ n, ⟨_, (map_pow _ _ _).symm⟩⟩
  have hm : m.cochain (x ^ n) = 1 :=
    (comparisonCochain_eq_on_blockPower B ((K r).pointwiseMul (determinantTwist H c)) (κ) H c m m' n hn hA z).trans (hm' _)
  apply Subtype.ext
  apply NormalizedTwoCocycle.Extension.ext
  · change (∏ i, (y i).val.left) * m.cochain (fun i => (y i).val.right) = ∏ i, (y i).val.left
    rw [hy, hm, mul_one]
  · exact congrArg (B.leviEmbedding F) hy

end Stars
end Langlands.KazhdanPatterson.StarTrace

namespace Langlands.KazhdanPatterson
open StarTrace BaseChange JacquetLanglands
attribute [local instance] trivialCoefficientAction
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- One nonzero scalar compares the Levi character with the product of block star values. -/
theorem kpTensorStarTrace : KPTensorStarTraceStatement := by
  classical
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r B hB π hπ ω m τ hτ
  let κ := fun i : Fin B.length => K (B.size i)
  let Dᵢ := fun i : Fin B.length => D (B.size i)
  let γ := fun i : Fin B.length => (G (B.size i)).Extension
  let : TopologicalSpace (G r).Extension := (D r).topology
  let : ∀ i, TopologicalSpace (γ i) := fun i => (Dᵢ i).topology
  have : T2Space F := LocalFieldTopology.t2Space F
  have : ∀ s, T2Space (GeneralLinear s F) := LocalFieldTopology.generalLinear_t2Space F
  have : ∀ s, LocallyCompactSpace (GeneralLinear s F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F
  have : ∀ s, TotallyDisconnectedSpace (GeneralLinear s F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F
  have : IsTopologicalGroup (G r).Extension := (D r).isTopologicalGroup
  have : T2Space (G r).Extension := (D r).t2Space
  have : LocallyCompactSpace (G r).Extension := (D r).locallyCompactSpace
  have : TotallyDisconnectedSpace (G r).Extension := (D r).totallyDisconnectedSpace
  have : LocallyCompactSpace (leviPreimage B (G r)) :=
    ((B.isClosed_leviSubgroup F).preimage (D r).continuous_projection).locallyCompactSpace
  have : ∀ i, IsTopologicalGroup (γ i) := fun i => (Dᵢ i).isTopologicalGroup
  have : ∀ i, T2Space (γ i) := fun i => (Dᵢ i).t2Space
  have : ∀ i, LocallyCompactSpace (γ i) := fun i => (Dᵢ i).locallyCompactSpace
  have : ∀ i, TotallyDisconnectedSpace (γ i) := fun i => (Dᵢ i).totallyDisconnectedSpace
  have : ∀ i, SecondCountableTopology (γ i) := fun i => localSplit_secondCountableTopology _ (Dᵢ i)
  by_cases ha : ∀ i, IsAdmissible (π i).obj.representation
  case neg =>
    refine ⟨1, one_ne_zero, fun x b _ h => ?_⟩
    exact (ha fun i => (h i).choose).elim
  have hb : IsAdmissible τ.obj.representation :=
    IsGenuineMetaplecticTensorProduct.isAdmissible B n (G r) hn (D r) ε κ H c m hA Dᵢ hB π ha hτ
  have hρ := isIrreducible_blockCoverExternal B ε κ H c Dᵢ π hπ
  have had := FiniteTensor.isAdmissible_external (fun i => (π i).obj.representation) ha
  have : (blockCoverPowerSubgroup B n κ H c).FiniteIndex :=
    blockCoverPowerSubgroup_finiteIndex B n κ H c hn
  have : (coveredLeviPowerSubgroup B n (G r)).FiniteIndex :=
    coveredLeviPowerSubgroup_finiteIndex B n (G r) hn
  obtain ⟨hirr, _, f, v, hv⟩ := hτ
  have hf : SmoothRep.hom f ≠ 0 := fun h0 => hv (by rw [h0]; rfl)
  let S := powerFactorPreimage B n κ H c
  have hop : ∀ i, IsOpen (S i : Set (γ i)) :=
    fun i => (blockPowerOpenSubgroup B n hn κ H c Dᵢ i).isOpen
  have : ∀ i, LocallyCompactSpace (S i) := fun i => (hop i).locallyCompactSpace
  let I : (∀ i, S i) →* (∀ i, γ i) := MonoidHom.pi fun i =>
    (S i).subtype.comp (Pi.evalMonoidHom _ i)
  have hi : Continuous I := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hio : IsOpenMap I := IsOpenMap.piMap (f := fun i => (S i).subtype)
    (fun i => (hop i).isOpenEmbedding_subtypeVal.isOpenMap) (by simp)
  let p := localAmbientPowerPresentation B n κ H c (G r) m hA hB
  let j := coveredLeviPowerEquivContinuous B n (G r) (D r)
  have hp := localAmbientPowerPresentation_isOpenQuotientMap B n κ H c (G r) m hA hn (D r) Dᵢ hB
  have hN := (coveredLeviPowerOpenSubgroup B n (G r) hn (D r)).isOpen.isOpenEmbedding_subtypeVal
  have hg := coveredLeviBlockPowerTensor_conj B n (G r) hn (D r) ε κ H c m hA Dᵢ hB π
  obtain ⟨u, hu, hval⟩ := bridge (coveredLeviPowerSubgroup B n (G r))
    (blockCoverPowerSubgroup B n κ H c) _
    (coveredLeviBlockPowerTensor B n (G r) hn (D r) ε κ H c m hA Dᵢ hB π).obj.representation
    τ.obj.representation hρ hirr had hb
    (exists_coveredLeviBlockPowerTensor_eq B n (G r) hn (D r) ε κ H c m hA Dᵢ hB π)
    (blockCoverLift B κ H c (G r) m) hg (by
      intro l
      obtain ⟨w, hw⟩ := conjugators B (G r) κ H c m l
      exact ⟨w, fun a b he => hg w a b (he.trans (hw a))⟩)
    (SmoothRep.hom f) hf I (j.toMonoidHom.comp p.projection) hi hio
    (continuous_subtype_val.comp (j.continuous.comp hp.continuous))
    (hN.isOpenMap.comp (j.isOpenMap.comp hp.isOpenMap))
    (coveredLeviBlockPowerTensor_apply B n (G r) hn (D r) ε κ H c m hA Dᵢ hB π)
  refine ⟨u, hu, fun x b _ h => ⟨hb, ?_⟩⟩
  let y := starTuple hn K H c B x
  have hext := hasTwistedCharacterValue_external (fun i => (π i).obj.representation) ha
    (fun _ => 1) (I y) b (fun i => (hasTwistedCharacterValue_one_iff _ _ _ _).mpr (h i).choose_spec)
  rw [PiTensorProduct.map_one, hasTwistedCharacterValue_one_iff] at hext
  have hl := starLift hn K H c B m
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (hB.trans_le B.length_le) B)
    (fun _ => rfl) hA x
  rw [← hl]
  exact hval y _ hext

end Langlands.KazhdanPatterson
