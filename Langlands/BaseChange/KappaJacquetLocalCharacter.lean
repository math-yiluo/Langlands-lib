import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.Representation.Jacquet.IwahoriContractionTrace
import Langlands.Representation.Hecke.NormalQuotientBalance
import Langlands.Topology.Nonarchimedean.Subgroup

/-! # Local Jacquet character comparison for a scalar twist -/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis Jacquet JacquetLanglands MeasureTheory

universe uG uV

section Coinvariants

variable {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {χ : G →* ℂˣ} {A : Module.End ℂ V}

private theorem commute_of_mem_ker
    (hA : ∀ g, ρ g ∘ₗ A = (χ g : ℂ) • (A ∘ₗ ρ g))
    {g : G} (hg : g ∈ χ.ker) : Commute (ρ g) A := by
  change ρ g ∘ₗ A = A ∘ₗ ρ g
  simpa only [MonoidHom.mem_ker.mp hg, Units.val_one, one_smul] using hA g

/-- A scalar-twist intertwiner descends to the actual Jacquet quotient when the
character is trivial on the subgroup of coinvariants. -/
def kappaJacquetEnd (ρ : Representation ℂ G V) (χ : G →* ℂˣ) (A : Module.End ℂ V)
    (hA : ∀ g, ρ g ∘ₗ A = (χ g : ℂ) • (A ∘ₗ ρ g))
    (N : Subgroup G) (hN : N ≤ χ.ker) : Module.End ℂ (Coinvariants ρ N) :=
  Jacquet.lift ρ N ((Jacquet.mk ρ N).comp A) fun n => by
    ext v
    change Jacquet.mk ρ N (A (ρ n v)) = Jacquet.mk ρ N (A v)
    have he : ρ n (A v) = A (ρ n v) :=
      LinearMap.congr_fun (commute_of_mem_ker hA (hN n.property)).eq v
    rw [← he, mk_apply_subgroup]

@[simp]
theorem kappaJacquetEnd_mk
    (hA : ∀ g, ρ g ∘ₗ A = (χ g : ℂ) • (A ∘ₗ ρ g))
    {N : Subgroup G} (hN : N ≤ χ.ker) (v : V) :
    kappaJacquetEnd ρ χ A hA N hN (Jacquet.mk ρ N v) = Jacquet.mk ρ N (A v) := rfl

/-- The descended operator has the restricted scalar covariance on the Levi. -/
theorem kappaJacquetEnd_covariance
    (hA : ∀ g, ρ g ∘ₗ A = (χ g : ℂ) • (A ∘ₗ ρ g))
    {N M : Subgroup G} (hN : N ≤ χ.ker) (hMN : M ≤ Subgroup.normalizer N) (m : M) :
    action ρ N M hMN m ∘ₗ kappaJacquetEnd ρ χ A hA N hN =
      (χ (m : G) : ℂ) • (kappaJacquetEnd ρ χ A hA N hN ∘ₗ action ρ N M hMN m) := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := mk_surjective ρ N w
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, kappaJacquetEnd_mk, action_mk,
    map_smul] using congrArg (Jacquet.mk ρ N) (LinearMap.congr_fun (hA m) v)

end Coinvariants

section LocalTests

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {A : Module.End ℂ V} {K : OpenSubgroup G}

omit [NonarchimedeanGroup G] in
private theorem preserves_fixed_of_commute (hAK : ∀ k : K, Commute (ρ k) A) :
    ∀ v ∈ fixedVectors ρ K.toSubgroup, A v ∈ fixedVectors ρ K.toSubgroup := by
  intro v hv k
  change ρ k (A v) = A v
  exact (LinearMap.congr_fun (hAK k).eq v).trans (congrArg A (hv k))

private theorem compressedAction_commute_restrict (hρ : IsSmooth ρ)
    (hK : IsCompact (K : Set G)) {g : G}
    (hAK : ∀ k : K, Commute (ρ k) A) (hAg : Commute (ρ g) A) :
    Commute (compressedAction ρ hρ K hK g) (A.restrict (preserves_fixed_of_commute hAK)) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change Compact.averageMap ρ hρ K hK (ρ g (A v)) =
    A (Compact.averageMap ρ hρ K hK (ρ g v))
  have he : ρ g (A v) = A (ρ g v) := LinearMap.congr_fun hAg.eq v
  rw [he]
  let τ := ρ.comp K.toSubgroup.subtype
  let := Compact.finite_orbit_of_smooth ρ hρ K hK (ρ g v)
  let := Compact.finite_orbit_of_smooth ρ hρ K hK (A (ρ g v))
  exact (Compact.orbitMean_map τ τ A
    (fun k x => (LinearMap.congr_fun (hAK k).eq x).symm) (ρ g v)).symm

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]

private theorem twistedTrace_eq_of_local_tests (hρ : IsAdmissible ρ)
    (μ : Measure G) [μ.IsHaarMeasure] (hK : IsCompact (K : Set G))
    {g : G} (hAK : ∀ k : K, Commute (ρ k) A) (hAg : Commute (ρ g) A)
    {U : Set G} (hKU : ∀ k ∈ K, g * k ∈ U) {c : ℂ}
    (hval : ∀ f : SchwartzBruhat G, Function.support f ⊆ U →
      twistedDistribution μ ρ hρ A f = c * ∫ x, f x ∂μ) :
    LinearMap.trace ℂ _
      (compressedAction ρ hρ.1 K hK g * A.restrict (preserves_fixed_of_commute hAK)) = c := by
  let ε : SchwartzBruhat G := Hecke.HeckeAlgebra.normalizedIndicator μ K hK
  let f := Hecke.TestFunction.leftTranslate g ε
  let E := fixedVectors ρ K.toSubgroup
  let : FiniteDimensional ℂ E := hρ.2 K
  let p := Hecke.fixedProjection μ ρ hρ.1 K hK
  let j := (ρ g).comp E.subtype
  let Tf := Character.finiteRankIntegratedAction μ ρ hρ f
  let T : finiteRankEnd V := ⟨Tf.val.comp A, Tf.property.comp_right A⟩
  have hfactor : Tf.val = j.comp p := by
    rw [Character.finiteRankIntegratedAction_coe]
    exact LinearMap.ext fun v => Hecke.integratedAction_leftTranslate μ ρ hρ.1 g ε v
  have hT : T.val = j.comp (p.comp A) := by
    change Tf.val.comp A = _
    rw [hfactor, LinearMap.comp_assoc]
  have hp (v : V) : (p v : V) = Compact.averageMap ρ hρ.1 K hK v := by
    let P := Hecke.heckeAction μ ρ hρ.1 ε
    have hP := map_averageMap_of_forall_eq ρ hρ.1 K hK P v (P v)
      (fun k => Hecke.Homomorphism.heckeAction_normalizedIndicator_translate μ ρ hρ.1 K hK
        k.property v)
    change Hecke.heckeAction μ ρ hρ.1 ε (Compact.averageMap ρ hρ.1 K hK v) = P v at hP
    rw [Hecke.heckeAction_normalizedIndicator_of_fixed μ ρ hρ.1 K hK
      (Compact.averageMap_mem_fixedVectors ρ hρ.1 K hK v)] at hP
    exact hP.symm
  have hcomp : (p.comp A).comp j =
      compressedAction ρ hρ.1 K hK g * A.restrict (preserves_fixed_of_commute hAK) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (p (A (ρ g v)) : V) = Compact.averageMap ρ hρ.1 K hK (ρ g (A v))
    have he : ρ g (A v) = A (ρ g v) := LinearMap.congr_fun hAg.eq v
    rw [hp, he]
  have hs : Function.support f ⊆ U := by
    intro x hx
    have hk : g⁻¹ * x ∈ K := by
      by_contra h
      apply hx
      change Hecke.HeckeAlgebra.normalizedIndicator μ K hK (g⁻¹ * x) = 0
      rw [Hecke.HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem h, mul_zero]
    simpa using hKU (g⁻¹ * x) hk
  have hmass : (∫ x, f x ∂μ) = 1 := by
    rw [← integral_mul_left_eq_self (fun x => f x) g]
    simp only [f, Hecke.TestFunction.leftTranslate_apply, inv_mul_cancel_left]
    exact Hecke.Homomorphism.integral_normalizedIndicator μ K hK
  have htrace := hval f hs
  rw [twistedDistribution_apply] at htrace
  change FiniteRankEnd.trace T = _ at htrace
  rwa [FiniteRankEnd.trace_eq_of_factorization T (p.comp A) j hT, hcomp, hmass, mul_one] at htrace

end LocalTests

section Comparison

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {χ : G →* ℂˣ}

/-- At an element in the kernel of an open-kernel scalar character, the local
twisted character agrees with the local twisted character of the unnormalized
Jacquet module when compact Iwahori contractions form a neighborhood basis. -/
def KappaJacquetLocalCharacterStatement (ρ : Representation ℂ G V) (χ : G →* ℂˣ) : Prop :=
  ∀ (hρ : IsAdmissible ρ) (_hχ : IsOpen (χ.ker : Set G)) (A : Module.End ℂ V)
    (hA : ∀ g, ρ g ∘ₗ A = (χ g : ℂ) • (A ∘ₗ ρ g))
    {N M Nbar : Subgroup G} (hN : N ≤ χ.ker) (hM : IsClosed (M : Set G))
    (hMN : M ≤ Subgroup.normalizer N) (hJ : IsAdmissible (action ρ N M hMN))
    (m : M), (m : G) ∈ χ.ker →
    (∀ O : Set G, IsOpen O → (1 : G) ∈ O →
      ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ O ∧
        IsIwahoriContraction K N M Nbar (m : G)) →
    ∀ {c d : ℂ}, HasTwistedCharacterValue ρ hρ A (m : G) c →
    (letI : LocallyCompactSpace M := hM.locallyCompactSpace;
      HasTwistedCharacterValue (action ρ N M hMN) hJ (kappaJacquetEnd ρ χ A hA N hN) m d) →
    c = d

theorem kappaJacquetLocalCharacter : KappaJacquetLocalCharacterStatement ρ χ := by
  intro hρ hχ A hA N M Nbar hN hM hMN hJ m hm hbasis c d hc hd
  let : LocallyCompactSpace M := hM.locallyCompactSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let ν : Measure M := Measure.haar
  obtain ⟨U, hU, hmU, hc'⟩ := hc μ
  obtain ⟨W, hW, hmW, hd'⟩ := hd ν
  obtain ⟨S, hS, hSW⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hW
  have hmS : (m : G) ∈ S := Eq.mpr (congrArg (m ∈ ·) hSW) hmW
  obtain ⟨K, hK, hKO, h⟩ := hbasis
    (((fun k : G => (m : G) * k) ⁻¹' (U ∩ S)) ∩ (χ.ker : Set G))
    (((hU.inter hS).preimage (continuous_const.mul continuous_id)).inter hχ)
    ⟨by simpa only [Set.mem_preimage, mul_one, Set.mem_inter_iff] using And.intro hmU hmS,
      χ.ker.one_mem⟩
  let KM := K.comap M.subtype continuous_subtype_val
  have hKM : IsCompact (KM : Set M) := hM.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  let σ := action ρ N M hMN
  let D := kappaJacquetEnd ρ χ A hA N hN
  have hAK (k : K) : Commute (ρ k) A := commute_of_mem_ker hA (hKO k.property).2
  have hAm : Commute (ρ (m : G)) A := commute_of_mem_ker hA hm
  have hDm (t : M) (ht : (t : G) ∈ χ.ker) : Commute (σ t) D := by
    change σ t ∘ₗ D = D ∘ₗ σ t
    simpa only [MonoidHom.mem_ker.mp ht, Units.val_one, one_smul] using
      kappaJacquetEnd_covariance hA hN hMN t
  have hDK (k : KM) : Commute (σ k) D := hDm k (hKO k.property).2
  let X := A.restrict (preserves_fixed_of_commute hAK)
  let Y := D.restrict (preserves_fixed_of_commute hDK)
  let C := compressedAction ρ hρ.1 K hK (m : G)
  let Z := compressedAction σ hJ.1 KM hKM m
  have hcTrace : LinearMap.trace ℂ _ (C * X) = c :=
    twistedTrace_eq_of_local_tests hρ μ hK hAK hAm (fun k hk => (hKO hk).1.1) hc'
  have hdTrace : LinearMap.trace ℂ _ (Z * Y) = d :=
    twistedTrace_eq_of_local_tests hJ ν hKM hDK (hDm m hm)
      (fun k hk => by
        rw [← hSW]
        exact (hKO hk).1.2) hd'
  have hpres (v : fixedVectors σ KM.toSubgroup) :
      σ m (v : Coinvariants ρ N) ∈ fixedVectors σ KM.toSubgroup := by
    intro k
    have hk : m⁻¹ * (k : M) * m ∈ KM :=
      (h.levi (k : M) ⟨k.property, (k : M).property⟩).1
    change σ (k : M) (σ m (v : Coinvariants ρ N)) = σ m (v : Coinvariants ρ N)
    have heq : (k : M) * m = m * (m⁻¹ * (k : M) * m) := by group
    rw [← Module.End.mul_apply, ← map_mul, heq, map_mul, Module.End.mul_apply,
      show σ (m⁻¹ * (k : M) * m) v = v from v.property ⟨_, hk⟩]
  let q := fixedJacquetMap ρ N M hMN K.toSubgroup
  have hdesc (v : fixedVectors ρ K.toSubgroup) : q (C v) = Z (q v) := by
    apply Subtype.ext
    change Jacquet.mk ρ N (C v : V) = Compact.averageMap σ hJ.1 KM hKM (σ m (q v))
    exact (mk_compressedAction_of_iwahoriContraction ρ hρ.1 hK h hMN v).trans
      (Compact.averageMap_id σ hJ.1 KM hKM _ (hpres (q v))).symm
  have hqX (v : fixedVectors ρ K.toSubgroup) : q (X v) = Y (q v) := by
    apply Subtype.ext
    exact (kappaJacquetEnd_mk hA hN (v : V)).symm
  have htrace := trace_compressedAction_mul_of_iwahoriContraction ρ hρ.1 hK h hMN (hρ.2 K)
    X (compressedAction_commute_restrict hρ.1 hK hAK hAm) (Z * Y) (fun v => by
      change q (C (X v)) = Z (Y (q v))
      rw [hdesc, hqX])
  exact hcTrace.symm.trans (htrace.trans hdTrace)

end Comparison

end Langlands.BaseChange
