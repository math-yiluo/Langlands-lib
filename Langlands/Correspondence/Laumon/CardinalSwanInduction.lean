import Langlands.Correspondence.Laumon.LadicSwanInduction
import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LadicSwanInductionProof
import Langlands.Correspondence.Laumon.TorsionCompletionSwanAdditivity
import Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction

/-!
# Coinduction and cardinality Swan conductors

The fixed elements of a coinduced module under a normal subgroup are determined
by their values on representatives of the corresponding double cosets.

At a finite Galois level cutting out the action, the cardinality Swan conductor
is a weighted sum over the positive lower ramification indices. The fixed-element
count and the finite-level identities for the lower group orders give the local
induction formula `cardinalSwanInduction`.
-/

noncomputable section

universe uK uΩ uG uH uV

open CategoryTheory MeasureTheory

namespace Langlands.Henniart.Laumon

section FixedElements

variable {G : Type uG} {H : Type uH} [Group G] [Group H]

/-- The elements of an additive action fixed by every element of a subgroup. -/
abbrev actionFixedElements (M : Action AddCommGrpCat.{uV} G) (P : Subgroup G) :=
  {m : M.V // ∀ g ∈ P, (M.ρ g).asHom.hom m = m}

variable (j : H →* G) (M : Action AddCommGrpCat.{uV} H) (P : Subgroup G) [P.Normal]

open InducedFixedVectors (Cosets coset coset_out coset_eq_of_mul_inv_mem factor factor_spec)

private def cosetRemainder (g : G) : P :=
  ⟨(coset j P g).out⁻¹ * (j (factor j P g))⁻¹ * g, by
    have h := ‹P.Normal›.conj_mem' _ (factor_spec j P g) (coset j P g).out
    convert h using 1
    group⟩

private lemma coset_factorization (g : G) :
    g = j (factor j P g) * (coset j P g).out * cosetRemainder j P g := by
  dsimp only [cosetRemainder]
  group

private lemma factorAction_eq_of_decomposition {g : G} (h : H) (r : P)
    (hg : g = j h * (coset j P g).out * r) (m : actionFixedElements M (P.comap j)) :
    (M.ρ (factor j P g)).asHom.hom m.1 = (M.ρ h).asHom.hom m.1 := by
  let c := (coset j P g).out
  let a := factor j P g
  let b := cosetRemainder j P g
  have hab : j a * c * b = j h * c * r := (coset_factorization j P g).symm.trans hg
  have heq : j (a⁻¹ * h) = c * ((b : G) * (r : G)⁻¹) * c⁻¹ := by
    rw [map_mul, map_inv]
    calc
      _ = (j a)⁻¹ * (j h * c * r) * ((r : G)⁻¹ * c⁻¹) := by group
      _ = _ := by rw [← hab]; group
  have hmem : a⁻¹ * h ∈ P.comap j := by
    change j (a⁻¹ * h) ∈ P
    rw [heq]
    exact ‹P.Normal›.conj_mem _ (P.mul_mem b.2 (P.inv_mem r.2)) _
  calc
    (M.ρ a).asHom.hom m.1 = (M.ρ a).asHom.hom ((M.ρ (a⁻¹ * h)).asHom.hom m.1) :=
      congrArg (M.ρ a).asHom.hom (m.2 _ hmem).symm
    _ = _ := by rw [← Action.ρ_mul_apply, mul_inv_cancel_left]

/-- Evaluation at double-coset representatives identifies the fixed elements of coinduction
under `P` with functions taking values in the fixed elements under `j⁻¹(P)`. -/
def coinducedActionFixedEquiv :
    actionFixedElements (coinducedAction j M) P ≃
      (Cosets j P → actionFixedElements M (P.comap j)) where
  toFun f q := ⟨f.1.1 q.out, fun h hh => by
    let b : coinducedSubgroup j M := f.1
    have hn : q.out⁻¹ * j h * q.out ∈ P :=
      ‹P.Normal›.conj_mem' _ (Subgroup.mem_comap.mp hh) _
    have hf : b.1 (q.out * (q.out⁻¹ * j h * q.out)) = b.1 q.out :=
      congrArg (fun c : coinducedSubgroup j M ↦ c.1 q.out) (f.2 _ hn)
    exact (b.2 h q.out).symm.trans ((congrArg b.1 (by group)).trans hf)⟩
  invFun v := by
    let b (g : G) := (M.ρ (factor j P g)).asHom.hom (v (coset j P g)).1
    refine ⟨⟨b, ?_⟩, ?_⟩
    · intro h g
      have hc : coset j P (j h * g) = coset j P g := coset_eq_of_mul_inv_mem j P (by
        have he : g * (j h * g)⁻¹ = (j h)⁻¹ := by group
        rw [he]
        exact Subgroup.mem_sup_left (j.range.inv_mem ⟨h, rfl⟩))
      change (M.ρ (factor j P (j h * g))).asHom.hom (v (coset j P (j h * g))).1 =
        (M.ρ h).asHom.hom ((M.ρ (factor j P g)).asHom.hom (v (coset j P g)).1)
      rw [← Action.ρ_mul_apply]
      apply (factorAction_eq_of_decomposition j M P (h * factor j P g) (cosetRemainder j P g) ?_
        (v (coset j P (j h * g)))).trans
      · rw [hc]
      · conv_lhs => rw [coset_factorization j P g]
        rw [hc, map_mul, mul_assoc (j h)]
        group
    · intro r hr
      apply Subtype.ext
      funext g
      change b (g * r) = b g
      have hc : coset j P (g * r) = coset j P g := coset_eq_of_mul_inv_mem j P (by
        have he : g * (g * r)⁻¹ = g * r⁻¹ * g⁻¹ := by group
        rw [he]
        exact Subgroup.mem_sup_right (‹P.Normal›.conj_mem _ (P.inv_mem hr) _))
      change (M.ρ (factor j P (g * r))).asHom.hom (v (coset j P (g * r))).1 =
        (M.ρ (factor j P g)).asHom.hom (v (coset j P g)).1
      apply (factorAction_eq_of_decomposition j M P (factor j P g)
        (cosetRemainder j P g * (⟨r, hr⟩ : P)) ?_ (v (coset j P (g * r)))).trans
      · rw [hc]
      · rw [hc, Subgroup.coe_mul]
        exact congrArg (· * r) (coset_factorization j P g) |>.trans (mul_assoc _ _ _)
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    let c := (coset j P g).out
    let a := factor j P g
    let r := cosetRemainder j P g
    let b : coinducedSubgroup j M := f.1
    have hf : b.1 (c * r) = b.1 c :=
      congrArg (fun d : coinducedSubgroup j M ↦ d.1 c) (f.2 r r.2)
    change (M.ρ a).asHom.hom (b.1 c) = b.1 g
    calc
      _ = (M.ρ a).asHom.hom (b.1 (c * r)) := congrArg (M.ρ a).asHom.hom hf.symm
      _ = b.1 (j a * (c * r)) := (b.2 a (c * r)).symm
      _ = _ := congrArg b.1 ((mul_assoc _ _ _).symm.trans (coset_factorization j P g).symm)
  right_inv v := by
    funext q
    apply Subtype.ext
    have h := factor_spec j P q.out
    rw [coset_out] at h
    have hm : factor j P q.out ∈ P.comap j := by
      change j (factor j P q.out) ∈ P
      simpa using P.inv_mem h
    change (M.ρ (factor j P q.out)).asHom.hom (v (coset j P q.out)).1 = (v q).1
    rw [coset_out]
    exact (v q).2 _ hm

private def fixedBotEquiv (A : Action AddCommGrpCat.{uV} G) :
    actionFixedElements A ⊥ ≃ A.V :=
  Equiv.subtypeUnivEquiv fun _ g hg ↦ by
    rw [Subgroup.mem_bot.mp hg, map_one, End.one_asHom]
    rfl

instance coinducedActionFiniteOfFiniteIndex [j.range.FiniteIndex] [Finite M.V] :
    Finite (coinducedAction j M).V := by
  let : (j.range ⊔ (⊥ : Subgroup G)).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  have : Finite (Cosets j (⊥ : Subgroup G)) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm
  exact Finite.of_equiv _
    ((coinducedActionFixedEquiv j M ⊥).symm.trans (fixedBotEquiv (coinducedAction j M)))

/-- The number of fixed elements of coinduction is a power whose exponent is the
index of `j(H)P` and whose base is the number of `j⁻¹(P)`-fixed elements. -/
theorem natCard_coinducedActionFixed [j.range.FiniteIndex] :
    Nat.card (actionFixedElements (coinducedAction j M) P) =
      Nat.card (actionFixedElements M (P.comap j)) ^ (j.range ⊔ P).index := by
  let : (j.range ⊔ P).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  have : Finite (Cosets j P) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm
  rw [Nat.card_congr (coinducedActionFixedEquiv j M P), Nat.card_fun]
  congr 1
  exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)

/-- The number of elements of coinduction along an injective homomorphism of finite index. -/
theorem natCard_coinducedAction (hj : Function.Injective j) [j.range.FiniteIndex] :
    Nat.card (coinducedAction j M).V = Nat.card M.V ^ j.range.index := by
  have hbot : (⊥ : Subgroup G).comap j = ⊥ :=
    (MonoidHom.ker_eq_bot_iff j).mpr hj
  rw [← Nat.card_congr (fixedBotEquiv (coinducedAction j M)), natCard_coinducedActionFixed,
    hbot, Nat.card_congr (fixedBotEquiv M), sup_bot_eq]

end FixedElements

section FiniteLevel

open Langlands.Ramification.Local
open scoped Langlands.ClassFieldTheory.Local

variable (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- The logarithmic cardinality quotient defined by the upper ramification
group at `t` acting on the module `M`. -/
def absoluteCardinalSwanIntegrand (M : Action AddCommGrpCat.{uV} (Ω ≃ₐ[K] Ω)) (t : ℝ) : ℝ :=
  Real.log ((Nat.card M.V : ℝ) /
    Nat.card (actionFixedElements M (localAbsoluteUpperRamificationGroup K Ω t)))

/-- The cardinality Swan conductor of a finite discrete module of an absolute Galois group. -/
def absoluteCardinalSwan (M : Action AddCommGrpCat.{uV} (Ω ≃ₐ[K] Ω)) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), absoluteCardinalSwanIntegrand K Ω M t

private lemma integrableOn_Ioc_and_integral_eq_sum (a : ℕ → ℝ) (ha : Monotone a)
    (F : ℝ → ℝ) (c : ℕ → ℝ) (n : ℕ)
    (hF : ∀ i < n, Set.EqOn F (fun _ ↦ c (i + 1)) (Set.Ioc (a i) (a (i + 1)))) :
    IntegrableOn F (Set.Ioc (a 0) (a n)) ∧
      (∫ t in Set.Ioc (a 0) (a n), F t) =
        ∑ i ∈ Finset.range n, (a (i + 1) - a i) * c (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hint, hsum⟩ := ih (fun i hi ↦ hF i (Nat.lt_succ_of_lt hi))
    have hn := hF n (Nat.lt_succ_self _)
    have hlast : IntegrableOn F (Set.Ioc (a n) (a (n + 1))) :=
      (integrableOn_const measure_Ioc_lt_top.ne).congr_fun hn.symm measurableSet_Ioc
    rw [← Set.Ioc_union_Ioc_eq_Ioc (ha (Nat.zero_le n)) (ha (Nat.le_succ n))]
    refine ⟨hint.union hlast, ?_⟩
    rw [setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint hlast,
      hsum, Finset.sum_range_succ, setIntegral_congr_fun measurableSet_Ioc hn, setIntegral_const]
    simp [measureReal_def, Real.volume_Ioc, ha (Nat.le_succ n)]

variable {K Ω}

private lemma actionFixedElements_card_eq_of_map {G Q : Type*} [Group G] [Group Q]
    {φ : G →* Q} {M : Action AddCommGrpCat.{uV} G}
    (hM : ∀ g ∈ φ.ker, ∀ m : M.V, (M.ρ g).asHom.hom m = m)
    {P R : Subgroup G} (h : P.map φ = R.map φ) :
    Nat.card (actionFixedElements M P) = Nat.card (actionFixedElements M R) := by
  have hfix {P R : Subgroup G} (hle : R.map φ ≤ P.map φ) (m : M.V)
      (hm : ∀ g ∈ P, (M.ρ g).asHom.hom m = m) (r : G) (hr : r ∈ R) :
      (M.ρ r).asHom.hom m = m := by
    obtain ⟨p, hp, hpφ⟩ := hle (Subgroup.mem_map_of_mem φ hr)
    have hker : p⁻¹ * r ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hpφ, inv_mul_cancel]
    calc
      _ = (M.ρ (p * (p⁻¹ * r))).asHom.hom m := by rw [mul_inv_cancel_left]
      _ = _ := by rw [Action.ρ_mul_apply, hM _ hker, hm _ hp]
  exact Nat.card_congr (Equiv.subtypeEquivRight
    fun m ↦ ⟨hfix h.ge m, hfix h.le m⟩)

private lemma cardinalSwanIntegrand_eventually_zero
    (M : Action AddCommGrpCat.{uV} (Ω ≃ₐ[K] Ω)) (L : FiniteGaloisIntermediateField K Ω)
    (hM : ∀ g ∈ (absoluteFiniteRestriction K Ω L).toMonoidHom.ker, ∀ m : M.V,
      (M.ρ g).asHom.hom m = m)
    {n : ℕ} (hn : lowerRamificationGroup (localTopologicalData K L) K n = ⊥)
    {t : ℝ} (ht : 0 < t)
    (htn : (n : ℤ) ≤ ⌈herbrandPsi (localTopologicalData K L) K t⌉) :
    absoluteCardinalSwanIntegrand K Ω M t = 0 := by
  have hbot : lowerRamificationGroupInt (localTopologicalData K L) K
      ⌈herbrandPsi (localTopologicalData K L) K t⌉ = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← hn, ← lowerRamificationGroupInt_natCast]
    exact lowerRamificationGroupInt_antitone _ K htn
  have hmap := map_localAbsoluteUpperRamificationGroup_eq_map K Ω L ht
  rw [map_finiteLevelLowerGroup K Ω L
    (Int.one_le_ceil_iff.2 (by simpa using herbrandPsi_strictMono (localTopologicalData K L) K ht)),
    hbot, ← Subgroup.map_bot ((absoluteFiniteRestriction K Ω L).toMonoidHom)] at hmap
  unfold absoluteCardinalSwanIntegrand
  rw [actionFixedElements_card_eq_of_map hM hmap, Nat.card_congr (fixedBotEquiv M)]
  exact Real.log_div_self _

/-- On a finite Galois level cutting out the action, the integral is the finite sum
over positive lower ramification indices, each with its Herbrand interval length. -/
theorem absoluteCardinalSwan_eq_sum
    (M : Action AddCommGrpCat.{uV} (Ω ≃ₐ[K] Ω)) (L : FiniteGaloisIntermediateField K Ω)
    (hM : ∀ g ∈ (absoluteFiniteRestriction K Ω L).toMonoidHom.ker, ∀ m : M.V,
      (M.ρ g).asHom.hom m = m)
    {n : ℕ} (hnpos : 0 < n)
    (hn : lowerRamificationGroup (localTopologicalData K L) K n = ⊥) :
    IntegrableOn (absoluteCardinalSwanIntegrand K Ω M) (Set.Ioi 0) ∧
      absoluteCardinalSwan K Ω M =
        ∑ i ∈ Finset.Ico 1 n,
          (lowerGroupOrder (localTopologicalData K L) K i : ℝ) /
              lowerGroupOrder (localTopologicalData K L) K 0 *
            Real.log ((Nat.card M.V : ℝ) /
              Nat.card (actionFixedElements M (finiteLevelLowerGroup K Ω L i))) := by
  let T := localTopologicalData K L
  let a (i : ℕ) := herbrandPhi T K i
  let F := absoluteCardinalSwanIntegrand K Ω M
  let c (i : ℕ) := Real.log ((Nat.card M.V : ℝ) /
    Nat.card (actionFixedElements M (finiteLevelLowerGroup K Ω L i)))
  have ha : Monotone a := fun i j hij ↦ (herbrandPhi_strictMono T K).monotone (by exact_mod_cast hij)
  have ha0 : a 0 = 0 := by simp [a]
  have hpsi (i : ℕ) : herbrandPsi T K (a i) = (i : ℝ) := herbrandPsi_herbrandPhi T K _
  have hF (i : ℕ) (t : ℝ) (ht : t ∈ Set.Ioc (a i) (a (i + 1))) : F t = c (i + 1) := by
    have ht0 : 0 < t := (ha0 ▸ ha (Nat.zero_le i)).trans_lt ht.1
    have hceil : ⌈herbrandPsi T K t⌉ = ((i + 1 : ℕ) : ℤ) := by
      apply Int.ceil_eq_iff.mpr
      have h₁ := (herbrandPsi_strictMono T K) ht.1
      have h₂ := (herbrandPsi_strictMono T K).monotone ht.2
      rw [hpsi] at h₁ h₂
      push_cast
      exact ⟨by linarith, by simpa using h₂⟩
    have hm := map_localAbsoluteUpperRamificationGroup_eq_map K Ω L ht0
    change (localAbsoluteUpperRamificationGroup K Ω t).map _ =
      (finiteLevelLowerGroup K Ω L ⌈herbrandPsi T K t⌉).map _ at hm
    rw [hceil] at hm
    simp only [F, c, absoluteCardinalSwanIntegrand, actionFixedElements_card_eq_of_map hM hm]
  have htail : Set.EqOn F (fun _ ↦ 0) (Set.Ioi (a (n - 1))) := by
    intro t ht
    have ht0 : 0 < t := (ha0 ▸ ha (Nat.zero_le (n - 1))).trans_lt ht
    have hlt : ((n - 1 : ℕ) : ℝ) < herbrandPsi T K t := by
      rw [← hpsi]
      exact (herbrandPsi_strictMono T K) ht
    have hceil : (n : ℤ) ≤ ⌈herbrandPsi T K t⌉ := by
      have hh := hlt.trans_le (Int.le_ceil _)
      have hh' : ((n - 1 : ℕ) : ℤ) < ⌈herbrandPsi T K t⌉ := by exact_mod_cast hh
      omega
    exact cardinalSwanIntegrand_eventually_zero M L hM hn ht0 hceil
  obtain ⟨hi, hI⟩ := integrableOn_Ioc_and_integral_eq_sum a ha F c (n - 1)
    (fun i _ t ht ↦ hF i t ht)
  have htI : IntegrableOn F (Set.Ioi (a (n - 1))) :=
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) _).congr_fun
      htail.symm measurableSet_Ioi
  have hset : Set.Ioc (a 0) (a (n - 1)) ∪ Set.Ioi (a (n - 1)) = Set.Ioi 0 :=
    (Set.Ioc_union_Ioi_eq_Ioi (ha (Nat.zero_le _))).trans (congrArg Set.Ioi ha0)
  have hlength (i : ℕ) : a (i + 1) - a i =
      (lowerGroupOrder T K (i + 1) : ℝ) / lowerGroupOrder T K 0 := by
    simp only [a, herbrandPhi_natCast_eq_sum_Ico]
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ i + 1)]
    ring
  refine ⟨hset ▸ hi.union htI, ?_⟩
  change (∫ t in Set.Ioi (0 : ℝ), F t) = _
  rw [← hset, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi htI,
    hI, setIntegral_congr_fun measurableSet_Ioi htail, integral_zero, add_zero,
    Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hlength, add_comm 1 i]

end FiniteLevel

section Induction

open IsLocalRing ValuativeRel Langlands.Ramification.Local Langlands.ClassFieldTheory.Local
open scoped Langlands.ClassFieldTheory.Local

/-- For a finite extension `E/K` of positive-characteristic local fields, the cardinality Swan
conductor of a finite discrete module coinduced to `Gal(K^sep/K)` equals
`f (sw_E(M) + (δ + 1 - e) log |M|)`, with residue degree `f`, different exponent `δ`
and ramification index `e`. Both conductors use natural logarithms of cardinality quotients. -/
def CardinalSwanInductionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type uK) [Field K] [CharP K p]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] (S : LocalField.TopologicalData K E),
    letI := S.topology
    letI := S.valuativeRel
    letI := S.valuativeExtension
    letI := S.localField
    ∀ (A : Action AddCommGrpCat.{uV} (Ω ≃ₐ[E] Ω)) [Finite A.V], Action.IsDiscreteModule A →
      ∃ δ : ℕ, differentIdeal 𝒪[K] S.Integers = maximalIdeal S.Integers ^ δ ∧
        absoluteCardinalSwan K Ω (coinducedAction (AlgEquiv.restrictScalarsHom K) A) =
          (localResidueDegree K E : ℝ) *
            (absoluteCardinalSwan E Ω A +
              ((δ : ℝ) + 1 - localRamificationFactor K E) * Real.log (Nat.card A.V : ℝ))

private lemma coinducedAction_fixed_of_normal {G H : Type*} [Group G] [Group H]
    (j : H →* G) (A : Action AddCommGrpCat.{uV} H) (P : Subgroup G) [P.Normal]
    (hP : P ≤ j.range) (hA : ∀ h ∈ P.comap j, ∀ m : A.V, (A.ρ h).asHom.hom m = m)
    (g : G) (hg : g ∈ P) (b : (coinducedAction j A).V) :
    ((coinducedAction j A).ρ g).asHom.hom b = b := by
  apply Subtype.ext
  funext x
  let b' : coinducedSubgroup j A := b
  have hxg := ‹P.Normal›.conj_mem g hg x
  obtain ⟨h, hh⟩ := hP hxg
  have he : x * g = j h * x := by rw [hh]; group
  change b'.1 (x * g) = b'.1 x
  exact (congrArg b'.1 he).trans ((b'.2 h x).trans
    (hA h (show j h ∈ P by rwa [hh]) (b'.1 x)))

set_option maxHeartbeats 900000 in
open SwanInduction in
/-- The local Swan induction formula for logarithmic cardinality conductors. -/
theorem cardinalSwanInduction : CardinalSwanInductionStatement.{uK, uΩ, uV} := by
  intro p _ K _ _ _ _ _ Ω _ _ _ E _ S
  let := S.topology
  let := S.valuativeRel
  let := S.valuativeExtension
  let := S.localField
  intro A _ hA
  obtain ⟨L, hL⟩ :=
    exists_fixingSubgroup_forall_ρ_eq A hA (MonoidHom.id _) continuous_id
  obtain ⟨M, hE, -, hLM⟩ := exists_finiteGalois_ge (⊥ : FiniteGaloisIntermediateField K Ω) L
  let M' := extendFiniteGalois hE
  let j : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[K] Ω) := AlgEquiv.restrictScalarsHom K
  let W := coinducedAction j A
  let T := localTopologicalData K M
  let T' := localTopologicalData E M'
  obtain ⟨δ, hδ, hsum, hratio⟩ := level_arithmetic E p S M hE
  refine ⟨δ, hδ, ?_⟩
  obtain ⟨n, hn⟩ := exists_lowerRamificationGroup_eq_bot T K
  let N := n + 1
  have hNK : lowerRamificationGroup T K N = ⊥ := hn N (Nat.le_succ _)
  have hNE : lowerRamificationGroup T' E N = ⊥ := by
    rw [← comap_levelRestriction_lowerRamificationGroup E hE, hNK, MonoidHom.comap_bot]
    exact (MonoidHom.ker_eq_bot_iff _).mpr (levelRestriction_injective hE)
  have hkerA : ∀ g ∈ (absoluteFiniteRestriction E Ω M').toMonoidHom.ker, ∀ a : A.V,
      (A.ρ g).asHom.hom a = a := by
    intro g hg a
    apply hL g _ a
    change g ∈ (AlgEquiv.restrictNormalHom M'.toIntermediateField).ker at hg
    rw [IntermediateField.restrictNormalHom_ker] at hg
    intro x
    exact hg ⟨x.1, hLM x.2⟩
  have hkerW : ∀ g ∈ (absoluteFiniteRestriction K Ω M).toMonoidHom.ker, ∀ w : W.V,
      (W.ρ g).asHom.hom w = w := by
    apply coinducedAction_fixed_of_normal j A _
      (ker_absoluteFiniteRestriction_le_range E hE)
    intro g hg
    apply hkerA
    apply MonoidHom.mem_ker.mpr
    apply levelRestriction_injective hE
    rw [map_one]
    change (levelRestriction hE) (absoluteFiniteRestriction E Ω (extendFiniteGalois hE) g) = 1
    rw [levelRestriction_absoluteFiniteRestriction hE g]
    exact MonoidHom.mem_ker.mp (Subgroup.mem_comap.mp hg)
  have hN : 0 < N := Nat.succ_pos _
  change absoluteCardinalSwan K Ω W = _
  rw [(absoluteCardinalSwan_eq_sum W M hkerW hN hNK).2,
    (absoluteCardinalSwan_eq_sum A M' hkerA hN hNE).2]
  have hindex (i : ℕ) (hi : 1 ≤ i) :
      (j.range ⊔ finiteLevelLowerGroup K Ω M i).index =
        ((levelRestriction hE).range ⊔ lowerRamificationGroup T K i).index := by
    rw [index_sup_eq_index_map_sup (f := (absoluteFiniteRestriction K Ω M).toMonoidHom)
      (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := M) (E := Ω))
      (ker_absoluteFiniteRestriction_le_range E hE), map_range_restrictScalarsHom E hE,
      map_finiteLevelLowerGroup K Ω M (by exact_mod_cast hi), lowerRamificationGroupInt_natCast]
  have horder : (Nat.card A.V : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := A.V)).ne'
  have hfixed (i : ℕ) :
      (Nat.card (actionFixedElements A (finiteLevelLowerGroup E Ω M' i)) : ℝ) ≠ 0 := by
    have : Nonempty (actionFixedElements A (finiteLevelLowerGroup E Ω M' i)) :=
      ⟨⟨0, fun _ _ ↦ map_zero _⟩⟩
    exact_mod_cast (Nat.card_pos (α := actionFixedElements A
      (finiteLevelLowerGroup E Ω M' i))).ne'
  let D := Real.log (Nat.card A.V : ℝ)
  let d (i : ℕ) := Real.log (Nat.card (actionFixedElements A
    (finiteLevelLowerGroup E Ω M' i)) : ℝ)
  have hlogK (i : ℕ) (hi : 1 ≤ i) :
      Real.log ((Nat.card W.V : ℝ) /
          Nat.card (actionFixedElements W (finiteLevelLowerGroup K Ω M i))) =
        (Module.finrank K E : ℝ) * D -
          (((levelRestriction hE).range ⊔ lowerRamificationGroup T K i).index : ℝ) * d i := by
    change Real.log ((Nat.card (coinducedAction j A).V : ℝ) /
      Nat.card (actionFixedElements (coinducedAction j A) (finiteLevelLowerGroup K Ω M i))) = _
    rw [natCard_coinducedAction j A (restrictScalarsHom_injective_intermediateField K E),
      natCard_coinducedActionFixed, comap_restrictScalarsHom_finiteLevelLowerGroup hE,
      hindex i hi, index_range_restrictScalarsHom_intermediateField]
    push_cast
    rw [Real.log_div (pow_ne_zero _ horder) (pow_ne_zero _ (hfixed i)), Real.log_pow, Real.log_pow]
  have hlogE (i : ℕ) : Real.log ((Nat.card A.V : ℝ) /
      Nat.card (actionFixedElements A (finiteLevelLowerGroup E Ω M' i))) = D - d i :=
    Real.log_div horder (hfixed i)
  have hsumR := congrArg (Rat.cast : ℚ → ℝ) (hsum N hNK)
  push_cast at hsumR
  have hratioR : (Module.finrank K E : ℝ) * lowerGroupOrder T' E 0 =
      localResidueDegree K E * lowerGroupOrder T K 0 := by exact_mod_cast hratio
  have hg₀ : (lowerGroupOrder T K 0 : ℝ) ≠ 0 := by
    exact_mod_cast (lowerGroupOrder_pos T K 0).ne'
  have hh₀ : (lowerGroupOrder T' E 0 : ℝ) ≠ 0 := by
    exact_mod_cast (lowerGroupOrder_pos T' E 0).ne'
  have hterm (i : ℕ) (hi : i ∈ Finset.Ico 1 N) :
      (lowerGroupOrder T K i : ℝ) / lowerGroupOrder T K 0 *
        Real.log ((Nat.card W.V : ℝ) /
          Nat.card (actionFixedElements W (finiteLevelLowerGroup K Ω M i))) =
        (Module.finrank K E : ℝ) * ((lowerGroupOrder T K i : ℝ) - lowerGroupOrder T' E i) /
            lowerGroupOrder T K 0 * D +
          localResidueDegree K E * ((lowerGroupOrder T' E i : ℝ) / lowerGroupOrder T' E 0 *
            Real.log ((Nat.card A.V : ℝ) /
              Nat.card (actionFixedElements A (finiteLevelLowerGroup E Ω M' i)))) := by
    rw [hlogK i (Finset.mem_Ico.mp hi).1, hlogE]
    exact term_identity hg₀ hh₀ (by exact_mod_cast index_sup_mul_lowerGroupOrder E hE i) hratioR
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hsumR]
  ring

end Induction

end Langlands.Henniart.Laumon

end

/-!
# The cardinality Swan conductor of a coinduced module over a local field

For a nonarchimedean local field `K` with separable closure `Ω`, an action `M` of a group `Γ` on
an abelian group and a homomorphism `φ : Gal(Ω/K) →* Γ`, the cardinality Swan conductor is

`∫_0^∞ log (|M| / |M^{φ(G^t)}|) dt`,

where `G^t` are the upper ramification groups of `Gal(Ω/K)` (`localCardinalSwan`).
If `M` is a finite-dimensional vector space over a finite field `Λ` and the Galois action
through `φ` is `Λ`-linear, the fixed groups are `Λ`-subspaces. The integral is then `log |Λ|`
times the Swan conductor `∫_0^∞ codim_Λ M^{φ(G^t)} dt`. The cardinality formula applies to
finite discrete additive modules of any order.
`cardinalSwan M κ φ`, the conductor used for the completions of a function field over a finite
field, is the case `K = κ((t))` (`cardinalSwan_eq_localCardinalSwan`).

`UniformCardinalSwanInductionStatement` is the induction formula for this conductor: for a finite
extension `E ⊆ Ω` of `K` with ramification index `e`, residue degree `f` and different exponent
`δ`, and a finite discrete module `N` of `Gal(Ω/E)`,

`sw_K(CoInd N) = f (sw_E(N) + (δ + 1 − e) log |N|)`,

where `CoInd N` is the module coinduced along `Gal(Ω/E) ⊆ Gal(Ω/K)` (`coinducedAction`). It is
the form with cardinalities of Serre, *Local Fields*, VI §2, Proposition 4 and its corollary
(printed pp. 101–102), the induction formula `a(Ind V) = f (a(V) + δ dim V)` for the Artin
conductor, after removing each module's tame term from its Artin conductor.

## Main definitions and results

* `localCardinalSwan K Ω M φ`: the cardinality Swan conductor.
* `cardinalSwan_eq_localCardinalSwan`: `cardinalSwan M κ φ` is
  `localCardinalSwan (LaurentSeries κ) (SeparableClosure (LaurentSeries κ)) M φ`.
* `UniformCardinalSwanInductionStatement`: the induction formula above. This module states it and
  does not prove it.
-/

noncomputable section

universe u v w uK uΩ uV

open CategoryTheory IsLocalRing ValuativeRel
open scoped Langlands.ClassFieldTheory.Local

namespace Langlands.Henniart.Laumon

section LocalCardinalSwan

variable (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {Γ : Type w} [Group Γ]

/-- The cardinality Swan conductor of an action `M` of a group `Γ` on an abelian group, computed
through a homomorphism `φ` from the absolute Galois group `Gal(Ω/K)` of a nonarchimedean local
field `K` to `Γ`: `∫_0^∞ log (|M| / |M^{φ(G^t)}|) dt`, where `G^t` is the upper ramification
group of `Gal(Ω/K)` (`localAbsoluteUpperRamificationGroup`). -/
def localCardinalSwan (M : Action AddCommGrpCat.{v} Γ) (φ : (Ω ≃ₐ[K] Ω) →* Γ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.log ((Nat.card M.V : ℝ) /
    Nat.card {m : M.V // ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
        K Ω t, (M.ρ (φ g)).asHom.hom m = m})

end LocalCardinalSwan

section Laurent

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- The cardinality Swan conductor `cardinalSwan M κ φ` of the completions of a function field is
the local cardinality Swan conductor of `κ((t))` with its separable closure
`SeparableClosure κ((t))`. -/
theorem cardinalSwan_eq_localCardinalSwan {Γ : Type w} [Group Γ] (M : Action AddCommGrpCat.{v} Γ)
    (κ : Type u) [Field κ] [Finite κ]
    (φ : Gal(SeparableClosure (LaurentSeries κ)/LaurentSeries κ) →* Γ) :
    cardinalSwan M κ φ =
      localCardinalSwan (LaurentSeries κ) (SeparableClosure (LaurentSeries κ)) M φ :=
  rfl

end Laurent

/-- **The cardinality Swan conductor of a coinduced module.** Let `K` be a nonarchimedean local
field of characteristic `p`, `Ω` a separable closure of `K`, `E ⊆ Ω` a finite extension of `K`
with local-field realization `S`, and `e` and `f` the ramification index and residue degree of
`E/K`. Some `δ : ℕ` is the exponent of the different of `𝒪[K] → S.Integers`, and for every finite
discrete module `N` of `Gal(Ω/E)`, the module coinduced along `Gal(Ω/E) ⊆ Gal(Ω/K)` satisfies
`sw_K(CoInd N) = f (sw_E(N) + (δ + 1 − e) log |N|)`, both conductors being the cardinality Swan
conductors `localCardinalSwan` for the identities of `Gal(Ω/K)` and `Gal(Ω/E)`. This is the form
with cardinalities of Serre, *Local Fields*, VI §2, Proposition 4 and its corollary (printed
pp. 101–102). -/
def UniformCardinalSwanInductionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type uK) [Field K] [CharP K p]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] (S : LocalField.TopologicalData K E),
    letI := S.topology
    letI := S.valuativeRel
    letI := S.valuativeExtension
    letI := S.localField
    let e := ClassFieldTheory.Local.localRamificationFactor K E
    let f := ClassFieldTheory.Local.localResidueDegree K E
    ∃ δ : ℕ, differentIdeal 𝒪[K] S.Integers = maximalIdeal S.Integers ^ δ ∧
      ∀ N : Action AddCommGrpCat.{uV} (Ω ≃ₐ[E] Ω), Finite N.V → Action.IsDiscreteModule N →
        localCardinalSwan K Ω (coinducedAction (AlgEquiv.restrictScalarsHom K) N)
            (MonoidHom.id (Ω ≃ₐ[K] Ω)) =
          (f : ℝ) * (localCardinalSwan E Ω N (MonoidHom.id (Ω ≃ₐ[E] Ω)) +
            ((δ : ℝ) + 1 - e) * Real.log (Nat.card N.V))

end Langlands.Henniart.Laumon
