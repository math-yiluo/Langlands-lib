import Langlands.Covering.KazhdanPatterson.CyclicExtension
import Langlands.Covering.KazhdanPatterson.CoinductionIrreducible
import Langlands.Representation.CuspidalSupport.CuspidalTensorAssociationProof
import Langlands.Representation.CommutatorTwistModel

/-! # A maximal extension across a finite abelian quotient -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Representation Langlands.Weil.InductionSemisimplicity
open scoped commutatorElement

universe uG uV

variable {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Only finitely many subgroups contain a normal subgroup of finite index. -/
theorem finite_setOf_le (N : Subgroup G) [N.Normal] [N.FiniteIndex] :
    {K : Subgroup G | N ≤ K}.Finite := by
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (Subgroup (G ⧸ N)) :=
    Finite.of_injective (fun H : Subgroup (G ⧸ N) => (H : Set (G ⧸ N))) SetLike.coe_injective
  apply Set.Finite.of_finite_image (f := fun K : Subgroup G => K.map (QuotientGroup.mk' N))
    (Set.toFinite _)
  intro K hK K' hK' h
  have h' := congrArg (Subgroup.comap (QuotientGroup.mk' N)) h
  simp only [Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at h'
  rwa [sup_eq_left.mpr hK, sup_eq_left.mpr hK'] at h'

/-- Mackey's disjointness for a representation `σ` of a subgroup `K`, written elementwise: for
`x ∉ K`, every linear map `T` with `T σ(x k x⁻¹) = σ(k) T` whenever `x k x⁻¹ ∈ K` is zero. -/
def MackeyDisjoint (K : Subgroup G) (σ : Representation ℂ K V) : Prop :=
  ∀ x : G, x ∉ K → ∀ T : V →ₗ[ℂ] V,
    (∀ (k : K) (hk : x * k * x⁻¹ ∈ K), T * σ ⟨x * k * x⁻¹, hk⟩ = σ k * T) → T = 0

/-- For a normal subgroup, the elementwise form gives the Library's `ConjugatesDisjoint`. -/
theorem conjugatesDisjoint_of_mackeyDisjoint {K : Subgroup G} [K.Normal]
    {σ : Representation ℂ K V} (h : MackeyDisjoint K σ) :
    Clifford.ConjugatesDisjoint K K le_rfl σ σ := by
  intro x hx T
  have hT := h x hx T.toLinearMap (fun k hk => LinearMap.ext fun v =>
    T.isIntertwining _ _ k v)
  ext v
  exact LinearMap.congr_fun hT v

/-- **Maximal extension** (the iteration of Mezo's Step 3). Let `N` be a normal subgroup of finite
index containing every commutator, and `ρ` an irreducible representation of `N` on a nonzero
space whose self-intertwiners are all scalar. Then some subgroup `K ⊇ N` carries an irreducible
representation `σ` on the same space restricting to `ρ` and satisfying Mackey's disjointness. -/
theorem exists_maximal_extension (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hcomm : ∀ x y : G, ⁅x, y⁆ ∈ N) [Nontrivial V] (ρ : Representation ℂ N V)
    (hρ : ρ.IsIrreducible)
    (hS : ∀ f : ρ.IntertwiningMap ρ, ∃ c : ℂ, f = c • IntertwiningMap.id ρ) :
    ∃ (K : Subgroup G) (hNK : N ≤ K) (σ : Representation ℂ K V),
      (σ.comp (Subgroup.inclusion hNK) : Representation ℂ N V) = ρ ∧ σ.IsIrreducible ∧
        MackeyDisjoint K σ := by
  classical
  let P : Subgroup G → Prop := fun K =>
    ∃ hNK : N ≤ K, ∃ σ : Representation ℂ K V, (σ.comp (Subgroup.inclusion hNK) :
      Representation ℂ N V) = ρ
  have hfin : {K | P K}.Finite := (finite_setOf_le N).subset fun K hK => hK.1
  have hne : {K | P K}.Nonempty := ⟨N, le_rfl, ρ, MonoidHom.ext fun _ => rfl⟩
  obtain ⟨K, ⟨hNK, σ, hσ⟩, hmax⟩ := hfin.exists_maximal hne
  subst hσ
  have hσirr : σ.IsIrreducible :=
    FiniteRepresentation.SplitDegree.isIrreducible_of_comp σ (Subgroup.inclusion hNK) hρ
  have hSσ : ∀ f : σ.IntertwiningMap σ, ∃ c : ℂ, f = c • IntertwiningMap.id σ := by
    intro f
    obtain ⟨c, hc⟩ := hS (f.toLinearMap.intertwiningMap_of_isIntertwiningMap
      (σ.comp (Subgroup.inclusion hNK) : Representation ℂ N V)
      (σ.comp (Subgroup.inclusion hNK) : Representation ℂ N V)
      fun n v => f.isIntertwining _ _ _ v)
    refine ⟨c, IntertwiningMap.ext (LinearMap.ext fun v => ?_)⟩
    exact congrArg (fun g : Representation.IntertwiningMap
      (σ.comp (Subgroup.inclusion hNK) : Representation ℂ N V)
      (σ.comp (Subgroup.inclusion hNK) : Representation ℂ N V) => g v) hc
  refine ⟨K, hNK, σ, rfl, hσirr, ?_⟩
  intro x hx T hT
  by_contra hT0
  let : K.Normal := CommutatorTwistModel.normal_of_commutator_mem K fun g h => by
    rw [← commutatorElement_def]
    exact hNK (hcomm g h)
  let : K.FiniteIndex := Subgroup.finiteIndex_of_le hNK
  -- the conjugate of `σ` by `x` and the intertwining map `T`
  let φ : K →* K := conjugateInclusion K K le_rfl x
  have hφ : Function.Surjective φ := fun k =>
    ⟨conjugateInclusion K K le_rfl x⁻¹ k, Subtype.ext (by simp [φ, conjugateInclusion, mul_assoc])⟩
  let Tm : Representation.IntertwiningMap (σ.comp φ : Representation ℂ K V) σ :=
    T.intertwiningMap_of_isIntertwiningMap (σ.comp φ : Representation ℂ K V) σ fun k v =>
      LinearMap.congr_fun (hT k (Subgroup.Normal.conj_mem ‹K.Normal› _ k.2 x)) v
  have hTm0 : Tm ≠ 0 := fun h => hT0 (LinearMap.ext fun v =>
    congrArg (fun g : Representation.IntertwiningMap (σ.comp φ : Representation ℂ K V) σ => g v) h)
  have : σ.IsIrreducible := hσirr
  have : Representation.IsIrreducible (σ.comp φ : Representation ℂ K V) :=
    CuspidalSupport.isIrreducible_comp_of_surjective σ φ hφ
  have hbij := (IsIrreducible.bijective_or_eq_zero Tm).resolve_right hTm0
  let e := LinearEquiv.ofBijective T hbij
  have heT : ∀ w, e w = T w := fun w => rfl
  let Tu : (V →ₗ[ℂ] V)ˣ :=
    { val := T
      inv := e.symm.toLinearMap
      val_inv := LinearMap.ext fun v => by
        change T (e.symm v) = v
        rw [← heT]
        exact e.apply_symm_apply v
      inv_val := LinearMap.ext fun v => by
        change e.symm (T v) = v
        rw [← heT]
        exact e.symm_apply_apply v }
  have hcyc : CyclicIntertwines K x⁻¹ σ Tu := by
    intro k
    have hk' : x⁻¹ * (k : G) * x ∈ K := by
      have := Subgroup.Normal.conj_mem ‹K.Normal› _ k.2 x⁻¹
      simpa using this
    have hmem : x * ((⟨x⁻¹ * k * x, hk'⟩ : K) : G) * x⁻¹ ∈ K := by
      simp [mul_assoc]
    have h1 := hT ⟨_, hk'⟩ hmem
    rw [show (⟨x * ((⟨x⁻¹ * k * x, hk'⟩ : K) : G) * x⁻¹, hmem⟩ : K) = k from
      Subtype.ext (by simp [mul_assoc])] at h1
    have e2 : Clifford.conjPow K x⁻¹ 1 k = ⟨_, hk'⟩ := Subtype.ext (by simp)
    change T * σ k = σ (Clifford.conjPow K x⁻¹ 1 k) * T
    rw [e2]
    exact h1
  have hpos : 0 < cyclicOrder K x⁻¹ := by
    have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    exact orderOf_pos _
  obtain ⟨T₁, hT₁, hk₁, -⟩ := exists_cyclicRootCondition K x⁻¹ σ hSσ hpos Tu hcyc
  have hP : P (cyclicJoin K x⁻¹) := by
    refine ⟨hNK.trans (le_cyclicJoin K x⁻¹), cyclicExtension K x⁻¹ σ T₁ hT₁ hk₁,
      MonoidHom.ext fun n => ?_⟩
    change cyclicExtension K x⁻¹ σ T₁ hT₁ hk₁
      (Subgroup.inclusion (le_cyclicJoin K x⁻¹) (Subgroup.inclusion hNK n)) =
        σ (Subgroup.inclusion hNK n)
    rw [cyclicExtension_inclusion]
  have hle := hmax hP (le_cyclicJoin K x⁻¹)
  exact hx (by simpa using hle (cyclicJoinGenerator K x⁻¹).2)

end Langlands.KazhdanPatterson
