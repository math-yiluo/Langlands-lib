import Langlands.Endoscopy.CoTempered.OppositeEigenvaluesStatement

/-! # Comparison of the two support constants and the one-summand test -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

universe u v w

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
  {P : TwoSummands ρ} {Q : TwoSummands σ} {A : ρ.IntertwiningMap ρ}
  {R : σ.IntertwiningMap σ} {B : V ≃ₗ[ℂ] V}

/-- Transport a scalar by applying the linear map on morphisms to the
composite of the tempered operator and a summand inclusion. -/
theorem AubertTransport.actsBy (D : AubertTransport Q P R B) {i : Bool} {z : ℂ}
    (h : ActsBy (Q.part i).toSubmodule R.toLinearMap z) :
    ActsBy (P.part i).toSubmodule B.toLinearMap z := by
  have he : R.comp (Q.incl i) = z • Q.incl i := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact h x.val x.property
  have hd := D.comp i
  rw [he, map_smul, D.incl] at hd
  intro x hx
  exact DFunLike.congr_fun hd.symm (⟨x, hx⟩ : (P.part i).toSubmodule)

variable {S : SupportDecomposition ρ B} {c : Bool → ℂ}

private theorem decompose (S : SupportDecomposition ρ B) (x : V) :
    ∃ p ∈ S.space false, ∃ m ∈ S.space true, p + m = x := by
  apply Submodule.mem_sup.mp
  rw [S.compl.sup_eq_top]
  exact Submodule.mem_top

/-- If the constants differ, a common invariant subspace containing a nonzero
vector contains a nonzero vector supported on a single component. -/
private theorem supportedVector (hc : ComponentwiseProportionality A S c)
    (hne : c false ≠ c true) (U : Submodule ℂ V) (hU : ∃ x ∈ U, x ≠ 0)
    (hA : ∀ x ∈ U, A x ∈ U) (hB : ∀ x ∈ U, B x ∈ U) :
    ∃ b, ∃ v ∈ U, v ∈ S.space b ∧ v ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := hU
  obtain ⟨p, hp, m, hm, rfl⟩ := decompose S x
  by_cases h0 : m = 0
  · subst m
    rw [add_zero] at hx hx0
    exact ⟨S.perm false, B p, hB p hx, S.permutes false p hp, B.map_ne_zero_iff.mpr hx0⟩
  have hcut : A (p + m) - c false • B (p + m) = (c true - c false) • B m := by
    rw [map_add, map_add, (hc false).2 p hp, (hc true).2 m hm, smul_add,
      add_sub_add_left_eq_sub, sub_smul]
  have hmem : B m ∈ U := by
    apply (U.smul_mem_iff (sub_ne_zero.mpr hne.symm)).mp
    rw [← hcut]
    exact U.sub_mem (hA _ hx) (U.smul_mem _ (hB _ hx))
  exact ⟨S.perm true, B m, hmem, S.permutes true m hm, B.map_ne_zero_iff.mpr h0⟩

/-- One nonzero invariant summand on which the transported operator acts by a
scalar suffices to identify the two constants. -/
theorem ComponentwiseProportionality.constants_eq (hc : ComponentwiseProportionality A S c)
    (π : Subrepresentation ρ) (hπ : ∃ x ∈ π.toSubmodule, x ≠ 0)
    (hA : ∀ x ∈ π.toSubmodule, A x ∈ π.toSubmodule) {z : ℂ}
    (hB : ActsBy π.toSubmodule B.toLinearMap z) : c false = c true := by
  by_contra hne
  obtain ⟨b, v, hv, hb, hv0⟩ := supportedVector hc hne π.toSubmodule hπ hA (by
    intro x hx
    have he : B x = z • x := hB x hx
    rw [he]
    exact π.toSubmodule.smul_mem _ hx)
  have hgv : ρ S.swap v ∈ π.toSubmodule := π.apply_mem_toSubmodule _ hv
  have hgv0 : ρ S.swap v ≠ 0 := by
    rw [← map_zero (ρ S.swap)]
    exact (ρ.apply_bijective S.swap).injective.ne hv0
  have hcomm : ρ S.swap (B v) = B (ρ S.swap v) := by
    calc
      ρ S.swap (B v) = ρ S.swap (z • v) := congrArg (ρ S.swap) (hB v hv)
      _ = z • ρ S.swap v := map_smul _ _ _
      _ = B (ρ S.swap v) := (hB _ hgv).symm
  have he : c (!b) = c b := by
    apply smul_left_injective ℂ (B.map_ne_zero_iff.mpr hgv0)
    calc
      c (!b) • B (ρ S.swap v) = A (ρ S.swap v) := ((hc _).2 _ (S.exchange b v hb)).symm
      _ = ρ S.swap (A v) := Representation.IntertwiningMap.isIntertwining _ _ A _ _
      _ = c b • B (ρ S.swap v) := by rw [(hc b).2 v hb, map_smul, hcomm]
  cases b
  · exact hne he.symm
  · exact hne he

/-- Assemble the two restrictions using the equality of constants. -/
theorem ComponentwiseProportionality.ordinary (hc : ComponentwiseProportionality A S c)
    (he : c false = c true) : OrdinaryProportionality A B (c false) := by
  refine ⟨(hc false).1, LinearMap.ext ?_⟩
  intro x
  obtain ⟨p, hp, m, hm, rfl⟩ := decompose S x
  change A (p + m) = c false • B (p + m)
  rw [map_add, map_add, (hc false).2 p hp, (hc true).2 m hm, he, smul_add]

private theorem uniqueScalar {U : Submodule ℂ V} (hU : ∃ x ∈ U, x ≠ 0)
    {T : Module.End ℂ V} {a b : ℂ} (ha : ActsBy U T a) (hb : ActsBy U T b) : a = b := by
  obtain ⟨x, hx, hx0⟩ := hU
  exact smul_left_injective ℂ hx0 ((ha x hx).symm.trans (hb x hx))

/-- A common nonzero multiple preserves opposition. Each summand detects its
scalar, so agreement with one of two opposite values gives both actions. -/
theorem OrdinaryProportionality.oppositeActions {k : ℂ} (hk : OrdinaryProportionality A B k)
    {r : Bool → ℂ} (hB : ∀ i, ActsBy (P.part i).toSubmodule B.toLinearMap (r i))
    (hr : r true = -r false) : OppositeActions P A r k := by
  have hact (i : Bool) : ActsBy (P.part i).toSubmodule A.toLinearMap (k * r i) := by
    intro x hx
    rw [hk.2, LinearMap.smul_apply, hB i x hx, mul_smul]
  have hopp : k * r true = -(k * r false) := by rw [hr, mul_neg]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨mul_ne_zero hk.1 ?_, hact i⟩
    obtain ⟨x, hx, hx0⟩ := P.nonzero i
    intro hz
    apply B.map_ne_zero_iff.mpr hx0
    exact (hB i x hx).trans (by rw [hz, zero_smul])
  · intro ε hε
    have he (i : Bool) := uniqueScalar (P.nonzero i) (hε i) (hact i)
    rw [he true, he false, hopp]
  · intro χ hχ i hi j
    have he := uniqueScalar (P.nonzero i) hi (hact i)
    have hj : χ j = k * r j := by
      cases i <;> cases j
      · exact he
      · rw [hχ, he, hopp]
      · rw [hχ, hopp] at he
        exact neg_injective he
      · exact he
    rw [hj]
    exact hact j

/-- AGIKMS Lemma 6.3.2 in the two-summand operator formulation. -/
theorem oppositeEigenvalues : OppositeEigenvaluesStatement.{u,v,w} := by
  intro G _ V _ _ W _ _ ρ σ P Q A R B D r hr
  have hB (i : Bool) := D.actsBy (hr.1 i)
  constructor
  · intro k hk
    exact hk.oppositeActions hB hr.2
  · intro S c hA hc
    have he := hc.constants_eq (P.part false) (P.nonzero false) (hA false) (hB false)
    have hk := hc.ordinary he
    exact ⟨he, hk, hk.oppositeActions hB hr.2⟩

end Langlands.Endoscopy.CoTempered
