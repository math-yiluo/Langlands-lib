import Langlands.Algebra.ReductiveCenterDerived
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.DirectSum.Basis

/-! # Cartan root spaces of a reductive Lie algebra -/

set_option autoImplicit false

noncomputable section

open LieAlgebra LieModule

namespace Langlands.Algebra.HarishChandra

variable {k L : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

/-- The ordinary weight spaces at a reductive Cartan span the algebra.
The nonzero weights have the root-space properties of the derived ideal. -/
structure CartanRootDecomposition (H : LieSubalgebra k L) : Prop where
  abelian : IsLieAbelian H
  zero_weight : (weightSpace L (0 : H → k) : Submodule k L) = H.toSubmodule
  span_weights : (⨆ α : H → k, weightSpace L α) = ⊤
  finrank_weight : ∀ α : H → k, α ≠ 0 → weightSpace L α ≠ ⊥ →
    Module.finrank k (weightSpace L α) = 1
  exists_opposite : ∀ α : H → k, α ≠ 0 → weightSpace L α ≠ ⊥ →
    ∃ (e : L) (_ : e ∈ weightSpace L α) (f : L) (_ : f ∈ weightSpace L (-α)) (h : H),
      ⁅e, f⁆ = (h : L) ∧ α h = 2
  reduced : ∀ α : H → k, α ≠ 0 → weightSpace L α ≠ ⊥ →
    ∀ c : k, c ≠ 0 → weightSpace L (c • α) ≠ ⊥ → c = 1 ∨ c = -1

/-- Splitting off the center transports the Cartan decomposition and its
opposite-root data from the semisimple derived ideal. -/
theorem cartanRootDecomposition [HasCentralRadical k L]
    (H : LieSubalgebra k L) [hH : H.IsCartanSubalgebra] : CartanRootDecomposition H := by
  classical
  let Z := center k L
  let D := derivedSeries k L 1
  have hr := HasCentralRadical.radical_eq_center (R := k) (L := L)
  let : IsKilling k (L ⧸ center k L) := isKilling_centerQuotient hr
  let : IsKilling k D := isKilling_derived_of_radical_eq_center hr
  let s : (Z × D) ≃ₗ⁅k⁆ L := centerProdDerivedEquiv
  let J := H.comap D.incl
  have hsplit (x : L) : ((s.symm x).1 : L) + ((s.symm x).2 : L) = x :=
    s.apply_symm_apply x
  have hz (z : Z) : (z : L) ∈ H := by
    rw [← hH.self_normalizing, H.mem_normalizer_iff']
    exact fun y _ => z.property y ▸ H.zero_mem
  have hj (x : H) : (s.symm x).2 ∈ J := by
    change ((s.symm x).2 : L) ∈ H
    rw [eq_sub_of_add_eq' (hsplit x)]
    exact H.sub_mem x.property (hz (s.symm x).1)
  let incl : J →ₗ⁅k⁆ H :=
    { toFun := fun x => ⟨((x : D) : L), x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := rfl }
  have hinj : Function.Injective incl := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : H => (z : L)) h))
  let hJ : J.IsCartanSubalgebra := by
    refine ⟨hinj.lieAlgebra_isNilpotent, le_antisymm ?_ J.le_normalizer⟩
    intro d hd
    change (d : L) ∈ H
    rw [← hH.self_normalizing, H.mem_normalizer_iff]
    intro x hx
    rw [← hsplit x, lie_add, (s.symm x).1.property d, zero_add]
    exact (J.mem_normalizer_iff d).mp hd _ (hj ⟨x, hx⟩)
  let proj (x : H) : J := ⟨(s.symm x).2, hj x⟩
  have hincl (d : D) : s.symm (d : L) = (0, d) := by
    apply s.injective
    change s (s.symm (d : L)) = s (0, d)
    rw [s.apply_symm_apply]
    change (d : L) = ((0 : Z) : L) + (d : L)
    rw [ZeroMemClass.coe_zero, zero_add]
  have hbracket (x : H) (d : D) :
      ⁅(x : L), (d : L)⁆ = ((⁅(proj x : D), d⁆ : D) : L) := by
    change _ = ⁅((s.symm x).2 : L), (d : L)⁆
    conv_lhs => rw [← hsplit x, add_lie, ← lie_skew, (s.symm x).1.property d, neg_zero, zero_add]
  have habelian : IsLieAbelian H := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    change ⁅(x : L), (y : L)⁆ = 0
    rw [← hsplit (y : L), lie_add, (s.symm y).1.property x, zero_add, hbracket x]
    have h : ⁅proj x, proj y⁆ = 0 := trivial_lie_zero J J _ _
    exact congrArg (fun z : J => ((z : D) : L)) h
  have hzero : (weightSpace L (0 : H → k) : Submodule k L) = H.toSubmodule := by
    ext x
    change x ∈ weightSpace L (0 : H → k) ↔ x ∈ H
    rw [mem_weightSpace]
    constructor
    · intro hx
      rw [← hH.self_normalizing, H.mem_normalizer_iff']
      intro y hy
      have he := hx ⟨y, hy⟩
      change ⁅y, x⁆ = (0 : k) • x at he
      rw [he, zero_smul]
      exact H.zero_mem
    · intro hx y
      have h := habelian.trivial y ⟨x, hx⟩
      simpa using congrArg (fun z : H => (z : L)) h
  have hroot (β : J → k) : rootSpace J β = weightSpace D β :=
    le_antisymm
      (fun x hx => (mem_weightSpace β x).mpr fun y =>
        IsKilling.lie_eq_smul_of_mem_rootSpace hx y)
      (weightSpace_le_genWeightSpace D β)
  have hlift (β : J → k) (d : D) (hd : d ∈ weightSpace D β) :
      (d : L) ∈ weightSpace L (β ∘ proj) := by
    refine (mem_weightSpace _ _).mpr fun x => ?_
    change ⁅(x : L), (d : L)⁆ = β (proj x) • (d : L)
    have he : ⁅(proj x : D), d⁆ = β (proj x) • d := (mem_weightSpace _ _).mp hd (proj x)
    rw [hbracket, he]
    rfl
  let W : LieSubmodule k H L := ⨆ α : H → k, weightSpace L α
  have hD (d : D) : (d : L) ∈ W := by
    have hd : d ∈ ⨆ β : J → k, weightSpace D β := by
      simpa only [← hroot, rootSpace, iSup_genWeightSpace_eq_top] using
        (LieSubmodule.mem_top d : d ∈ (⊤ : LieSubmodule k J D))
    induction hd using LieSubmodule.iSup_induction' with
    | mem β d hd => exact LieSubmodule.mem_iSup_of_mem (β ∘ proj) (hlift β d hd)
    | zero => exact W.zero_mem
    | add d₁ d₂ _ _ hd₁ hd₂ => exact W.add_mem hd₁ hd₂
  have hspan : W = ⊤ := by
    apply top_unique
    intro x _
    rw [← hsplit x]
    apply W.add_mem _ (hD (s.symm x).2)
    apply LieSubmodule.mem_iSup_of_mem (0 : H → k)
    change ((s.symm x).1 : L) ∈ (weightSpace L (0 : H → k) : Submodule k L)
    rw [hzero]
    exact hz (s.symm x).1
  have hmem {α : H → k} (hα : α ≠ 0) {x : L} (hx : x ∈ weightSpace L α) :
      (s.symm x).1 = 0 ∧ (s.symm x).2 ∈ weightSpace D (α ∘ incl) := by
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hα
    have he (z : H) : s.symm ⁅(z : L), x⁆ = s.symm (α z • x) :=
      congrArg s.symm ((mem_weightSpace _ _).mp hx z)
    have hfirst := congrArg Prod.fst (he y)
    rw [s.symm.map_lie, map_smul] at hfirst
    change ⁅(s.symm y).1, (s.symm x).1⁆ = α y • (s.symm x).1 at hfirst
    rw [trivial_lie_zero] at hfirst
    refine ⟨(smul_eq_zero.mp hfirst.symm).resolve_left hy, (mem_weightSpace _ _).mpr ?_⟩
    intro z
    have hsecond := congrArg Prod.snd (he (incl z))
    rw [s.symm.map_lie, map_smul] at hsecond
    change ⁅(s.symm ((z : D) : L)).2, (s.symm x).2⁆ = α (incl z) • (s.symm x).2 at hsecond
    rw [hincl] at hsecond
    exact hsecond
  have hrestrict {α : H → k} (hα : α ≠ 0) (hn : weightSpace L α ≠ ⊥) :
      (α ∘ incl) ∘ proj = α := by
    obtain ⟨x, hx, hx0⟩ :=
      (Submodule.ne_bot_iff (weightSpace L α : Submodule k L)).mp
        (fun h => hn ((LieSubmodule.toSubmodule_inj _ _).mp h))
    have hx' : ((s.symm x).2 : L) = x := by simpa [(hmem hα hx).1] using hsplit x
    have hm := hlift (α ∘ incl) (s.symm x).2 (hmem hα hx).2
    rw [hx'] at hm
    funext y
    exact smul_left_injective k hx0
      (((mem_weightSpace _ _).mp hm y).symm.trans ((mem_weightSpace _ _).mp hx y))
  let restrictWeight (α : H → k) (hα : α ≠ 0) (hn : weightSpace L α ≠ ⊥) :
      Weight k J D :=
    ⟨α ∘ incl, by
      rw [← rootSpace, hroot]
      obtain ⟨x, hx, hx0⟩ :=
        (Submodule.ne_bot_iff (weightSpace L α : Submodule k L)).mp
          (fun h => hn ((LieSubmodule.toSubmodule_inj _ _).mp h))
      intro h
      have hd : (s.symm x).2 = 0 := by
        simpa [h] using (hmem hα hx).2
      exact hx0 (by simpa [(hmem hα hx).1, hd] using (hsplit x).symm)⟩
  have hnonzero {α : H → k} (hα : α ≠ 0) (hn : weightSpace L α ≠ ⊥) :
      (restrictWeight α hα hn).IsNonZero := by
    intro h
    apply hα
    rw [← hrestrict hα hn]
    exact congrArg (fun f : J → k => f ∘ proj) h
  refine ⟨habelian, hzero, hspan, ?_, ?_, ?_⟩
  · intro α hα hn
    let β := restrictWeight α hα hn
    have ha : (β : J → k) ∘ proj = α := hrestrict hα hn
    let f : weightSpace D β →ₗ[k] weightSpace L α :=
      { toFun := fun d => ⟨(d : D), ha ▸ hlift β d d.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let e := LinearEquiv.ofBijective f ⟨fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : weightSpace L α => (x : L)) h)), by
        intro x
        have hm := hmem hα x.property
        refine ⟨⟨(s.symm x).2, hm.2⟩, Subtype.ext ?_⟩
        change ((s.symm x).2 : L) = (x : L)
        simpa [hm.1] using hsplit (x : L)⟩
    rw [← e.finrank_eq, ← hroot]
    exact IsKilling.finrank_rootSpace_eq_one β (hnonzero hα hn)
  · intro α hα hn
    let β := restrictWeight α hα hn
    have hb := hnonzero hα hn
    obtain ⟨h, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hb
    have heq : (β : J → k) ∘ proj = α := hrestrict hα hn
    have hneg : (-(β : J → k)) ∘ proj = -α := congrArg Neg.neg heq
    refine ⟨(e : L), heq ▸ hlift β e (hroot β ▸ he), (f : L), ?_,
      incl (IsKilling.coroot β), ?_, ?_⟩
    · rw [← hneg]
      exact hlift _ f (hroot _ ▸ hf)
    · exact congrArg Subtype.val (ht.lie_e_f.trans (ht.h_eq_coroot hb he hf))
    · exact IsKilling.root_apply_coroot hb
  · intro α hα hn c hc hcn
    let a := restrictWeight α hα hn
    let b := restrictWeight (c • α) (smul_ne_zero hc hα) hcn
    have hb := hnonzero (smul_ne_zero hc hα) hcn
    obtain ⟨x, hx⟩ := Function.ne_iff.mp (hnonzero hα hn)
    rcases IsKilling.eq_neg_or_eq_of_eq_smul a b hb c rfl with he | he
    · right
      exact mul_right_cancel₀ hx ((congrArg (fun w : Weight k J D => w x) he).trans
        (neg_one_mul _).symm)
    · left
      exact mul_right_cancel₀ hx ((congrArg (fun w : Weight k J D => w x) he).trans
        (one_mul _).symm)

/-- A basis made of Cartan and root vectors, with exactly one vector for each
nonzero weight that occurs. -/
structure CartanWeightBasis (H : LieSubalgebra k L) (ι : Type*) where
  basis : Module.Basis ι k L
  weight : ι → H →ₗ[k] k
  mem : ∀ i, basis i ∈ weightSpace L (⇑(weight i))
  unique_index : ∀ i j, weight i ≠ 0 → weight i = weight j → i = j
  exists_index : ∀ α : H →ₗ[k] k, α ≠ 0 → weightSpace L (⇑α) ≠ ⊥ →
    ∃ i, weight i = α

omit [IsAlgClosed k] in
theorem CartanRootDecomposition.exists_weightBasis {H : LieSubalgebra k L}
    [H.IsCartanSubalgebra] (hR : CartanRootDecomposition H) :
    ∃ r : ℕ, Nonempty (CartanWeightBasis H (Fin r)) := by
  classical
  let W (ψ : H → k) : Submodule k L := weightSpace L ψ
  have hIndep : iSupIndep W :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace k H L)).mono
      (fun ψ => weightSpace_le_genWeightSpace L ψ)
  have hSum : (⨆ ψ, W ψ) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, hR.span_weights]
    rfl
  have hInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hIndep hSum
  let B (ψ : H → k) := Module.finBasis k (W ψ)
  let c := hInternal.collectedBasis B
  let I := Σ ψ : H → k, Fin (Module.finrank k (W ψ))
  let : Finite I := Module.Finite.finite_basis c
  let : Fintype I := Fintype.ofFinite I
  let f : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let b := c.reindex f.symm
  let χ (i : Fin (Fintype.card I)) := (f i).1
  have hm (i : Fin (Fintype.card I)) : b i ∈ weightSpace L (χ i) := by
    have hb : b i = c (f i) := by simp [b]
    rw [hb]
    exact hInternal.collectedBasis_mem B (f i)
  have hn (i : Fin (Fintype.card I)) : weightSpace L (χ i) ≠ ⊥ := by
    intro h
    exact b.ne_zero i (by simpa [h] using hm i)
  let a (i : Fin (Fintype.card I)) : Weight k H L :=
    ⟨χ i, fun h => hn i (bot_unique (h ▸ weightSpace_le_genWeightSpace L (χ i)))⟩
  let α (i : Fin (Fintype.card I)) := (a i).toLinear k H L
  refine ⟨_, ⟨⟨b, α, hm, ?_, ?_⟩⟩⟩
  · intro i j hne he
    have hχ : χ i ≠ 0 := fun h => hne (LinearMap.ext (congrFun h))
    have hEq : χ i = χ j := congrArg (fun w : H →ₗ[k] k => (w : H → k)) he
    have hDim := hR.finrank_weight (χ i) hχ (hn i)
    apply f.injective
    change (f i).1 = (f j).1 at hEq
    change Module.finrank k (W (f i).1) = 1 at hDim
    generalize f i = p at hEq hDim ⊢
    generalize f j = q at hEq ⊢
    rcases p with ⟨ψ, p⟩
    rcases q with ⟨φ, q⟩
    change ψ = φ at hEq
    subst φ
    congr 1
    change Module.finrank k (W ψ) = 1 at hDim
    exact Fin.ext (by omega)
  · intro ψ hψ hspace
    have hne : (ψ : H → k) ≠ 0 := fun h => hψ (LinearMap.ext (congrFun h))
    have hDim : Module.finrank k (W ψ) = 1 := hR.finrank_weight ψ hne hspace
    let j : I := ⟨ψ, ⟨0, by omega⟩⟩
    refine ⟨f.symm j, LinearMap.ext fun h => ?_⟩
    change (f (f.symm j)).1 h = ψ h
    rw [f.apply_symm_apply]

end Langlands.Algebra.HarishChandra
