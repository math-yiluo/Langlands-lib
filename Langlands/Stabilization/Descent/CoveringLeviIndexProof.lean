import Langlands.Stabilization.Descent.CoveringLeviIndex
import Langlands.Endoscopy.LocalDuality.ComponentsProof
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.GroupTheory.Index

/-! # Proof of the relative Levi index in MW VII.4.4 -/

noncomputable section

namespace Langlands.Stabilization.Descent
namespace CoveringIndex

open Langlands.Endoscopy.LocalDuality Representation

universe u v w

variable {Γ : Type u} [Group Γ] {P Q : Type v} [AddCommGroup P] [AddCommGroup Q]

section Evaluation

variable (ρ : Representation ℤ Γ P)

private def ev : P →ₗ[ℤ] centreLattice ρ :=
  (invariantCharacters ρ).subtype.dualMap ∘ₗ Module.Dual.eval ℤ P

private lemma ev_apply (x : P) (χ : invariantCharacters ρ) :
    ev ρ x χ = χ.val x := rfl

private lemma ev_natural (τ : Representation ℤ Γ Q) (r : P →ₗ[ℤ] Q)
    (hr : ∀ g x, r (ρ g x) = τ g (r x)) (x : P) :
    (characterPullback ρ τ r hr).dualMap (ev ρ x) = ev τ (r x) := rfl

private abbrev T := Submodule.torsion ℤ (Coinvariants ρ)

private def proj : P →ₗ[ℤ] (Coinvariants ρ ⧸ T ρ) :=
  (T ρ).mkQ ∘ₗ Coinvariants.mk ρ

private lemma proj_surj : Function.Surjective (proj ρ) :=
  (T ρ).mkQ_surjective.comp (Coinvariants.mk_surjective ρ)

private def pull : Module.Dual ℤ (Coinvariants ρ ⧸ T ρ) →ₗ[ℤ] invariantCharacters ρ :=
  (proj ρ).dualMap.codRestrict _ fun χ g x => by
    change χ ((T ρ).mkQ (Coinvariants.mk ρ (ρ g x))) =
      χ ((T ρ).mkQ (Coinvariants.mk ρ x))
    rw [Coinvariants.mk_self_apply]

private lemma pull_surj : Function.Surjective (pull ρ) := by
  intro χ
  let ψ := Coinvariants.lift ρ χ.val (fun g => LinearMap.ext (χ.property g))
  have ht : T ρ ≤ LinearMap.ker ψ := by
    intro x hx
    obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff x).mp hx
    have e := congrArg ψ hn
    change ψ ((n.val : ℤ) • x) = ψ 0 at e
    rw [map_smul, map_zero, smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (nonZeroDivisors.ne_zero n.property)
  exact ⟨(T ρ).liftQ ψ ht, rfl⟩

private lemma reflexive (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    Module.IsReflexive ℤ (A ⧸ Submodule.torsion ℤ A) := by
  have : Module.Free ℤ (A ⧸ Submodule.torsion ℤ A) := by infer_instance
  exact Module.IsReflexive.of_finite_of_free _ _

variable [Module.Finite ℤ P]

private lemma ev_surj : Function.Surjective (ev ρ) := by
  have : Module.IsReflexive ℤ (Coinvariants ρ ⧸ T ρ) :=
    @reflexive (Coinvariants ρ) _ (Module.Finite.of_surjective (Coinvariants.mk ρ) (Coinvariants.mk_surjective ρ))
  intro y
  obtain ⟨a, ha⟩ := (Module.bijective_dual_eval ℤ (Coinvariants ρ ⧸ T ρ)).2
    (y ∘ₗ pull ρ)
  obtain ⟨x, rfl⟩ := proj_surj ρ a
  refine ⟨x, LinearMap.ext fun χ => ?_⟩
  obtain ⟨ψ, rfl⟩ := pull_surj ρ χ
  exact LinearMap.congr_fun ha ψ

private lemma ev_zero (x : P) :
    ev ρ x = 0 ↔ Coinvariants.mk ρ x ∈ T ρ := by
  have : Module.IsReflexive ℤ (Coinvariants ρ ⧸ T ρ) :=
    @reflexive (Coinvariants ρ) _ (Module.Finite.of_surjective (Coinvariants.mk ρ) (Coinvariants.mk_surjective ρ))
  rw [← Submodule.Quotient.mk_eq_zero]
  change ev ρ x = 0 ↔ proj ρ x = 0
  constructor
  · intro h
    apply (Module.bijective_dual_eval ℤ (Coinvariants ρ ⧸ T ρ)).1
    rw [map_zero]
    exact LinearMap.ext fun ψ => LinearMap.congr_fun h (pull ρ ψ)
  · intro h
    apply LinearMap.ext
    intro χ
    obtain ⟨ψ, rfl⟩ := pull_surj ρ χ
    exact (congrArg ψ h).trans (map_zero ψ)

private lemma component_card :
    Nat.card (Components ρ) = Nat.card (TorsionCoinvariants ρ) := by
  obtain ⟨ht, _, e, _⟩ := componentDuality ρ
  rw [Nat.card_congr e.toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ ℂ]
  rfl

private lemma component_index :
    (Coinvariants.ker ρ).toAddSubgroup.relIndex (LinearMap.ker (ev ρ)).toAddSubgroup =
      Nat.card (Components ρ) := by
  have hk : (Coinvariants.ker ρ).toAddSubgroup = (Coinvariants.mk ρ).toAddMonoidHom.ker :=
    AddSubgroup.ext fun x => (Coinvariants.mk_eq_zero ρ).symm
  have him : (LinearMap.ker (ev ρ)).toAddSubgroup.map (Coinvariants.mk ρ).toAddMonoidHom =
      (T ρ).toAddSubgroup := by
    ext a
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective ρ a
    constructor
    · rintro ⟨y, hy, e⟩
      rw [← e]
      exact (ev_zero ρ y).mp hy
    · exact fun h => ⟨x, (ev_zero ρ x).mpr h, rfl⟩
  rw [hk, AddSubgroup.relIndex_ker, him, component_card]
  rfl

end Evaluation

section Permutation

variable {ι : Type w} [Fintype ι]

private def permute (p : Equiv.Perm ι) : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) where
  toFun f i := f (p.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma permute_basis (p : Equiv.Perm ι) (i : ι) :
    permute p (Pi.basisFun ℤ ι i) = Pi.basisFun ℤ ι (p i) := by
  classical
  ext j
  simp [permute, Pi.basisFun_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- An invariant map out of a permutation module factors through an invariant map
to the free module on the images of the basis vectors. -/
private lemma free_lift {B : Type*} [AddCommGroup B] (w : (ι → ℤ) →ₗ[ℤ] B) :
    ∃ U : (ι → ℤ) →ₗ[ℤ] (B →₀ ℤ),
      (∀ p, (∀ x, w (permute p x) = w x) → ∀ x, U (permute p x) = U x) ∧
      ∀ x, U x = 0 → w x = 0 := by
  let b := Pi.basisFun ℤ ι
  let U := b.constr ℤ (fun i => Finsupp.single (w (b i)) (1 : ℤ))
  have hb (i : ι) : U (b i) = Finsupp.single (w (b i)) (1 : ℤ) := b.constr_basis ..
  refine ⟨U, ?_, ?_⟩
  · intro p hp x
    have e : U ∘ₗ permute p = U := by
      apply b.ext
      intro i
      have hi : permute p (b i) = b (p i) := permute_basis p i
      rw [LinearMap.comp_apply, hi, hb, hb, ← hi, hp]
    exact LinearMap.congr_fun e x
  · intro x hx
    have e : Finsupp.linearCombination ℤ (id : B → B) ∘ₗ U = w := by
      apply b.ext
      intro i
      rw [LinearMap.comp_apply, hb, Finsupp.linearCombination_single, one_smul, id_eq]
    rw [← e, LinearMap.comp_apply, hx, map_zero]

private lemma perm_zero [Module.Finite ℤ P]
    (ρ : Representation ℤ Γ P) (hfin : ρ.ker.FiniteIndex)
    (act : Γ →* Equiv.Perm ι) (k : (ι → ℤ) →ₗ[ℤ] P)
    (hk : Function.Injective k) (he : ∀ g x, k (permute (act g) x) = ρ g (k x))
    (x : ι → ℤ) (hx : ev ρ (k x) = 0)
    {B : Type*} [AddCommGroup B] (w : (ι → ℤ) →ₗ[ℤ] B)
    (hw : ∀ g y, w (permute (act g) y) = w y) : w x = 0 := by
  classical
  let : Fintype (Γ ⧸ ρ.ker) := Subgroup.fintypeQuotientOfFiniteIndex
  let a := QuotientGroup.lift ρ.ker ρ le_rfl
  let N : P →ₗ[ℤ] P := ∑ q, a q
  have hn (g : Γ) : N ∘ₗ ρ g = N := by
    ext y
    change (∑ q, a q) (ρ g y) = (∑ q, a q) y
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    let t := (g : Γ ⧸ ρ.ker)
    change ∑ q, a q (a t y) = ∑ q, a q y
    simpa only [Equiv.coe_mulRight, map_mul, Module.End.mul_apply] using
      Equiv.sum_comp (Equiv.mulRight t) (fun q => a q y)
  obtain ⟨n, hn'⟩ := (Submodule.mem_torsion_iff _).mp ((ev_zero ρ _).mp hx)
  have hnx : N ((n.val : ℤ) • k x) = 0 := by
    have h : Coinvariants.mk ρ ((n.val : ℤ) • k x) = 0 := by
      rw [map_smul]
      exact hn'
    exact (congrArg (Coinvariants.lift ρ N hn) h).trans (map_zero _)
  let rep : (Γ ⧸ ρ.ker) → Γ := Quotient.out
  have ha (q : Γ ⧸ ρ.ker) : ρ (rep q) = a q := by
    have h : (↑(rep q) : Γ ⧸ ρ.ker) = q := Quotient.out_eq _
    exact congrArg a h
  have hz : ∑ q, permute (act (rep q)) x = 0 := by
    apply (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero n.property)).mp
    apply hk
    rw [map_zero, map_smul, map_sum]
    simp only [he, ha]
    simpa only [N, map_smul, LinearMap.sum_apply] using hnx
  obtain ⟨U, hu, hu'⟩ := free_lift w
  apply hu' x
  have h := congrArg U hz
  rw [map_sum, map_zero] at h
  simp only [fun q => hu (act (rep q)) (hw (rep q)) x, Finset.sum_const,
    Finset.card_univ] at h
  exact (smul_eq_zero_iff_right Fintype.card_ne_zero).mp h

end Permutation

section Relative

private abbrev D (ρ : Representation ℤ Γ P) := (Coinvariants.ker ρ).toAddSubgroup
private abbrev K (ρ : Representation ℤ Γ P) := (ev ρ).toAddMonoidHom.ker
private abbrev J (ρ : Representation ℤ Γ P) (r : P →ₗ[ℤ] Q) :=
  r.toAddMonoidHom.ker.map (ev ρ).toAddMonoidHom

private lemma D_le_K (ρ : Representation ℤ Γ P) : D ρ ≤ K ρ := by
  have h (g : Γ) : ev ρ ∘ₗ ρ g = ev ρ :=
    LinearMap.ext fun x => LinearMap.ext fun χ => χ.property g x
  intro x hx
  exact (congrArg (Coinvariants.lift ρ (ev ρ) h)
    ((Coinvariants.mk_eq_zero ρ).mpr hx)).trans (map_zero _)

private lemma D_map (ρ : Representation ℤ Γ P) (τ : Representation ℤ Γ Q)
    (r : P →ₗ[ℤ] Q) (hr : ∀ g x, r (ρ g x) = τ g (r x)) (hs : Function.Surjective r) :
    (D ρ).map r.toAddMonoidHom = D τ := by
  change ((Coinvariants.ker ρ).map r).toAddSubgroup = _
  unfold D Coinvariants.ker
  rw [Submodule.map_span]
  congr 2
  ext y
  constructor
  · rintro ⟨_, ⟨⟨g, x⟩, rfl⟩, rfl⟩
    exact ⟨(g, r x), (by simp only [map_sub, hr])⟩
  · rintro ⟨⟨g, y⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨ρ g x - x, ⟨(g, x), rfl⟩, by simp only [map_sub, hr]⟩

private lemma index_comap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) (S T : AddSubgroup B) :
    (S.comap f).relIndex (T.comap f) = S.relIndex T := by
  have him : (T.comap f).map f = T := by
    ext t
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · obtain ⟨a, rfl⟩ := hf t
      exact fun h => ⟨a, h, rfl⟩
  rw [AddSubgroup.relIndex_comap, him]

private lemma J_le (ρ : Representation ℤ Γ P) (τ : Representation ℤ Γ Q)
    (r : P →ₗ[ℤ] Q) (hr : ∀ g x, r (ρ g x) = τ g (r x)) :
    J ρ r ≤ (relativeLattice ρ τ r hr).toAddSubgroup := by
  rintro _ ⟨x, hx, rfl⟩
  change r x = 0 at hx
  change (characterPullback ρ τ r hr).dualMap (ev ρ x) = 0
  rw [ev_natural, hx, map_zero]

/-- The image of the Levi kernel has index the ratio of the two component counts
when its intersection with the evaluation kernel consists of coinvariant relations. -/
private lemma relative_index [Module.Finite ℤ P] [Module.Finite ℤ Q]
    (ρ : Representation ℤ Γ P) (τ : Representation ℤ Γ Q)
    (r : P →ₗ[ℤ] Q) (hr : ∀ g x, r (ρ g x) = τ g (r x)) (hs : Function.Surjective r)
    (hker : ∀ x, r x = 0 → ev ρ x = 0 → x ∈ D ρ) :
    (J ρ r).relIndex (relativeLattice ρ τ r hr).toAddSubgroup * Nat.card (Components ρ) =
      Nat.card (Components τ) := by
  let L := (relativeLattice ρ τ r hr).toAddSubgroup
  let R := r.toAddMonoidHom
  let E := (ev ρ).toAddMonoidHom
  let B := (D τ).comap R
  let A := (J ρ r).comap E
  let N := L.comap E
  have hb : B = R.ker ⊔ D ρ := by
    change (D τ).comap R = _
    rw [← D_map ρ τ r hr hs, AddSubgroup.comap_map_eq, sup_comm]
  have ha : A = B ⊔ K ρ := by
    change (R.ker.map E).comap E = _
    rw [AddSubgroup.comap_map_eq, hb, sup_assoc, sup_eq_right.mpr (D_le_K ρ)]
  have hn : N = (K τ).comap R := by
    ext x
    change (characterPullback ρ τ r hr).dualMap (ev ρ x) = 0 ↔ ev τ (r x) = 0
    rw [ev_natural]
  have hi : B ⊓ K ρ = D ρ := by
    rw [hb]
    refine le_antisymm ?_ (le_inf le_sup_right (D_le_K ρ))
    rintro x ⟨hx, hx'⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    have hy' : y ∈ K ρ := by
      simpa only [add_sub_cancel_right] using (K ρ).sub_mem hx' (D_le_K ρ hz)
    exact (D ρ).add_mem (hker y hy hy') hz
  have iba : B.relIndex A = Nat.card (Components ρ) := by
    rw [ha, AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right, hi]
    exact component_index ρ
  have ibn : B.relIndex N = Nat.card (Components τ) := by
    rw [hn, index_comap R hs (D τ) (K τ)]
    exact component_index τ
  have ian : A.relIndex N = (J ρ r).relIndex L := index_comap E (ev_surj ρ) _ _
  have hba : B ≤ A := ha.symm ▸ le_sup_left
  have han : A ≤ N := AddSubgroup.comap_mono (J_le ρ τ r hr)
  change (J ρ r).relIndex L * _ = _
  rw [← ian, ← iba, mul_comm, AddSubgroup.relIndex_mul_relIndex B A N hba han, ibn]

end Relative

private lemma kernel_lift [Module.Finite ℤ P]
    (ρ : Representation ℤ Γ P) (hfin : ρ.ker.FiniteIndex)
    {ι : Type w} [Fintype ι] (act : Γ →* Equiv.Perm ι) (k : (ι → ℤ) →ₗ[ℤ] P)
    (hk : Function.Injective k) (he : ∀ g x, k (permute (act g) x) = ρ g (k x))
    (σ : Representation ℤ Γ Q) (c : Q →ₗ[ℤ] P) (hc : ∀ g y, c (σ g y) = ρ g (c y))
    (hi : Function.Injective c) (hr : LinearMap.range k ≤ LinearMap.range c)
    (y : Q) (hy : c y ∈ LinearMap.range k) (hy' : ev ρ (c y) = 0) : y ∈ D σ := by
  let k' := k.codRestrict (LinearMap.range c) (fun x => hr (LinearMap.mem_range_self k x))
  let b := (LinearEquiv.ofInjective c hi).symm.toLinearMap ∘ₗ k'
  have hb (x) : c (b x) = k x := LinearEquiv.ofInjective_symm_apply c (h := hi) (k' x)
  have hb' (g : Γ) (x) : b (permute (act g) x) = σ g (b x) := by
    apply hi
    rw [hb, he, hc, hb]
  obtain ⟨x, h⟩ := hy
  have hyb : b x = y := hi ((hb x).trans h)
  apply (Coinvariants.mk_eq_zero σ).mp
  rw [← hyb]
  apply perm_zero ρ hfin act k hk he x (h.symm ▸ hy') (Coinvariants.mk σ ∘ₗ b)
  intro g z
  change Coinvariants.mk σ (b (permute (act g) z)) = Coinvariants.mk σ (b z)
  rw [hb', Coinvariants.mk_self_apply]

private lemma extend_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.IsTorsionFree ℤ A] (f : A →+ B) (S L : AddSubgroup A)
    (hi : S.relIndex L ≠ 0) (h : ∀ x ∈ S, f x = 0 → x = 0) :
    Set.InjOn f L := by
  intro x hx y hy he
  have hxy := L.sub_mem hx hy
  obtain ⟨n, hn, _, hmem⟩ := AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero hi hxy
  have e : n • (x - y) = 0 := h _ hmem.1 (by rw [map_nsmul, map_sub, he, sub_self, smul_zero])
  rw [← natCast_zsmul (x - y) n] at e
  exact sub_eq_zero.mp ((smul_eq_zero_iff_right (Int.natCast_ne_zero.mpr hn.ne')).mp e)

private lemma image_index {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (S L : AddSubgroup A) (hl : S ≤ L) (hi : Set.InjOn f L) :
    (S.map f).relIndex (L.map f) = S.relIndex L := by
  have he : (S.map f).comap f ⊓ L = S := by
    refine le_antisymm ?_ (le_inf (AddSubgroup.le_comap_map _ _) hl)
    rintro x ⟨⟨y, hy, e⟩, hx⟩
    exact hi (hl hy) hx e ▸ hy
  rw [← AddSubgroup.relIndex_comap, ← AddSubgroup.inf_relIndex_right, he]

private lemma components_pos [Module.Finite ℤ P] (ρ : Representation ℤ Γ P) :
    0 < Nat.card (Components ρ) := by
  have := (componentDuality ρ).2.1
  exact Nat.card_pos

end CoveringIndex

open CoveringIndex Langlands.Endoscopy.LocalDuality Representation

/-- The comparison of relative integral lattices in the covering square. -/
theorem coveringLeviIndex.{u, v, w} : CoveringLeviIndexStatement.{u, v, w} := by
  intro Γ _ PG PM QG QM _ _ _ _ _ _ _ _ ρG ρM σG σM hfin r hr s hs
    cG hcG cM hcM ι _ act k hr' hs' hi hsq hker hk hk' he
  let c := (characterPullback σM ρM cM hcM).dualMap
  let L := (relativeLattice ρM ρG r hr).toAddSubgroup
  let Lb := (relativeLattice σM σG s hs).toAddSubgroup
  let f := c.toAddMonoidHom
  have hle : Lb.map f ≤ L := by
    rintro _ ⟨y, hy, rfl⟩
    change (characterPullback σM σG s hs).dualMap y = 0 at hy
    change (characterPullback ρM ρG r hr).dualMap (c y) = 0
    apply LinearMap.ext
    intro χ
    have e : characterPullback σM ρM cM hcM (characterPullback ρM ρG r hr χ) =
        characterPullback σM σG s hs (characterPullback σG ρG cG hcG χ) := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      exact congrArg χ.val (LinearMap.congr_fun hsq x)
    change y (characterPullback σM ρM cM hcM (characterPullback ρM ρG r hr χ)) = 0
    rw [e]
    exact LinearMap.congr_fun hy (characterPullback σG ρG cG hcG χ)
  have ht : (J ρM r).relIndex L * Nat.card (Components ρM) = Nat.card (Components ρG) := by
    apply relative_index ρM ρG r hr hr'
    intro x hx hx'
    obtain ⟨z, rfl⟩ : x ∈ LinearMap.range k := hk'.symm ▸ (show x ∈ LinearMap.ker r from hx)
    apply (Coinvariants.mk_eq_zero ρM).mp
    apply perm_zero ρM hfin act k hk he z hx' (Coinvariants.mk ρM ∘ₗ k)
    intro g a
    change Coinvariants.mk ρM (k (permute (act g) a)) = Coinvariants.mk ρM (k a)
    rw [show k (permute (act g) a) = ρM g (k a) from he g a,
      Coinvariants.mk_self_apply]
  have hcommon (y) (hy : s y = 0) (h : ev ρM (cM y) = 0) : y ∈ D σM := by
    apply kernel_lift ρM hfin act k hk he σM cM hcM hi _ y _ h
    · rw [hk', ← hker]
      exact LinearMap.map_le_range
    · rw [hk', ← hker]
      exact ⟨y, hy, rfl⟩
  have hb : (J σM s).relIndex Lb * Nat.card (Components σM) = Nat.card (Components σG) := by
    apply relative_index σM σG s hs hs'
    intro y hy h
    apply hcommon y hy
    rw [← ev_natural σM ρM cM hcM, h, map_zero]
  have hJ : (J σM s).map f = J ρM r := by
    ext a
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨cM y, ?_, rfl⟩
      change cM y ∈ LinearMap.ker r
      rw [← hker]
      exact ⟨y, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      change x ∈ LinearMap.ker r at hx
      rw [← hker] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨ev σM y, ⟨y, hy, rfl⟩, rfl⟩
  have hne : (J σM s).relIndex Lb ≠ 0 := by
    intro h
    rw [h, zero_mul] at hb
    exact (components_pos σG).ne' hb.symm
  have hinj : Set.InjOn f Lb := by
    apply extend_injective f (J σM s) Lb hne
    rintro _ ⟨y, hy, rfl⟩ h
    exact D_le_K σM (hcommon y hy h)
  refine ⟨hle, hinj, ?_⟩
  change (Lb.map f).relIndex L * _ * _ = _
  have hsub : J σM s ≤ Lb := J_le σM σG s hs
  have htower : (J σM s).relIndex Lb * (Lb.map f).relIndex L = (J ρM r).relIndex L := by
    rw [← image_index f _ _ hsub hinj, AddSubgroup.relIndex_mul_relIndex _ _ _
      (AddSubgroup.map_mono hsub) hle, hJ]
  rw [← hb, ← ht, ← htower]
  ac_rfl

end Langlands.Stabilization.Descent
