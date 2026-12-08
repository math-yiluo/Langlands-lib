import Langlands.Representation.Archimedean.CompactConstituentSpecialization
import Langlands.Representation.Archimedean.StandardQuotientFactorization

/-!
# Constituents in an exact sequence

An equivariant surjection allows constituents to be pulled back. A simple constituent
of a module occurs in the kernel or target of any equivariant map. These facts apply
to `(𝔤, K)`-modules by indexing the operators by the disjoint union of `K` and `𝔤`.
-/

set_option autoImplicit false

namespace Langlands.Archimedean.ConstituentCompression

section Operators

variable {ι M N J : Type*} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup J] [Module ℂ J]
  {A : ι → Module.End ℂ M} {B : ι → Module.End ℂ N} {H : ι → Module.End ℂ J}

/-- Pull back a stable subspace and its quotient map along a surjective intertwiner. -/
theorem IsOperatorConstituent.of_surjective (h : IsOperatorConstituent B H)
    (p : M →ₗ[ℂ] N) (hp : Function.Surjective p)
    (heq : ∀ i x, p (A i x) = B i (p x)) : IsOperatorConstituent A H := by
  obtain ⟨W, hW, q, hq, hqOp⟩ := h
  have hP (i : ι) (x : M) (hx : x ∈ W.comap p) : A i x ∈ W.comap p := by
    change p (A i x) ∈ W
    rw [heq]
    exact hW i (p x) hx
  let t : W.comap p →ₗ[ℂ] W := (p.comp (W.comap p).subtype).codRestrict W fun x => x.2
  refine ⟨W.comap p, hP, q.comp t, ?_, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := hq y
    obtain ⟨x, hx⟩ := hp z
    refine ⟨⟨x, show p x ∈ W from hx ▸ z.2⟩, ?_⟩
    exact congrArg q (Subtype.ext hx)
  · intro i x
    have ht : t ⟨A i x, hP i x x.2⟩ = ⟨B i (t x), hW i (t x) (t x).2⟩ :=
      Subtype.ext (heq i x)
    exact (congrArg q ht).trans (hqOp i (t x))

/-- A simple constituent occurs in the kernel or the target of an intertwiner. -/
theorem IsOperatorConstituent.ker_or_target (h : IsOperatorConstituent A H)
    (p : M →ₗ[ℂ] N) (hp : ∀ i x, p (A i x) = B i (p x))
    {U : Submodule ℂ M} (hker : LinearMap.ker p = U)
    (hU : ∀ i x, x ∈ U → A i x ∈ U)
    (hJ : ∀ S : Submodule ℂ J, (∀ i x, x ∈ S → H i x ∈ S) → S = ⊥ ∨ S = ⊤) :
    IsOperatorConstituent (fun i => (A i).restrict (hU i)) H ∨
      IsOperatorConstituent B H := by
  obtain ⟨W, hW, q, hq, hqOp⟩ := h
  let R := W.comap U.subtype
  have hR (i : ι) (x : U) (hx : x ∈ R) : (A i).restrict (hU i) x ∈ R :=
    hW i x hx
  let t : R →ₗ[ℂ] W := (U.subtype.comp R.subtype).codRestrict W fun x => x.2
  let r := q.comp t
  have hrOp (i : ι) (x : R) :
      r ⟨(A i).restrict (hU i) x, hR i x x.2⟩ = H i (r x) := hqOp i (t x)
  have hRange (i : ι) (x : J) (hx : x ∈ LinearMap.range r) :
      H i x ∈ LinearMap.range r := by
    obtain ⟨z, rfl⟩ := hx
    exact ⟨⟨_, hR i z z.2⟩, hrOp i z⟩
  rcases hJ _ hRange with hzero | htop
  · right
    let pW := p.comp W.subtype
    have hkerW : LinearMap.ker pW ≤ LinearMap.ker q := by
      intro x hx
      have hxU : (x : M) ∈ U := hker ▸ hx
      have hxR : (⟨x, hxU⟩ : U) ∈ R := x.2
      have hm : q x ∈ LinearMap.range r := ⟨⟨⟨x, hxU⟩, hxR⟩, rfl⟩
      rwa [hzero] at hm
    let Z := LinearMap.range pW
    have hZ (i : ι) (x : N) (hx : x ∈ Z) : B i x ∈ Z := by
      obtain ⟨z, rfl⟩ := hx
      exact ⟨⟨A i z, hW i z z.2⟩, hp i z⟩
    let qZ : Z →ₗ[ℂ] J :=
      ((LinearMap.ker pW).liftQ q hkerW).comp pW.quotKerEquivRange.symm.toLinearMap
    have hqZ (x : W) : qZ (pW.rangeRestrict x) = q x := by
      change (LinearMap.ker pW).liftQ q hkerW
        (pW.quotKerEquivRange.symm ⟨pW x, _⟩) = q x
      rw [LinearMap.quotKerEquivRange_symm_apply_image]
      rfl
    refine ⟨Z, hZ, qZ, ?_, ?_⟩
    · intro y
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨pW.rangeRestrict x, hqZ x⟩
    · intro i z
      obtain ⟨x, rfl⟩ := pW.surjective_rangeRestrict z
      have e : (⟨B i (pW.rangeRestrict x), hZ i _ (pW.rangeRestrict x).2⟩ : Z) =
          pW.rangeRestrict ⟨A i x, hW i x x.2⟩ :=
        Subtype.ext (hp i x).symm
      rw [e, hqZ, hqOp, hqZ]
  · exact Or.inl ⟨R, hR, r, LinearMap.range_eq_top.mp htop, hrOp⟩

end Operators

section GKModules

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L M J : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup J] [Module ℂ J]
  {ρ : Representation ℂ K M} {π : L →ₗ⁅ℂ⁆ Module.End ℂ M}
  {σ : Representation ℂ K J} {τ : L →ₗ⁅ℂ⁆ Module.End ℂ J}

/-- The operator-family and `(𝔤, K)` subquotient formulations agree. -/
theorem isOperatorConstituent_iff_exists_isGKSubquotientMap :
    IsOperatorConstituent (Sum.elim (fun k => ρ k) π) (Sum.elim (fun k => σ k) τ) ↔
      ∃ (W : Submodule ℂ M) (hW : IsGKSubmodule ρ π W) (q : W →ₗ[ℂ] J),
        IsGKSubquotientMap σ τ hW q := by
  constructor
  · rintro ⟨W, hW, q, hq, hqOp⟩
    exact ⟨W, ⟨fun k => hW (.inl k), fun X => hW (.inr X)⟩, q,
      hq, fun k => hqOp (.inl k), fun X => hqOp (.inr X)⟩
  · rintro ⟨W, hW, q, hq, hqK, hqL⟩
    refine ⟨W, ?_, q, hq, ?_⟩
    · rintro (k | X)
      · exact hW.1 k
      · exact hW.2 X
    · rintro (k | X)
      · exact hqK k
      · exact hqL X

/-- The operator-family constituent relation for the compact and Lie actions. -/
abbrev IsGKConstituent (ρ : Representation ℂ K M) (π : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (σ : Representation ℂ K J) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ J) : Prop :=
  IsOperatorConstituent (Sum.elim (fun k => ρ k) π) (Sum.elim (fun k => σ k) τ)

variable {N : Type*} [AddCommGroup N] [Module ℂ N]
  {ρ' : Representation ℂ K N} {π' : L →ₗ⁅ℂ⁆ Module.End ℂ N}

/-- Constituents pull back along surjective `(𝔤, K)`-intertwiners. -/
theorem IsGKConstituent.of_surjective (h : IsGKConstituent ρ' π' σ τ) (p : M →ₗ[ℂ] N)
    (hp : Function.Surjective p) (hK : ∀ k x, p (ρ k x) = ρ' k (p x))
    (hL : ∀ X x, p (π X x) = π' X (p x)) : IsGKConstituent ρ π σ τ := by
  apply IsOperatorConstituent.of_surjective h p hp
  rintro (k | X)
  · exact hK k
  · exact hL X

/-- The inverse of a bijective intertwiner commutes with the actions. -/
theorem linearEquiv_symm_map_ops {ι : Type*} {A : ι → Module.End ℂ M}
    {B : ι → Module.End ℂ N} (p : M ≃ₗ[ℂ] N)
    (h : ∀ i x, p (A i x) = B i (p x)) (i : ι) (y : N) :
    p.symm (B i y) = A i (p.symm y) := by
  obtain ⟨x, rfl⟩ := p.surjective y
  rw [← h, p.symm_apply_apply, p.symm_apply_apply]

/-- Constituents are preserved by bijective compact and Lie intertwiners. -/
theorem IsGKConstituent.of_bijective (h : IsGKConstituent ρ π σ τ) (p : M →ₗ[ℂ] N)
    (hp : Function.Bijective p) (hK : ∀ k x, p (ρ k x) = ρ' k (p x))
    (hL : ∀ X x, p (π X x) = π' X (p x)) : IsGKConstituent ρ' π' σ τ := by
  let e := LinearEquiv.ofBijective p hp
  exact h.of_surjective e.symm.toLinearMap e.symm.surjective
    (linearEquiv_symm_map_ops (B := fun k => ρ' k) e hK)
    (linearEquiv_symm_map_ops (B := fun X => π' X) e hL)

/-- A surjective compact and Lie intertwiner realizes its target as a constituent. -/
theorem isGKConstituent_of_surjective (p : M →ₗ[ℂ] J) (hp : Function.Surjective p)
    (hK : ∀ k x, p (ρ k x) = σ k (p x)) (hL : ∀ X x, p (π X x) = τ X (p x)) :
    IsGKConstituent ρ π σ τ := by
  refine isOperatorConstituent_iff_exists_isGKSubquotientMap.mpr
    ⟨⊤, ⟨fun _ _ _ => Submodule.mem_top, fun _ _ _ => Submodule.mem_top⟩,
      p.comp (⊤ : Submodule ℂ M).subtype, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hp y
    exact ⟨⟨x, Submodule.mem_top⟩, rfl⟩
  · intro k x
    exact hK k x
  · intro X x
    exact hL X x

/-- An irreducible constituent of an irreducible module is isomorphic to that module. -/
theorem IsGKConstituent.exists_linearEquiv (h : IsGKConstituent ρ π σ τ)
    (hM : IsIrreducibleGKModule ρ π) [Nontrivial J] :
    ∃ e : M ≃ₗ[ℂ] J, (∀ k x, e (ρ k x) = σ k (e x)) ∧
      ∀ X x, e (π X x) = τ X (e x) := by
  obtain ⟨W, hW, p, hp, hpK, hpL⟩ := isOperatorConstituent_iff_exists_isGKSubquotientMap.mp h
  have htop : W = ⊤ := by
    rcases hM.2 W hW.1 hW.2 with he | he
    · obtain ⟨y, hy⟩ := exists_ne (0 : J)
      obtain ⟨x, rfl⟩ := hp y
      have hxmem : x.val ∈ (⊥ : Submodule ℂ M) := by
        rw [← he]
        exact x.prop
      have hx : x = 0 := Subtype.ext ((Submodule.mem_bot (R := ℂ)).mp hxmem)
      exact (hy (by rw [hx, map_zero])).elim
    · exact he
  let q := p.comp (LinearMap.id.codRestrict W fun x => htop.symm ▸ Submodule.mem_top)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ := hp y
    exact ⟨x.val, rfl⟩
  have hK (k : K) (x : M) : q (ρ k x) = σ k (q x) := hpK k ⟨x, htop.symm ▸ Submodule.mem_top⟩
  have hL (X : L) (x : M) : q (π X x) = τ X (q x) := hpL X ⟨x, htop.symm ▸ Submodule.mem_top⟩
  have hinj : Function.Injective q := by
    apply LinearMap.ker_eq_bot.mp
    rcases hM.2 (LinearMap.ker q)
      (fun k x hx => by rw [LinearMap.mem_ker, hK, LinearMap.mem_ker.mp hx, map_zero])
      (fun X x hx => by rw [LinearMap.mem_ker, hL, LinearMap.mem_ker.mp hx, map_zero]) with he | he
    · exact he
    · obtain ⟨y, hy⟩ := exists_ne (0 : J)
      obtain ⟨x, rfl⟩ := hq y
      exact (hy (LinearMap.mem_ker.mp (he.symm ▸ Submodule.mem_top))).elim
  exact ⟨LinearEquiv.ofBijective q ⟨hinj, hq⟩, hK, hL⟩

end GKModules

end Langlands.Archimedean.ConstituentCompression
