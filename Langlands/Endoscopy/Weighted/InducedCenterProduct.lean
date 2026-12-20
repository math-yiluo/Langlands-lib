import Langlands.Endoscopy.Weighted.RootSplitting
import Langlands.Endoscopy.Weighted.CorootImages
import Langlands.Endoscopy.Weighted.PlacedFixedCenterProof

/-! # Products of induced fixed centres via an adapted coroot basis -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection Multiplicative

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S R M : Set D.I} {J : Type} {τ : Γ →* Equiv.Perm J} {U : Set J}

namespace AdaptedCoroots

private theorem roots (n : ℕ) (hn : n ≠ 0) :
    ∃ r : ℂˣ → ℂˣ, r 1 = 1 ∧ ∀ z, r z ^ n = z := by
  classical
  have h (z : ℂˣ) : ∃ w : ℂˣ, (z = 1 → w = 1) ∧ w ^ n = z := by
    by_cases hz : z = 1
    · exact ⟨1, fun _ => rfl, by rw [one_pow, hz]⟩
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (Nat.pos_of_ne_zero hn)
    have hx0 : x ≠ 0 := fun e => z.ne_zero (by simpa only [e, zero_pow hn] using hx.symm)
    exact ⟨Units.mk0 x hx0, fun h => (hz h).elim, Units.ext hx⟩
  choose r he hp using h
  exact ⟨r, he _ rfl, hp⟩

variable (c : AdaptedCoroots D ρ S R τ U)

private theorem extend (a : J → ℂˣ) : ∃ t : DualTorus D, ∀ j, t (ofAdd (c.vec j)) = a j := by
  let : DivisibleBy (Additive ℂˣ) ℕ := Langlands.Topology.complexUnitsDivisibleByNat
  let : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property
    (Finsupp.linearCombination ℤ c.vec) c.independent
    (Finsupp.linearCombination ℤ fun j => Additive.ofMul (a j))
  refine ⟨f.toAddMonoidHom.toMultiplicativeLeft, fun j => ?_⟩
  have h := LinearMap.congr_fun hf (Finsupp.single j 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul] at h
  exact congrArg Additive.toMul h

private theorem base_iff (t : DualTorus D) :
    (∀ i ∈ S, t (ofAdd (D.datum.coroot i)) = 1) ↔ ∀ j ∈ U, t (ofAdd (c.vec j)) = 1 := by
  have h := congrArg (fun W : Submodule ℤ D.Y => t ∈ latticeAnnihilator W.toAddSubgroup) c.base
  simpa only [mem_latticeAnnihilator_span, Set.forall_mem_image] using (Iff.of_eq h.symm)

variable [Finite Γ]

include c in
/-- Every fixed Levi character has an nth root modulo the fixed ambient centre. -/
theorem root_mod (n : ℕ) (hn : n ≠ 0) (t : DualTorus D)
    (ht : t ∈ (originalSystem D ρ).center S) :
    ∃ u ∈ (originalSystem D ρ).center S, t / u ^ n ∈ (originalSystem D ρ).center R := by
  let := Fintype.ofFinite Γ
  obtain ⟨r, hr, hp⟩ := roots (Fintype.card Γ * n) (mul_ne_zero Fintype.card_ne_zero hn)
  obtain ⟨v, hv⟩ := c.extend (fun j => r (t (ofAdd (c.vec j))))
  let u := ∏ g, dualAction D (ρ g) v
  have hu (g : Γ) : dualAction D (ρ g) u = u := by
    unfold u
    rw [map_prod]
    simp only [← MulAut.mul_apply, ← map_mul]
    exact Equiv.prod_comp (Equiv.mulLeft g) (fun h => dualAction D (ρ h) v)
  have huj (j : J) : u (ofAdd (c.vec j)) = r (t (ofAdd (c.vec j))) ^ Fintype.card Γ := by
    have h (g : Γ) : dualAction D (ρ g) v (ofAdd (c.vec j)) = r (t (ofAdd (c.vec j))) := by
      have he : (ρ g).coweightEquiv (c.vec j) = c.vec ((τ g).symm j) := by
        apply (ρ g).coweightEquiv.symm.injective
        rw [LinearEquiv.symm_apply_apply, c.equivariant, Equiv.apply_symm_apply]
      have ht' := DFunLike.congr_fun (ht.1 g) (ofAdd (c.vec j))
      rw [dualAction_apply, he] at ht' ⊢
      rw [hv, ht']
    let p : DualTorus D →* ℂˣ := ⟨⟨fun x => x (ofAdd (c.vec j)), rfl⟩, fun _ _ => rfl⟩
    change p (∏ g, dualAction D (ρ g) v) = _
    rw [map_prod]
    exact (Finset.prod_congr rfl (fun g _ => h g)).trans (by rw [Finset.prod_const, Finset.card_univ])
  refine ⟨u, ⟨hu, (c.base_iff u).mpr (fun j hj => ?_)⟩, ?_, ?_⟩
  · rw [huj, (c.base_iff t).mp ht.2 j hj, hr, one_pow]
  · exact (originalSystem D ρ).fixed.div_mem ht.1 ((originalSystem D ρ).fixed.pow_mem hu n)
  · have h : t / u ^ n ∈ latticeAnnihilator (Submodule.span ℤ (Set.range c.vec)).toAddSubgroup := by
      apply (mem_latticeAnnihilator_span _ _).mpr
      rintro _ ⟨j, rfl⟩
      rw [MonoidHom.div_apply, MonoidHom.pow_apply, huj, ← pow_mul, hp, div_self']
    rw [c.full, mem_latticeAnnihilator_span, Set.forall_mem_image] at h
    exact h

private theorem finite_coset {T : Type*} [CommGroup T] (Z A : Subgroup T) {x y : T}
    (hx : x / y ^ Z.relIndex A ∈ Z) (hy : y ∈ A) : x ∈ Z := by
  have hm := Z.mul_mem hx (Z.pow_relIndex_mem hy)
  rwa [div_mul_cancel] at hm

include c in
/-- A finite-index subgroup containing the ambient fixed centre exhausts the Levi centre. -/
theorem eq_of_finite (Z : Subgroup (DualTorus D)) (ha : (originalSystem D ρ).center R ≤ Z)
    (hl : Z ≤ (originalSystem D ρ).center S)
    (hf : Z.relIndex ((originalSystem D ρ).center S) ≠ 0) : Z = (originalSystem D ρ).center S := by
  refine le_antisymm hl (fun t ht => ?_)
  obtain ⟨u, hu, h⟩ := c.root_mod _ hf t ht
  exact finite_coset Z ((originalSystem D ρ).center S) (ha h) hu

end AdaptedCoroots

namespace RootInduction.Cuts
variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {E : RootInduction ρ σ S M} (C : E.Cuts ι)

/-- The smaller coroot lattice is generated by part of a permutation basis
of each admitted subsystem. -/
def Adapted : Prop := ∀ L R, C.Admits L R → ∃ (J : Type) (τ : Γ →* Equiv.Perm J) (U : Set J),
  Nonempty (AdaptedCoroots D ρ S R.val τ U)

variable [Finite Γ]

/-- The product of the two induced centres already contains the original
Levi centre and the ambient induced centre. Ellipticity suffices to conclude. -/
theorem induced_product (hc : C.Adapted) {L : ι} {R : Node S} (hr : C.Admits L R)
    (A B : ι) (h : C.Z A ⊔ C.Z B = (originalSystem D σ).center M) :
    (C.face A).Zcut R ⊔ (C.face B).Zcut R = (originalSystem D ρ).center S := by
  obtain ⟨J, τ, U, ⟨c⟩⟩ := hc L R hr
  refine c.eq_of_finite _ (((C.face A).center_le R).trans le_sup_left) ?_ ?_
  · exact sup_le ((originalSystem D ρ).parameters ((C.face A).cut R)).fixed_le
      ((originalSystem D ρ).parameters ((C.face B).cut R)).fixed_le
  · have hsub : (originalSystem D σ).center M ≤ (C.face A).Zcut R ⊔ (C.face B).Zcut R :=
      h ▸ sup_le_sup ((C.face A).le_cut R) ((C.face B).le_cut R)
    exact mt (Subgroup.relIndex_eq_zero_of_le_left hsub) E.elliptic

/-- Reduce the centre conditions to original centres and adapted bases. -/
theorem centers_of_adapted {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {G : LeviSpaces ι V} (hc : C.Adapted)
    (hp : ∀ L A B, G.d L A B ≠ 0 → C.Z A ⊔ C.Z B = (originalSystem D σ).center M)
    (hf : ∀ L A B, G.d L A B ≠ 0 → (C.Z L).relIndex (C.Z A ⊓ C.Z B) ≠ 0) : C.Centers G :=
  ⟨hp, hf, fun L _ hr A B hd _ _ => C.induced_product hc hr A B (hp L A B hd)⟩

end RootInduction.Cuts
end Langlands.Endoscopy.Weighted
