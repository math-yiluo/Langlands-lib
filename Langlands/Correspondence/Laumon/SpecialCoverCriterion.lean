import Langlands.Correspondence.Laumon.TameExtendOverOrigin
import Langlands.GroupTheory.UniqueSylowElements

/-!
# A criterion for special covers

A finite étale cover `E` of `𝔾_m` over a finite field `k` of characteristic `p` is special
relative to an end `e` (Katz 1986, (1.3.1), p. 74) when it is tame at `e.opposite` and its
geometric monodromy group has a unique Sylow `p`-subgroup. This module proves the second
condition for the covers `E` that have `p`-power monodromy above a cover `P` tame at `0` and at
`∞`: every automorphism of the fibre functor acting trivially on the fibre of `P` has a `p`-power
power acting trivially on the fibre of `E`
(`subsingleton_sylow_gmGeometricMonodromyGroup_of_tame_level`, `specialCover_of_tame_level`).
The hypothesis used on the tame fundamental group is the last clause of
`TamePuncturedLineEquivalenceStatement`: every geometric element is, modulo the kernel of the
tame covers, the local monodromy of an element of the inertia group.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory Langlands.CategoryTheory.Galois

namespace Langlands.GroupTheory

/-- **A criterion for a unique Sylow subgroup.** Let `p` be a prime, `N` a
`p`-subgroup of a group `G` and `M` an integer not divisible by `p` such that `x ^ M ∈ N` for
every `x : G`. Then `G` has a unique Sylow `p`-subgroup: every Sylow `p`-subgroup is contained in
`N`. -/
theorem subsingleton_sylow_of_fixed_pow_mem {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (N : Subgroup G) (hN : IsPGroup p N) {M : ℕ} (hM : ¬ p ∣ M) (h : ∀ x : G, x ^ M ∈ N) :
    Subsingleton (Sylow p G) := by
  have key : ∀ Q : Sylow p G, (Q : Subgroup G) ≤ N := by
    intro Q x hx
    obtain ⟨a, ha⟩ := Q.2 ⟨x, hx⟩
    have hxa : x ^ p ^ a = 1 := congrArg Subtype.val ha
    exact mem_of_pow_mem_of_coprime N
      (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).mpr hM))
      (hxa ▸ N.one_mem) (h x)
  exact ⟨fun Q Q' => sylow_eq_of_le_isPGroup hN (key Q) (key Q')⟩

/-- **Images with a unique Sylow subgroup.** Let `t : G →* H` be a homomorphism of groups, `A`
and `K` subgroups of `G`, `p` a prime and `M` an integer not divisible by `p`. If every element
of `K` has a `p`-power power in the kernel of `t` and `g ^ M ∈ K` for every `g ∈ A`, then the
image of `A` under `t` has a unique Sylow `p`-subgroup. -/
theorem subsingleton_sylow_map_of_fixed_pow_mem {G H : Type*} [Group G] [Group H] {p : ℕ}
    (hp : p.Prime) (t : G →* H) (A K : Subgroup G) {M : ℕ} (hM : ¬ p ∣ M)
    (hK : ∀ g ∈ K, ∃ m : ℕ, g ^ p ^ m ∈ t.ker) (hA : ∀ g ∈ A, g ^ M ∈ K) :
    Subsingleton (Sylow p (A.map t)) := by
  refine subsingleton_sylow_of_fixed_pow_mem hp (((A ⊓ K).map t).subgroupOf (A.map t)) ?_ hM ?_
  · rintro ⟨x, hx⟩
    obtain ⟨g, ⟨-, hgK⟩, hgx⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hx)
    obtain ⟨m, hm⟩ := hK g hgK
    refine ⟨m, Subtype.ext (Subtype.ext ?_)⟩
    change (x : H) ^ p ^ m = 1
    rw [← hgx, ← map_pow]
    exact hm
  · rintro ⟨x, hx⟩
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hx
    refine Subgroup.mem_subgroupOf.mpr ?_
    change t g ^ M ∈ _
    rw [← map_pow]
    exact Subgroup.mem_map_of_mem _ ⟨Subgroup.pow_mem _ hg M, hA g hg⟩

end Langlands.GroupTheory

namespace Langlands.Henniart.Laumon

open Scheme.FiniteEtale Langlands.GroupTheory

variable (k : Type u) [Field k] [Finite k] (e : FourierEnd)

/-- **A unique Sylow subgroup above a tame level.** Let `k` be a finite field of characteristic
`p` and `e` an end, and suppose that every element of the geometric fundamental group of `𝔾_m`
at `gmEndPoint k e` is, modulo the automorphisms acting trivially on the covers tame at `0` and
at `∞`, the local monodromy of an element of the inertia group of the end field. Let `P` be a
cover tame at `0` and at `∞` and `E` a cover such that every automorphism of the fibre functor
acting trivially on the fibre of `P` has a `p`-power power acting trivially on the fibre of `E`.
Then the geometric monodromy group of `E` has a unique Sylow `p`-subgroup. -/
theorem subsingleton_sylow_gmGeometricMonodromyGroup_of_tame_level
    (hT4 : ∀ g ∈ gmGeometricSubgroup k (gmEndPoint k e),
      ∃ σ ∈ (endUnramifiedField k).fixingSubgroup,
        g⁻¹ * gmLocalMonodromy k e σ ∈ coverKernel (gmEndPoint k e)
          (fun E => IsTameCoverAt k .zero E ∧ IsTameCoverAt k .infinity E))
    (P : (gmOpen k : Scheme.{u}).FiniteEtale) (hP0 : IsTameCoverAt k .zero P)
    (hPi : IsTameCoverAt k .infinity P) (E : (gmOpen k : Scheme.{u}).FiniteEtale)
    (hE : ∀ g ∈ fiberKernel (fiber (gmEndPoint k e)) P, ∃ m : ℕ,
      g ^ ringChar k ^ m ∈ fiberKernel (fiber (gmEndPoint k e)) E) :
    Subsingleton (Sylow (ringChar k) (gmGeometricMonodromyGroup k (gmEndPoint k e) E)) := by
  have hpprime : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  have hPe : IsTameCoverAt k e P := ((isTameCoverAt_zero_and_infinity_iff k e P).mp ⟨hP0, hPi⟩).1
  have hS : IsOpen (((fiberKernel (fiber (gmEndPoint k e)) P).comap (gmLocalMonodromy k e) :
      Subgroup Gal(endGenericClosure k/endField k)) : Set Gal(endGenericClosure k/endField k)) :=
    (isOpen_fiberKernel (fiber (gmEndPoint k e)) P).preimage (gmLocalMonodromy_continuous k e)
  obtain ⟨M, -, hMp, hTI, -⟩ := exists_tame_exponent_of_endWildInertia_le k _ hS
    (fun σ hσ => (mem_fiberKernel_iff _).mpr fun x => hPe σ hσ x)
  -- the `M`-th power of a geometric element acts trivially on the fibre of `P`
  have hgM : ∀ g ∈ gmGeometricSubgroup k (gmEndPoint k e),
      g ^ M ∈ fiberKernel (fiber (gmEndPoint k e)) P := by
    intro g hg
    obtain ⟨σ, hσI, hσ⟩ := hT4 g hg
    have hν : g⁻¹ * gmLocalMonodromy k e σ ∈ fiberKernel (fiber (gmEndPoint k e)) P :=
      (mem_fiberKernel_iff _).mpr fun x => hσ P ⟨hP0, hPi⟩ x
    have hv : gmLocalMonodromy k e σ * (g⁻¹ * gmLocalMonodromy k e σ)⁻¹ *
        (gmLocalMonodromy k e σ)⁻¹ ∈ fiberKernel (fiber (gmEndPoint k e)) P :=
      (fiberKernel_normal _ P).conj_mem _ (inv_mem hν) _
    have hw : gmLocalMonodromy k e σ ^ M ∈ fiberKernel (fiber (gmEndPoint k e)) P := by
      rw [← map_pow]
      exact hTI σ hσI
    have := mul_pow_mem_of_pow_mem (fiberKernel (fiber (gmEndPoint k e)) P) hv hw
    rwa [show gmLocalMonodromy k e σ * (g⁻¹ * gmLocalMonodromy k e σ)⁻¹ *
      (gmLocalMonodromy k e σ)⁻¹ * gmLocalMonodromy k e σ = g by group] at this
  exact subsingleton_sylow_map_of_fixed_pow_mem hpprime
    (MulAction.toPermHom (Aut (fiber (gmEndPoint k e))) ((fiber (gmEndPoint k e)).obj E))
    (gmGeometricSubgroup k (gmEndPoint k e)) (fiberKernel (fiber (gmEndPoint k e)) P) hMp hE hgM

/-- **A criterion for special covers.** Let `k` be a finite field of characteristic `p` and `e`
an end, and suppose that every element of the geometric fundamental group of `𝔾_m` at
`gmEndPoint k e` is, modulo the automorphisms acting trivially on the covers tame at `0` and at
`∞`, the local monodromy of an element of the inertia group of the end field. Let `P` be a cover
tame at `0` and at `∞` and `E` a cover tame at `e.opposite` such that every automorphism of the
fibre functor acting trivially on the fibre of `P` has a `p`-power power acting trivially on the
fibre of `E`. Then `E` is a special cover relative to `e`. -/
theorem specialCover_of_tame_level
    (hT4 : ∀ g ∈ gmGeometricSubgroup k (gmEndPoint k e),
      ∃ σ ∈ (endUnramifiedField k).fixingSubgroup,
        g⁻¹ * gmLocalMonodromy k e σ ∈ coverKernel (gmEndPoint k e)
          (fun E => IsTameCoverAt k .zero E ∧ IsTameCoverAt k .infinity E))
    (P : (gmOpen k : Scheme.{u}).FiniteEtale) (hP0 : IsTameCoverAt k .zero P)
    (hPi : IsTameCoverAt k .infinity P) (E : (gmOpen k : Scheme.{u}).FiniteEtale)
    (hEt : IsTameCoverAt k e.opposite E)
    (hE : ∀ g ∈ fiberKernel (fiber (gmEndPoint k e)) P, ∃ m : ℕ,
      g ^ ringChar k ^ m ∈ fiberKernel (fiber (gmEndPoint k e)) E) :
    specialCover k e E :=
  ⟨hEt, subsingleton_sylow_gmGeometricMonodromyGroup_of_tame_level k e hT4 P hP0 hPi E hE⟩

end Langlands.Henniart.Laumon
