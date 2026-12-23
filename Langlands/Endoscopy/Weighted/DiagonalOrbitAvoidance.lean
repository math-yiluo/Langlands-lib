import Langlands.Endoscopy.Weighted.DiagonalAvoidance

/-! # Avoidance at all translates of a branch -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Ngo InvariantCoordinates MvPolynomial

set_option maxHeartbeats 1100000

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {n : ℕ} {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {D : RootDatum ι U V}
  [Module.Free ℤ U] [Module.Finite ℤ U] (T : ToralGenerators k D)

local notation "I" => Fin (Module.finrank ℤ U)

section Product
variable {Γ : Type*} [Group Γ] (δ : Γ →* D.Aut) [Fintype Γ]

/-- Product of all the translates of a polynomial on the invariant coordinates. -/
def orbitProduct (f : MvPolynomial (Fin (Module.finrank ℤ U)) k) :=
  ∏ g, action T δ g f

theorem orbitProduct_ne_zero {f : MvPolynomial I k} (hf : f ≠ 0) :
    orbitProduct T δ f ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun g _ hg => hf ?_
  have he := congrArg (action T δ g⁻¹) hg
  rw [map_zero] at he
  change (action T δ g⁻¹ * action T δ g) f = 0 at he
  rw [← map_mul, inv_mul_cancel, map_one] at he
  exact he

variable {T δ}

theorem orbitProduct_degree (h : LinearAction T δ) (f : MvPolynomial I k) :
    (orbitProduct T δ f).totalDegree ≤ Nat.card Γ * f.totalDegree := by
  have hb (g : Γ) : (action T δ g f).totalDegree ≤ f.totalDegree := by
    have he : action T δ g = aeval (fun i => action T δ g (X i)) := by ext i; simp
    rw [he]
    exact Langlands.CommutativeAlgebra.totalDegree_aeval_le _ (fun i => (h g i).totalDegree_le) f
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa [Nat.card_eq_fintype_card] using
    Finset.sum_le_sum (s := Finset.univ) (fun g _ => hb g)

end Product

variable {T} {δ : rootsOfUnity n K →* D.Aut}
local notation "G" => Gal(K/k) × rootsOfUnity n K

theorem aeval_carry (h : LinearAction T δ) (g : G) (v : I → K) (f : MvPolynomial I k) :
    aeval (carry T δ g v) f = g.1 (aeval v (action T δ g.2 f)) := by
  have he : aeval (carry T δ g v) = g.1.toAlgHom.comp ((aeval v).comp (action T δ g.2)) := by
    ext i
    simp only [aeval_X, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h.evaluate, map_sum, map_smul,
      carry]
  exact DFunLike.congr_fun he f

variable [Finite k] [Finite K] [NeZero n] {P : DiagonalPencil k K n} {s : Bool}

/-- Choose a compatible coefficient vector avoiding a base polynomial at all
branches in one orbit. -/
theorem FibrePoint.exists_orbit_ne_zero (o : P.FibrePoint s) (h : LinearAction T δ)
    {f : MvPolynomial I k} (hf : f ≠ 0) (hd : n * f.totalDegree < Nat.card k) :
    ∃ v : I → K, (∀ g : G, o.move g = o → carry T δ g v = v) ∧
      ∀ g : G, aeval (carry T δ g v) f ≠ 0 := by
  classical
  let := Fintype.ofFinite (rootsOfUnity n K)
  let q := orbitProduct T δ f
  have hq : q ≠ 0 := orbitProduct_ne_zero T δ hf
  have hs : MvPolynomial.map (algebraMap k K) q ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k K).injective)).mpr hq
  have hm : (MvPolynomial.map (algebraMap k K) q).totalDegree ≤ q.totalDegree :=
    Finset.sup_mono (support_map_subset _ _)
  have hqdeg : q.totalDegree ≤ n * f.totalDegree := by
    rw [← P.primitive.card_rootsOfUnity]
    exact orbitProduct_degree h f
  obtain ⟨v, hv, hv'⟩ := o.exists_fixed_ne_zero h hs ((hm.trans hqdeg).trans_lt hd)
  refine ⟨v, hv', fun g => ?_⟩
  rw [eval_map, ← aeval_def] at hv
  unfold q orbitProduct at hv
  rw [map_prod] at hv
  rw [aeval_carry h, map_ne_zero_iff _ g.1.injective]
  exact Finset.prod_ne_zero_iff.mp hv _ (Finset.mem_univ g.2)

/-- Choose compatible data so that at every split branch the chosen coefficient
vector avoids the hypersurface. -/
theorem exists_avoiding_jets (P : DiagonalPencil k K n) (s : Bool) (h : LinearAction T δ)
    {f : MvPolynomial I k} (hf : f ≠ 0) (hd : n * f.totalDegree < Nat.card k)
    {N : ℕ} (j : Fin N) :
    ∃ y, P.JetData s N T δ y ∧ ∀ o, aeval (fun i => y i j o) f ≠ 0 := by
  classical
  let := Fintype.ofFinite (P.FibrePoint s)
  suffices ∀ S : Finset (P.FibrePoint s),
      ∃ y, P.JetData s N T δ y ∧ ∀ o ∈ S, aeval (fun i => y i j o) f ≠ 0 by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, jetData_zero, by simp⟩
  | @insert o S _ ih =>
    obtain ⟨y, hy, ey⟩ := ih
    obtain ⟨v, hv, ev⟩ := o.exists_orbit_ne_zero h hf hd
    have hfit : Fits T δ o (fun _ : Fin N => v) := fun g hg _ => hv g hg
    obtain ⟨z, hz, ez, eout⟩ := hfit.replace h hy
    refine ⟨z, hz, fun r hr => ?_⟩
    by_cases hor : r ∈ o.orbit
    · obtain ⟨g, rfl⟩ := hor
      rw [hz.move, show (fun i => z i j o) = v from funext (fun i => ez i j)]
      exact ev g
    · have hne : r ≠ o := fun e => hor (e ▸ o.mem_orbit)
      rw [show (fun i => z i j r) = (fun i => y i j r) from funext (fun i => eout r hor i j)]
      exact ey r ((Finset.mem_insert.mp hr).resolve_left hne)

end Langlands.Endoscopy.Weighted.DiagonalPencil
