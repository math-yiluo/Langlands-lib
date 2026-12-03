import Langlands.Representation.Archimedean.RelativeCohomologyMaps

/-! # Restriction and split projections of relative cohomology -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K K' L L' : Type*} [Group K] [Group K'] [LieRing L] [LieRing L']
  [LieAlgebra ℂ L] [LieAlgebra ℂ L']

/-- Maps of the group and Lie algebra preserving the stabilizer subalgebra and the
adjoint actions. These are the data needed for pullback of relative cochains. -/
structure RelativePairHom (P : HarishChandraPair K L) (Q : HarishChandraPair K' L') where
  groupHom : K →* K'
  lieHom : L →ₗ⁅ℂ⁆ L'
  map_kAlgebra : ∀ X ∈ P.kAlgebra, lieHom X ∈ Q.kAlgebra
  map_ad : ∀ k X, lieHom (P.ad k X) = Q.ad (groupHom k) (lieHom X)

variable {P : HarishChandraPair K L} {Q : HarishChandraPair K' L'}
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ K M} {π : L →ₗ⁅ℂ⁆ Module.End ℂ M}
  {ρ' : Representation ℂ K' M} {π' : L' →ₗ⁅ℂ⁆ Module.End ℂ M}
  (f : P.RelativePairHom Q)
  (hρ : ∀ k, ρ k = ρ' (f.groupHom k))
  (hπ : ∀ X, π X = π' (f.lieHom X))

private def precomposeAlternating (q : ℕ) :
    (L' [⋀^Fin q]→ₗ[ℂ] M) →ₗ[ℂ] (L [⋀^Fin q]→ₗ[ℂ] M) where
  toFun z := z.compLinearMap f.lieHom.toLinearMap
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

include hρ hπ in
private theorem precompose_mem_cochains (q : ℕ) {z : L' [⋀^Fin q]→ₗ[ℂ] M}
    (hz : z ∈ Q.cochains ρ' π' q) :
    precomposeAlternating f q z ∈ P.cochains ρ π q := by
  refine ⟨⟨fun x j hj => hz.1.1 _ j (f.map_kAlgebra _ hj), ?_⟩, ?_⟩
  · intro Y hY x
    change π Y (z (fun j => f.lieHom (x j))) =
      ∑ j, z (fun k => f.lieHom (Function.update x j ⁅Y, x j⁆ k))
    rw [hπ, hz.1.2 _ (f.map_kAlgebra _ hY)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← f.lieHom.map_lie]
    exact congrArg z (Function.comp_update f.lieHom x j ⁅Y, x j⁆).symm
  · intro k x
    change z (fun j => f.lieHom (P.ad k (x j))) =
      ρ k (z (fun j => f.lieHom (x j)))
    simp only [f.map_ad, hρ]
    exact hz.2 (f.groupHom k) _

include hπ in
private theorem precompose_differential (q : ℕ) (z : L' [⋀^Fin q]→ₗ[ℂ] M)
    (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential π q (precomposeAlternating f q z) x =
      chevalleyEilenbergDifferential π' q z (fun j => f.lieHom (x j)) := by
  simp only [chevalleyEilenbergDifferential_apply, hπ, precomposeAlternating,
    LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.compLinearMap_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← f.lieHom.map_lie]
  exact congrArg (fun y => (-1 : ℤ) ^ (j : ℕ) • z y)
    (Function.comp_update f.lieHom (Fin.removeNth j x) k ⁅x k.castSucc, x j⁆)

include hρ hπ in
private def cocyclesPullback (q : ℕ) : Q.cocycles ρ' π' q →ₗ[ℂ] P.cocycles ρ π q :=
  ((precomposeAlternating (M := M) f q).comp (Q.cocycles ρ' π' q).subtype).codRestrict _ (by
    intro z
    refine ⟨precompose_mem_cochains f hρ hπ q z.2.1, ?_⟩
    change chevalleyEilenbergDifferential π q (precomposeAlternating f q z.1) = 0
    ext x
    rw [precompose_differential f hπ, LinearMap.mem_ker.mp z.2.2] <;> rfl)

private theorem cocyclesPullback_mem_coboundaries (q : ℕ) {z : Q.cocycles ρ' π' q}
    (hz : z ∈ Q.coboundaries ρ' π' q) :
    cocyclesPullback f hρ hπ q z ∈ P.coboundaries ρ π q := by
  cases q with
  | zero =>
    change z ∈ (⊥ : Submodule ℂ (Q.cocycles ρ' π' 0)) at hz
    change cocyclesPullback f hρ hπ 0 z ∈ (⊥ : Submodule ℂ (P.cocycles ρ π 0))
    rw [Submodule.mem_bot] at hz
    rw [hz, map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨w, hw, hdiff⟩ := hz
    refine ⟨precomposeAlternating f q w, precompose_mem_cochains f hρ hπ q hw, ?_⟩
    funext x
    rw [precompose_differential f hπ, congrFun hdiff (fun j => f.lieHom (x j))]
    rfl

/-- Pull back relative cohomology by precomposition with the Lie map on cochains. -/
def cohomologyPullback (q : ℕ) : Q.cohomology ρ' π' q →ₗ[ℂ] P.cohomology ρ π q :=
  (Q.coboundaries ρ' π' q).mapQ (P.coboundaries ρ π q) (cocyclesPullback f hρ hπ q)
    (fun _ hz => cocyclesPullback_mem_coboundaries f hρ hπ q hz)

private theorem relative_alternating_eq_of_sub_mem (q : ℕ) {z : L [⋀^Fin q]→ₗ[ℂ] M}
    (hz : z ∈ P.cochains ρ π q) (x y : Fin q → L)
    (h : ∀ j, x j - y j ∈ P.kAlgebra) : z x = z y := by
  have hr : ∀ s : Finset (Fin q), z (s.piecewise x y) = z y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.piecewise_insert, ← sub_add_cancel (x j) (y j), AlternatingMap.map_update_add]
      have hy : (s.piecewise x y) j = y j := Finset.piecewise_eq_of_notMem _ _ _ hj
      rw [hz.1.1 _ j (by rw [Function.update_self]; exact h j),
        zero_add, ← hy, Function.update_eq_self, ih]
  simpa using hr Finset.univ

variable (g : Q.RelativePairHom P)
  (hρ' : ∀ k, ρ' k = ρ (g.groupHom k))
  (hπ' : ∀ X, π' X = π (g.lieHom X))

/-- Restriction is an equivalence if the projection is a left inverse on the smaller Lie
algebra and the other composite changes arguments by elements of the stabilizer Lie algebra.
The coefficient actions must agree under both maps. -/
def cohomologyEquivOfSplitProjection
    (hLeft : ∀ X, f.lieHom (g.lieHom X) = X)
    (hRight : ∀ X, X - g.lieHom (f.lieHom X) ∈ P.kAlgebra)
    (q : ℕ) : P.cohomology ρ π q ≃ₗ[ℂ] Q.cohomology ρ' π' q := by
  refine LinearEquiv.ofLinear (cohomologyPullback g hρ' hπ' q)
    (cohomologyPullback f hρ hπ q) ?_ ?_
  · apply LinearMap.ext
    intro c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change (Q.coboundaries ρ' π' q).mkQ
      (cocyclesPullback g hρ' hπ' q (cocyclesPullback f hρ hπ q z)) =
      (Q.coboundaries ρ' π' q).mkQ z
    apply congrArg (Q.coboundaries ρ' π' q).mkQ
    apply Subtype.ext
    ext x
    change z.1 (fun j => f.lieHom (g.lieHom (x j))) = z.1 x
    simp only [hLeft]
  · apply LinearMap.ext
    intro c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change (P.coboundaries ρ π q).mkQ
      (cocyclesPullback f hρ hπ q (cocyclesPullback g hρ' hπ' q z)) =
      (P.coboundaries ρ π q).mkQ z
    apply congrArg (P.coboundaries ρ π q).mkQ
    apply Subtype.ext
    ext x
    change z.1 (fun j => g.lieHom (f.lieHom (x j))) = z.1 x
    exact (relative_alternating_eq_of_sub_mem q z.2.1 _ _ fun j => hRight (x j)).symm

end Langlands.Archimedean.HarishChandraPair
