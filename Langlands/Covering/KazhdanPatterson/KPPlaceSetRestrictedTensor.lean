import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods

/-!
# Restricted tensor products of genuine local functions on the adelic cover

For a restricted product cocycle `D` with local covers `Ẽ_i` and lifted levels `L_i`, and local
functions `F i : Ẽ_i → ℂ` that are genuine for one common character `χ` of the coefficient group
and equal to `1` on `L_i` for almost all `i`, the restricted tensor product
`f(coverMap x) = ∏ᶠ i, F i (x i)` is a well defined function on the adelic cover: two families with
the same image differ by a central family `(inl a_i)` with `∏ a_i = 1`, which multiplies the product
by `χ(∏ a_i) = 1`.
-/

namespace Langlands.KazhdanPatterson.RestrictedProductCocycleData

noncomputable section

open Filter Function Set Topology
open NormalizedTwoCocycle.Extension (inl)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData K A)

/-- Local functions `F i` on the local covers that are genuine for the common character `χ` of the
coefficient group, `F i (inl a * g) = χ(a) F i g`, and equal to `1` on the lifted level at almost
all places. -/
structure IsGenuineLocalFactors (χ : A →* ℂˣ) (F : ∀ i, (D.localCocycle i).Extension → ℂ) :
    Prop where
  genuine : ∀ i a g, F i (inl (D.localCocycle i) a * g) = (χ a : ℂ) * F i g
  eventually_eq_one : ∀ᶠ i in cofinite, ∀ k ∈ D.liftedLevel i, F i k = 1

variable {D} {χ : A →* ℂˣ} {F : ∀ i, (D.localCocycle i).Extension → ℂ}

theorem IsGenuineLocalFactors.hasFiniteMulSupport (hF : D.IsGenuineLocalFactors χ F)
    (x : D.RestrictedLocalCovers) : HasFiniteMulSupport fun i => F i (x i) := by
  apply eventually_cofinite.mp
  filter_upwards [x.eventually, hF.eventually_eq_one] with i hx h1
  exact h1 _ hx

private theorem hasFiniteMulSupport_left (x : D.RestrictedLocalCovers) :
    HasFiniteMulSupport fun i => (x i).left := by
  apply eventually_cofinite.mp
  filter_upwards [x.eventually] with i hx
  exact ((D.mem_liftedLevel_iff i _).mp hx).1

/-- The product of the local factors along a family only depends on its image in the adelic
cover. -/
theorem IsGenuineLocalFactors.finprod_eq_of_coverMap_eq (hF : D.IsGenuineLocalFactors χ F)
    {x y : D.RestrictedLocalCovers} (h : D.coverMap x = D.coverMap y) :
    ∏ᶠ i, F i (x i) = ∏ᶠ i, F i (y i) := by
  set z := y⁻¹ * x with hz
  have hzker : z ∈ D.coverMap.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  obtain ⟨hzright, hzprod⟩ := (D.mem_ker_coverMap_iff z).mp hzker
  have hxz : ∀ i, x i = inl (D.localCocycle i) (z i).left * y i := by
    intro i
    have hzi : z i = inl (D.localCocycle i) (z i).left :=
      NormalizedTwoCocycle.Extension.ext rfl (hzright i)
    have hx : x i = y i * z i := by
      change x i = y i * (y⁻¹ * x) i
      rw [RestrictedProduct.mul_apply, RestrictedProduct.inv_apply, mul_inv_cancel_left]
    rw [hx, hzi, NormalizedTwoCocycle.Extension.inl_left]
    exact Subgroup.mem_center_iff.mp ((D.localCocycle i).inl_mem_center _) (y i)
  have hχ : HasFiniteMulSupport fun i => ((χ (z i).left : ℂˣ) : ℂ) :=
    (hasFiniteMulSupport_left z).fun_comp (g := fun a => ((χ a : ℂˣ) : ℂ)) (by simp)
  calc ∏ᶠ i, F i (x i) = ∏ᶠ i, ((χ (z i).left : ℂˣ) : ℂ) * F i (y i) :=
        finprod_congr fun i => by rw [hxz i, hF.genuine]
    _ = (∏ᶠ i, ((χ (z i).left : ℂˣ) : ℂ)) * ∏ᶠ i, F i (y i) :=
        finprod_mul_distrib hχ (hF.hasFiniteMulSupport y)
    _ = ∏ᶠ i, F i (y i) := by
        have hm := MonoidHom.map_finprod ((Units.coeHom ℂ).comp χ) (hasFiniteMulSupport_left z)
        simp only [MonoidHom.comp_apply, Units.coeHom_apply] at hm
        rw [← hm, hzprod, map_one, Units.val_one, one_mul]

variable [Nonempty ι]

variable (D F) in
/-- The restricted tensor product of local functions: its value at `g` is the product of the local
values along a family mapping to `g` (well defined for genuine local factors by
`IsGenuineLocalFactors.finprod_eq_of_coverMap_eq`). -/
def restrictedTensor (g : D.cocycle.Extension) : ℂ :=
  ∏ᶠ i, F i ((D.coverMap_surjective g).choose i)

theorem IsGenuineLocalFactors.restrictedTensor_coverMap (hF : D.IsGenuineLocalFactors χ F)
    (x : D.RestrictedLocalCovers) :
    D.restrictedTensor F (D.coverMap x) = ∏ᶠ i, F i (x i) :=
  hF.finprod_eq_of_coverMap_eq (D.coverMap_surjective (D.coverMap x)).choose_spec

/-- Right translation by the image of a family that, at every place, lies in a set under which the
local factor is right invariant. -/
theorem IsGenuineLocalFactors.restrictedTensor_mul_coverMap (hF : D.IsGenuineLocalFactors χ F)
    {M : ∀ i, Set (D.localCocycle i).Extension} (hM : ∀ i, ∀ g, ∀ k ∈ M i, F i (g * k) = F i g)
    {x : D.RestrictedLocalCovers} (hx : ∀ i, x i ∈ M i) (g : D.cocycle.Extension) :
    D.restrictedTensor F (g * D.coverMap x) = D.restrictedTensor F g := by
  obtain ⟨y, rfl⟩ := D.coverMap_surjective g
  rw [← map_mul, hF.restrictedTensor_coverMap, hF.restrictedTensor_coverMap]
  exact finprod_congr fun i => hM i (y i) (x i) (hx i)

/-- Left translation by the image of a family that, at every place, lies in a set on which the
local factor transforms by a local character `λ i` (trivial at almost all places). -/
theorem IsGenuineLocalFactors.restrictedTensor_coverMap_mul (hF : D.IsGenuineLocalFactors χ F)
    {M : ∀ i, Set (D.localCocycle i).Extension} {lam : ∀ i, (D.localCocycle i).Extension → ℂ}
    (hM : ∀ i, ∀ g, ∀ k ∈ M i, F i (k * g) = lam i k * F i g)
    {x : D.RestrictedLocalCovers} (hx : ∀ i, x i ∈ M i)
    (hlam : HasFiniteMulSupport fun i => lam i (x i)) (g : D.cocycle.Extension) :
    D.restrictedTensor F (D.coverMap x * g) =
      (∏ᶠ i, lam i (x i)) * D.restrictedTensor F g := by
  obtain ⟨y, rfl⟩ := D.coverMap_surjective g
  rw [← map_mul, hF.restrictedTensor_coverMap, hF.restrictedTensor_coverMap,
    ← finprod_mul_distrib hlam (hF.hasFiniteMulSupport y)]
  exact finprod_congr fun i => hM i (y i) (x i) (hx i)

/-- The restricted tensor product is genuine for `χ`. -/
theorem IsGenuineLocalFactors.restrictedTensor_inl_mul (hF : D.IsGenuineLocalFactors χ F)
    (a : A) (g : D.cocycle.Extension) :
    D.restrictedTensor F (inl D.cocycle a * g) = (χ a : ℂ) * D.restrictedTensor F g := by
  obtain ⟨x, hx⟩ := D.coverMap_surjective (inl D.cocycle a)
  have hxc : ∀ i, x i ∈ Set.range (inl (D.localCocycle i)) := by
    intro i
    refine ⟨(x i).left, NormalizedTwoCocycle.Extension.ext rfl ?_⟩
    have := congrArg (fun y : D.cocycle.Extension => y.right i) hx
    simpa using this.symm
  rw [← hx, hF.restrictedTensor_coverMap_mul (M := fun i => Set.range (inl (D.localCocycle i)))
    (lam := fun i k => ((χ k.left : ℂˣ) : ℂ)) ?_ hxc
    ((hasFiniteMulSupport_left x).fun_comp (g := fun a => ((χ a : ℂˣ) : ℂ)) (by simp))]
  · have hm := MonoidHom.map_finprod ((Units.coeHom ℂ).comp χ) (hasFiniteMulSupport_left x)
    simp only [MonoidHom.comp_apply, Units.coeHom_apply] at hm
    rw [← hm]
    have hl : (∏ᶠ i, (x i).left) = a := by
      rw [← D.coverMap_left, hx, NormalizedTwoCocycle.Extension.inl_left]
    rw [hl]
  · rintro i g _ ⟨b, rfl⟩
    rw [hF.genuine, NormalizedTwoCocycle.Extension.inl_left]

end

end Langlands.KazhdanPatterson.RestrictedProductCocycleData
