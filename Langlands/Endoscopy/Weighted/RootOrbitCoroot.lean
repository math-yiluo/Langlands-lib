import Langlands.Endoscopy.Weighted.RootOrbitNorm

/-! # The coroot map on a symmetric orbit and its inversion product -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.RootOrbitUnits
open RootCharacter Principal Langlands.Algebra.SeparableTensor

variable {F L Ω : Type} [Field F] [NormedField L] [Field Ω] [Algebra F L] [Algebra F Ω]
  {τ : Gal(L/F)} (hτ : Function.Involutive τ) (g : Gauge τ Ω)
  {U V : Type*} [CommGroup U] [CommGroup V] {C : TorusComplex Gal(Ω/F) U V}

/-- Coroot evaluations with opposite signs, equivariant for the given torus
complex and killed by its differential. -/
structure Coroot (τ : Gal(L/F)) (C : TorusComplex Gal(Ω/F) U V) where
  eval : (L →ₐ[F] Ω) → Ωˣ →* U
  neg : ∀ i a, eval (i.comp τ.toAlgHom) a = (eval i a)⁻¹
  conjugate : ∀ (σ : Gal(Ω/F)) i a,
    eval (σ.toAlgHom.comp i) (Units.map σ.toMonoidHom a) = C.act₀ σ (eval i a)
  fixed : ∀ i a, C.d (eval i a) = 1

namespace Gauge

/-- Pull a choice of positive signs back by a Galois automorphism. -/
def pull (σ : Gal(Ω/F)) : Gauge τ Ω where
  pos := {i | σ.toAlgHom.comp i ∈ g.pos}
  flip i := g.flip (σ.toAlgHom.comp i)

private def switch (g' : Gauge τ Ω) (i : L →ₐ[F] Ω) :=
  if i ∈ g.pos ↔ i ∈ g'.pos then i else i.comp τ.toAlgHom

include hτ in
private theorem twice (g' : Gauge τ Ω) : Function.Involutive (switch g g') := by
  intro i
  by_cases he : i ∈ g.pos ↔ i ∈ g'.pos
  · simp [switch, he]
  have hne : ¬(i.comp τ.toAlgHom ∈ g.pos ↔ i.comp τ.toAlgHom ∈ g'.pos) := by
    simpa only [g.flip, g'.flip, not_iff_not] using he
  simp only [switch, ite_eq_right he, ite_eq_right hne]
  exact AlgHom.ext fun y => congrArg i (hτ y)

variable [FiniteDimensional F L]
include hτ in
theorem product_eq (g' : Gauge τ Ω) (f : (L →ₐ[F] Ω) → U)
    (hf : ∀ i, f (i.comp τ.toAlgHom) = f i) :
    (∏ i, if i ∈ g.pos then f i else 1) = ∏ i, if i ∈ g'.pos then f i else 1 := by
  refine Fintype.prod_equiv (Function.Involutive.toPerm _ (twice hτ g g')) _ _ fun i => ?_
  change _ = if switch g g' i ∈ g'.pos then f (switch g g' i) else 1
  by_cases hi : i ∈ g.pos <;> by_cases hj : i ∈ g'.pos <;>
    simp [switch, hi, hj, g'.flip, hf]
end Gauge

namespace Coroot
variable [FiniteDimensional F L] (r : Coroot τ C)

/-- Apply each coroot to the coordinate of the corresponding positive embedding. -/
def product : normOne τ Ω →* U where
  toFun x := ∏ i, if i ∈ g.pos then r.eval i (coord x.val i) else 1
  map_one' := by simp
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    split <;> simp

include hτ in
theorem product_eq (g' : Gauge τ Ω) : product g r = product g' r := by
  apply MonoidHom.ext
  intro x
  apply Gauge.product_eq hτ g g' (fun i => r.eval i (coord x.val i))
  intro i
  have h : opposite τ x.val = x.val⁻¹ := eq_inv_of_mul_eq_one_left x.property
  have hi : coord x.val (i.comp τ.toAlgHom) = (coord x.val i)⁻¹ := by
    change coord (opposite τ x.val) i = _
    rw [h, map_inv, Pi.inv_apply]
  rw [r.neg, hi, map_inv, inv_inv]

include hτ in
theorem product_smul (σ : Gal(Ω/F)) (x : normOne τ Ω) :
    product g r (σ • x) = C.act₀ σ (product g r x) := by
  conv_rhs => rw [product_eq hτ g r (g.pull σ)]
  simp only [product, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
  symm
  refine Fintype.prod_equiv (embeddingPermutation F L Ω σ) _ _ fun i => ?_
  have he : coord (σ • x).val (σ.toAlgHom.comp i) = Units.map σ.toMonoidHom (coord x.val i) :=
    Units.ext (coord_smul_comp σ x.val i)
  simp only [Gauge.pull, Set.mem_ofPred_eq, embeddingPermutation_apply, he, r.conjugate]
  by_cases hi : σ.toAlgHom.comp i ∈ g.pos <;> simp [hi]

/-- Morphism from the norm-one torus to the kernel of the differential. -/
def kernelMap (reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → C.regular f) :
    KernelTorusMap (normOne τ Ω) C where
  incl := product g r
  equivariant := product_smul hτ g r
  killed x := by
    simp only [product, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
    apply Finset.prod_eq_one
    intro i _
    split
    · exact r.fixed _ _
    · exact map_one _
  regular f hf := reg _ (hf.comp _)

/-- Product at the positive embeddings made negative by the inverse action. -/
def inversionProduct (x : fixedUnits τ.toRingEquiv) (σ : Gal(Ω/F)) : U :=
  ∏ i, if i ∈ g.pos ∧ σ.symm.toAlgHom.comp i ∉ g.pos then
    r.eval i (Units.map i.toMonoidHom x.val) else 1

variable [Algebra L Ω] [IsScalarTower F L Ω] [IsGalois L Ω] [Normal F Ω]
  (reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → C.regular f)

include reg in
theorem push_eq (x : fixedUnits τ.toRingEquiv) :
    (kernelMap hτ g r reg).push ((sequence τ hτ g).delta x⁻¹) = (inversionProduct g r x, 1) := by
  refine Prod.ext (funext fun σ => ?_) rfl
  change product g r _ = inversionProduct g r x σ
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ g.pos
  · rw [ite_eq_left hi, delta_positive τ hτ g x σ i hi]
    by_cases hs : σ.symm.toAlgHom.comp i ∈ g.pos <;> simp [hs, hi]
  · simp [hi]

include hτ in
theorem pair_product {W U' V' : Type*} [Group W] [CommGroup U'] [CommGroup V']
    {D : TorusComplex W U' V'} (Q : TorusComplex.Pairing C D) {z : (W → U') × V'}
    (hz : D.IsCycle z) (hj : (kernelMap hτ g r reg).character Q hz ≠ 1)
    (η : fixedUnits τ.toRingEquiv →* ℂˣ)
    (hk : ∀ x, η x = 1 ↔ x ∈ (relativeNorm τ.toRingEquiv hτ).range) (x : fixedUnits τ.toRingEquiv) :
    Q.pair (inversionProduct g r x, 1) z = η x := by
  rw [← push_eq hτ g r reg]
  exact pair_inversions τ hτ g _ Q hz hj η hk x

end Coroot
end Langlands.Endoscopy.Weighted.RootOrbitUnits
