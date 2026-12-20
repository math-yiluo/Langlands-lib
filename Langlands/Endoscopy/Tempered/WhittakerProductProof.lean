import Langlands.Endoscopy.Tempered.WhittakerProductStatement

/-! # Products of absolute Artin factors on a finite direct product -/

noncomputable section
namespace Langlands.Endoscopy.Tempered.DirectProduct
open SimultaneousTransfer Principal

universe u

namespace WhittakerProduct

section Complex

variable {Γ A B : Type*} [Group Γ] [CommGroup A] [CommGroup B]

/-- The unit cochain is a cycle when it is regular. -/
theorem isCycle_one (C : TorusComplex Γ A B) (h1 : C.regular 1) : C.IsCycle 1 := by
  refine ⟨h1, fun σ τ => ?_, fun σ => ?_⟩
  · change (1 : A) = 1 * C.act₀ σ 1
    rw [map_one, one_mul]
  · change C.d 1 = (1 : B)⁻¹ * C.act₁ σ 1
    rw [map_one, map_one, inv_one, one_mul]

/-- Products of cycles are cycles when products of regular cochains are regular. -/
theorem isCycle_mul (C : TorusComplex Γ A B)
    (hm : ∀ a b, C.regular a → C.regular b → C.regular (a * b))
    {x y : (Γ → A) × B} (hx : C.IsCycle x) (hy : C.IsCycle y) : C.IsCycle (x * y) := by
  refine ⟨hm _ _ hx.1 hy.1, fun σ τ => ?_, fun σ => ?_⟩
  · change x.1 (σ * τ) * y.1 (σ * τ) = x.1 σ * y.1 σ * C.act₀ σ (x.1 τ * y.1 τ)
    rw [hx.2.1, hy.2.1, map_mul, mul_mul_mul_comm]
  · change C.d (x.1 σ * y.1 σ) = (x.2 * y.2)⁻¹ * C.act₁ σ (x.2 * y.2)
    rw [map_mul, hx.2.2, hy.2.2, map_mul, mul_inv, mul_mul_mul_comm]

/-- Finite products of cycles are cycles under the two regularity laws. -/
theorem isCycle_prod {ι : Type*} [DecidableEq ι] (C : TorusComplex Γ A B) (h1 : C.regular 1)
    (hm : ∀ a b, C.regular a → C.regular b → C.regular (a * b))
    (s : Finset ι) {y : ι → (Γ → A) × B} (hy : ∀ i ∈ s, C.IsCycle (y i)) :
    C.IsCycle (∏ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isCycle_one C h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isCycle_mul C hm (hy a (Finset.mem_insert_self a s))
      (ih fun i hi => hy i (Finset.mem_insert_of_mem hi))

variable {W A' B' : Type*} [Group W] [CommGroup A'] [CommGroup B']
  {X : TorusComplex Γ A B} {Y : TorusComplex W A' B'}

/-- A pairing takes the value one at the unit cochain on the right, by cancellation. -/
theorem pair_one_right (P : TorusComplex.Pairing X Y) {x : (Γ → A) × B} (hx : X.IsCycle x)
    (h1 : Y.IsCycle 1) : P.pair x 1 = 1 := by
  have h := P.mul_right x 1 1 hx h1 h1 (by rwa [one_mul])
  rw [one_mul] at h
  have h' : P.pair x 1 * P.pair x 1 = P.pair x 1 * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel h'

/-- Multiplicativity of a pairing in a finite product of cycles on the right. -/
theorem pair_prod_right {ι : Type*} [DecidableEq ι] (P : TorusComplex.Pairing X Y)
    {x : (Γ → A) × B} (hx : X.IsCycle x) (h1 : Y.regular 1)
    (hm : ∀ a b, Y.regular a → Y.regular b → Y.regular (a * b))
    (s : Finset ι) {y : ι → (W → A') × B'} (hy : ∀ i ∈ s, Y.IsCycle (y i)) :
    P.pair x (∏ i ∈ s, y i) = ∏ i ∈ s, P.pair x (y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using pair_one_right P hx (isCycle_one Y h1)
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Y.IsCycle (y i) := fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have ha' := hy a (Finset.mem_insert_self a s)
    have hp := isCycle_prod Y h1 hm s hs
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.mul_right _ _ _ hx ha' hp (isCycle_mul Y hm ha' hp), ih hs]

end Complex

section Matrix

/-- Determinant of a block diagonal matrix with blocks of varying size. -/
theorem det_blockDiagonal' {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (d : ∀ i, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' d).det = ∏ i, (d i).det := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  rw [(Matrix.blockTriangular_blockDiagonal' d).det_fintype]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Matrix.det_reindex_self (Equiv.sigmaSubtype k)]
  congr 1
  ext x y
  simp [Matrix.toSquareBlock_def, Equiv.sigmaSubtype, Matrix.blockDiagonal'_apply_eq]

/-- The trace is unchanged by relabeling rows and columns by the same bijection. -/
theorem trace_reindex_self {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (e : m ≃ n) (M : Matrix m m R) : (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i => M i i)

end Matrix

end WhittakerProduct

open WhittakerProduct

/-- The total pairing is the product of the pairings of the factors. -/
theorem PairingBlocks.pair_eq_prod
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p : PairingTerm F} {q : ι → PairingTerm F}
    (h : PairingBlocks p q) :
    p.pairing.pair p.geometric p.dual = ∏ i, (q i).pairing.pair (q i).geometric (q i).dual := by
  obtain ⟨v, hv⟩ := h.right
  have hc : ∀ i ∈ (Finset.univ : Finset ι), p.Y.IsCycle ((h.axis i).push (q i).dual) :=
    fun i _ => (h.axis i).cycle (q i).dual_cycle
  have hprod := isCycle_prod p.Y h.one h.mul Finset.univ hc
  have hdual : p.Y.IsCycle ((∏ i, (h.axis i).push (q i).dual) * p.Y.boundary v) := by
    rw [← hv]; exact p.dual_cycle
  rw [hv, p.pairing.change_right _ _ _ p.geometric_cycle hprod hdual,
    pair_prod_right p.pairing p.geometric_cycle h.one h.mul Finset.univ hc]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h.adjoint i _ _ p.geometric_cycle (q i).dual_cycle]
  obtain ⟨u, hu⟩ := h.left i
  have hgeo : (q i).X.IsCycle ((q i).geometric * (q i).X.boundary u) := by
    rw [← hu]; exact (h.proj i).cycle p.geometric_cycle
  rw [hu, (q i).pairing.change_left _ _ _ (q i).geometric_cycle (q i).dual_cycle hgeo]

/-- The inverse pairing `deltaImp` is multiplicative over the factors. -/
theorem PairingBlocks.deltaImp_eq_prod
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p : PairingTerm F} {q : ι → PairingTerm F}
    (h : PairingBlocks p q) : p.deltaImp = ∏ i, (q i).deltaImp := by
  simp only [PairingTerm.deltaImp, h.pair_eq_prod, Finset.prod_inv_distrib]

/-- The determinant of the difference matrix is the product of the block determinants. -/
theorem LieBlocks.det_eq_prod {F : Type u} [Field F] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {a : LieQuotient F} {b : ι → LieQuotient F} (h : LieBlocks a b) :
    a.difference.det = ∏ i, (b i).difference.det := by
  rw [← Matrix.det_reindex_self h.index, h.block, det_blockDiagonal']

/-- The square root of the normalized absolute determinant is multiplicative. -/
theorem LieBlocks.root_eq_prod
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {a : LieQuotient F} {b : ι → LieQuotient F} (h : LieBlocks a b) :
    a.root = ∏ i, (b i).root := by
  simp only [LieQuotient.root]
  rw [h.det_eq_prod, map_prod (LocalField.residueNormalizedAbsoluteValue F),
    Real.sqrt_prod _ fun i _ => (LocalField.residueNormalizedAbsoluteValue F).nonneg _,
    Complex.ofReal_prod]

/-- The trace of a block matrix is the sum of the traces of its blocks. -/
theorem ActionBlocks.trace_eq_sum {F : Type u} [Field F] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {a : LatticeAction F} {b : ι → LatticeAction F}
    (h : ActionBlocks a b) (σ : GaloisSide F) :
    (a.action σ).trace = ∑ i, ((b i).action σ).trace := by
  rw [← Matrix.trace_blockDiagonal', ← h.block σ, trace_reindex_self]

/-- The virtual character of the product is the sum of the virtual characters. -/
theorem WhittakerData.character_eq_sum {F : Type u} [Field F] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {d : WhittakerData F} {e : ι → WhittakerData F}
    (hs : ActionBlocks d.fixedSource (fun i => (e i).fixedSource))
    (ht : ActionBlocks d.target (fun i => (e i).target)) :
    d.character = ∑ i, (e i).character := by
  funext σ
  simp only [WhittakerData.character, Finset.sum_apply, hs.trace_eq_sum, ht.trace_eq_sum,
    Finset.sum_sub_distrib]

/-- The local constant of a finite sum of elements of its domain is the product. -/
theorem Epsilon.value_sum {F : Type u} [Field F] [TopologicalSpace F] {ι : Type u}
    [DecidableEq ι] (ε : Epsilon F) (s : Finset ι) (f : ι → GaloisSide F → ℂ)
    (hf : ∀ i ∈ s, f i ∈ ε.domain) : ε.value (∑ i ∈ s, f i) = ∏ i ∈ s, ε.value (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ε.zero
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ ε.domain := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      ε.add _ _ (hf a (Finset.mem_insert_self a s)) (sum_mem hs), ih hs]

/-- `ΔII` is the product over the factors, by regrouping the orbits. -/
theorem RootBlocks.deltaII_eq_prod {F : Type u} [Field F] {ι : Type u} [Fintype ι]
    {r : RootProduct F} {s : ι → RootProduct F}
    (h : RootBlocks r s) : r.deltaII = ∏ i, (s i).deltaII := by
  simp only [RootProduct.deltaII]
  rw [← h.orbit.symm.prod_comp, Fintype.prod_sigma]
  simp only [h.terms]

/-- The reduced factor is the product of the reduced factors. -/
theorem PieceBlocks.reduced_eq_prod
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p : Pieces F} {q : ι → Pieces F} (h : PieceBlocks p q)
    {ε : Epsilon F} {d : WhittakerData F} {e : ι → WhittakerData F}
    (hε : ε.value d.character = ∏ i, ε.value (e i).character) :
    p.reduced ε d = ∏ i, (q i).reduced ε (e i) := by
  simp only [Pieces.reduced, FixedFactors.artin, hε, h.splitting.pair_eq_prod,
    h.inv.pair_eq_prod, h.roots.deltaII_eq_prod, mul_one, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]

/-- The absolute factor is the product of the absolute factors. -/
theorem PieceBlocks.absolute_eq_prod
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p : Pieces F} {q : ι → Pieces F} (h : PieceBlocks p q)
    {ε : Epsilon F} {d : WhittakerData F} {e : ι → WhittakerData F}
    (hε : ε.value d.character = ∏ i, ε.value (e i).character) :
    p.absolute ε d = ∏ i, (q i).absolute ε (e i) := by
  simp only [Pieces.absolute, h.reduced_eq_prod hε, Units.coe_prod, h.source.root_eq_prod,
    h.target.root_eq_prod, Finset.prod_mul_distrib, Finset.prod_div_distrib]

/-- Proof of `WhittakerProductStatement`. -/
theorem whittakerProduct : WhittakerProductStatement.{u} := by
  unfold WhittakerProductStatement
  intro F _ _ _ _ _ ι _ _
  refine ⟨fun p q h => h.deltaImp_eq_prod, fun a b h => h.root_eq_prod, ?_⟩
  intro ε d e he hs ht
  have hchar := WhittakerData.character_eq_sum hs ht
  have hmem : d.character ∈ ε.domain := by
    rw [hchar]; exact sum_mem fun i _ => he i
  have hε : ε.value d.character = ∏ i, ε.value (e i).character := by
    rw [hchar, ε.value_sum _ _ fun i _ => he i]
  refine ⟨⟨hmem, hε⟩, fun p q h => ⟨h.reduced_eq_prod hε, h.absolute_eq_prod hε⟩, ?_⟩
  intro D p q b c hp hr hc hf x y
  obtain ⟨hpx⟩ := hp x
  obtain ⟨hpy⟩ := hp y
  obtain ⟨hrx⟩ := hr x
  obtain ⟨hry⟩ := hr y
  obtain ⟨hcxy⟩ := hc x y
  have hq : ∀ i, (q i (x i)).reduced ε (e i) * ((q i (y i)).reduced ε (e i))⁻¹ =
      (c i).relative (x i) (y i) := fun i => hf i (x i) (y i)
  show (p x).reduced ε d * ((p y).reduced ε d)⁻¹ = b.relative x y
  rw [hpx.reduced_eq_prod hε, hpy.reduced_eq_prod hε, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  simp only [hq, Bifactor.relative, hrx.deltaII_eq_prod, hry.deltaII_eq_prod,
    hcxy.deltaImp_eq_prod, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

end Langlands.Endoscopy.Tempered.DirectProduct
