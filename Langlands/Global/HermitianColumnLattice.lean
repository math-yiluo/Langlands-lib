import Langlands.Global.AdelicLatticePairs
import Langlands.Global.HermitianColumnChange
import Langlands.Global.HermitianUnitaryAction

/-! # The lattice of rational columns and independent short vectors -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura NumberField Topology
open scoped TensorProduct ENNReal

namespace Langlands.Global.WeilSiegel
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A)
local notation "Xf" => (Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance (n : ℕ) : MeasurableSpace (RowVector ℚ n) := borel _
private local instance (n : ℕ) : BorelSpace (RowVector ℚ n) := ⟨rfl⟩

/-- Embed a rational column in the real and finite planes. -/
def columnDiagonal : B × B →+ Z where
  toFun x := (columnAtReal x,columnAtFinite x)
  map_zero' := by simp [columnAtReal,columnAtFinite]
  map_add' x y := by simp [columnAtReal,columnAtFinite,TensorProduct.tmul_add]

/-- The additive subgroup of diagonal rational columns. -/
def adelicColumnLattice (B : Type) [Ring B] [Algebra ℚ B] := (columnDiagonal (B := B)).range

omit [Module.Finite ℚ B] in
theorem columnAtReal_injective : Function.Injective (columnAtReal (B := B)) := by
  have h := Algebra.TensorProduct.includeRight_injective («A» := ℝ) (B := B) (algebraMap ℚ ℝ).injective
  intro x y he
  exact Prod.ext (h (congrArg Prod.fst he)) (h (congrArg Prod.snd he))

local notation "L" => adelicColumnLattice B

/-- Parametrize the diagonal subgroup by its rational columns. -/
def columnLatticeEquiv : (B × B) ≃+ L :=
  AddMonoidHom.ofInjective (show Function.Injective (columnDiagonal (B := B)) from
    fun _ _ h => columnAtReal_injective (congrArg Prod.fst h))

instance : Countable L := by
  let : Countable B := (Module.finBasis ℚ B).equivFun.injective.countable
  exact columnLatticeEquiv.surjective.countable

variable {d : ℕ} (b : Basis (Fin d) ℚ (B × B))
section Coordinates
variable (R : Type) [CommRing R] [Algebra ℚ R]
local notation "D" => (R ⊗[ℚ] B)
private def columnBasis : Basis (Fin d) R (D × D) :=
  (b.baseChange R).map (TensorProduct.prodRight ℚ R R B B)

omit [Module.Finite ℚ B] in
private theorem columnBasis_rational (x : B × B) (i : Fin d) :
    (columnBasis b R).equivFun (1 ⊗ₜ[ℚ] x.1,1 ⊗ₜ[ℚ] x.2) i = algebraMap ℚ R (b.equivFun x i) := by
  have hx : (1 ⊗ₜ[ℚ] x.1,1 ⊗ₜ[ℚ] x.2) = TensorProduct.prodRight ℚ R R B B ((1 : R) ⊗ₜ[ℚ] x) := rfl
  rw [hx,columnBasis,Basis.equivFun_apply,Basis.map_repr,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,Basis.equivFun_apply,Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]

private def columnCoordinates [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace (R ⊗[ℚ] B)] [IsModuleTopology R (R ⊗[ℚ] B)] :
    (D × D) ≃ₜ+ (Fin d → R) :=
  let := IsModuleTopology.isTopologicalAddGroup R D
  let e := (columnBasis b R).equivFun
  { toAddEquiv := e.toAddEquiv
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
end Coordinates

/-- Identify the two split components together with an adelic row. -/
def columnRow : Z ≃ₜ+ RowVector ℚ d :=
  let r := columnCoordinates b ℝ
  let f := columnCoordinates b Af
  { toAddEquiv := (r.toAddEquiv.prodCongr f.toAddEquiv).trans (joinRow d).toAddEquiv
    continuous_toFun := (joinRow d).continuous.comp (r.continuous.prodMap f.continuous)
    continuous_invFun := (r.symm.continuous.prodMap f.symm.continuous).comp (joinRow d).symm.continuous }

private def columnRowIndex : L ≃ RatRow ℚ d :=
  (columnLatticeEquiv.symm.toEquiv.trans b.equivFun.toEquiv).trans (rationalRow d)

omit [Module.Finite ℚ B] in
private theorem columnRow_lattice (γ : L) :
    columnRow b γ = ratRow ℚ d (columnRowIndex b γ) := by
  obtain ⟨x,rfl⟩ := columnLatticeEquiv.surjective γ
  change columnRow b (columnDiagonal x) = ratRow ℚ d (rationalRow d
    (b.equivFun (columnLatticeEquiv.symm (columnLatticeEquiv x))))
  rw [AddEquiv.symm_apply_apply]
  ext i j
  change joinAdele ((columnBasis b ℝ).equivFun (1 ⊗ₜ[ℚ] x.1,1 ⊗ₜ[ℚ] x.2) j,
    (columnBasis b Af).equivFun (1 ⊗ₜ[ℚ] x.1,1 ⊗ₜ[ℚ] x.2) j) = algebraMap ℚ (Adeles ℚ) (b.equivFun x j)
  rw [columnBasis_rational,columnBasis_rational,joinAdele_rational]

theorem discrete_adelicColumnLattice : DiscreteTopology L := by
  let b := finBasis ℚ (B × B)
  let d := finrank ℚ (B × B)
  have := principalAdeles_discreteTopology ℚ
  have hc (γ : L) (i : Fin 1) (k : Fin d) : columnRow b γ i k ∈ principalAdeles ℚ := by
    rw [columnRow_lattice]
    exact ⟨columnRowIndex b γ i k,rfl⟩
  let f : L → Fin 1 → Fin d → principalAdeles ℚ := fun γ i k => ⟨_,hc γ i k⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · refine continuous_pi fun i => continuous_pi fun k => Continuous.subtype_mk ?_ _
    exact (continuous_apply k).comp ((continuous_apply i).comp
      ((columnRow b).continuous.comp continuous_subtype_val))
  · intro x y he
    apply Subtype.ext
    apply (columnRow b).injective
    exact Matrix.ext fun i k => congrArg (fun z => (z i k).val) he

/-- The row-normalized additive Haar measure on the adelic column space. -/
def columnHaar : Measure Z := (rectangleMeasure ℚ 1 d).map (columnRow b).symm

instance columnHaar_isAddHaarMeasure : (columnHaar b).IsAddHaarMeasure :=
  (columnRow b).symm.isAddHaarMeasure_map (rectangleMeasure ℚ 1 d)

theorem hasSplitLatticePairs_column [IsSimpleRing B] : HasSplitLatticePairs L (columnHaar b) := by
  have : DiscreteTopology L := discrete_adelicColumnLattice
  have hm : MeasurePreserving (columnRow b) (columnHaar b) (rectangleMeasure ℚ 1 d) := by
    have h : MeasurePreserving (columnRow b).symm (rectangleMeasure ℚ 1 d) (columnHaar b) :=
      ⟨(columnRow b).symm.continuous.measurable, rfl⟩
    exact h.symm (columnRow b).symm.toHomeomorph.toMeasurableEquiv
  let D := columnRow b ⁻¹' rowDomain ℚ d
  have hD : columnHaar b D = 1 := (hm.measure_preimage
    (measurableSet_rowDomain ℚ d).nullMeasurableSet).trans (rectangleMeasure_rowDomain ℚ d)
  refine hasSplitLatticePairs _ _ (D := D) ?_ (hD.trans_ne ENNReal.one_ne_top)
  let e := (columnRowIndex b).trans (ratRowEquiv ℚ d)
  refine (isAddFundamentalDomain_rowDomain ℚ d (rectangleMeasure ℚ 1 d)).preimage_of_equiv
    hm.quasiMeasurePreserving e.symm.bijective ?_
  intro γ x
  change columnRow b ((e.symm γ : Z) + x) = (γ : RowVector ℚ d) + columnRow b x
  rw [map_add,columnRow_lattice]
  change (e (e.symm γ) : RowVector ℚ d) + _ = _
  rw [e.apply_symm_apply]

private def rightColumnMap (x : B × B) : A →ₗ[ℝ] X :=
  (LinearMap.mul ℝ A (columnAtReal x).1).prod (LinearMap.mul ℝ A (columnAtReal x).2)

omit [Module.Finite ℚ B] in
private theorem rightColumnMap_injective (hdiv : ∀ a : B, a ≠ 0 → IsUnit a)
    (x : B × B) (hx : x ≠ 0) : Function.Injective (rightColumnMap x) := by
  have hu (a : B) (ha : a ≠ 0) : IsUnit (1 ⊗ₜ[ℚ] a : A) :=
    (hdiv a ha).map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
  intro u v h
  by_cases h₁ : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun h₂ => hx (Prod.ext h₁ h₂)
    exact (hu x.2 h₂).mul_right_inj.mp (congrArg Prod.snd h)
  · exact (hu x.1 h₁).mul_right_inj.mp (congrArg Prod.fst h)

/-- Uniform independent columns for arbitrary real-linear and finite additive
changes of coordinates preserving the combined Haar measure. -/
theorem exists_adelic_short_columns [IsSimpleRing B] (hdiv : ∀ a : B, a ≠ 0 → IsUnit a) :
    ∃ (C : Set Xf) (R : ℝ), IsCompact C ∧ 1 ≤ R ∧
      ∀ (g : X ≃ₗ[ℝ] X) (k : Xf ≃ₜ+ Xf), MeasurePreserving (Prod.map g k) (columnHaar b) (columnHaar b) →
      ∃ (s : ℝ) (x y : B × B), 1 ≤ s ∧ IndependentColumns x y ∧
        k (columnAtFinite x) ∈ C ∧ k (columnAtFinite y) ∈ C ∧
        s * ‖g (columnAtReal x)‖ ≤ R ∧ ‖g (columnAtReal y)‖ ≤ s * R := by
  obtain ⟨C,R,hC,hR,h⟩ := hasSplitLatticePairs_column b
  refine ⟨C,R,hC,hR,?_⟩
  intro g k hm
  let G := g.toAddEquiv.toAddMonoidHom.prodMap k.toAddEquiv.toAddMonoidHom
  have hc : IsClosedEmbedding G :=
    (g.toContinuousLinearEquiv.toHomeomorph.prodCongr k.toHomeomorph).isClosedEmbedding
  have hn (u : L) (hu : u ≠ 0) : (G u).1 ≠ 0 := by
    obtain ⟨x,rfl⟩ := columnLatticeEquiv.surjective u
    apply g.map_ne_zero_iff.mpr
    intro he
    have hx : x = 0 := columnAtReal_injective (he.trans (by simp [columnAtReal]; rfl))
    exact hu (by rw [hx,map_zero])
  let K := fun u : L => (rightColumnMap (columnLatticeEquiv.symm u)).range.map g.toLinearMap
  have hK (u : L) (hu : u ≠ 0) : 2 * finrank ℝ (K u) = finrank ℝ X := by
    unfold K
    rw [g.finrank_map_eq,LinearMap.finrank_range_of_inj
      (rightColumnMap_injective hdiv _ (columnLatticeEquiv.symm.map_ne_zero_iff.mpr hu)),
      Module.finrank_prod,two_mul]
  obtain ⟨s,u,v,hs,hu,hv,huC,hvC,hgu,hgv⟩ := h G hc hm hn K hK
  obtain ⟨x,rfl⟩ := columnLatticeEquiv.surjective u
  obtain ⟨y,rfl⟩ := columnLatticeEquiv.surjective v
  refine ⟨s,x,y,hs,⟨columnLatticeEquiv.map_ne_zero_iff.mp hu,?_⟩,huC,hvC,hgu,hgv⟩
  rintro t rfl
  apply hv
  unfold K
  rw [AddEquiv.symm_apply_apply]
  refine ⟨columnAtReal (x.1 * t,x.2 * t),⟨1 ⊗ₜ[ℚ] t,?_⟩,rfl⟩
  simp [rightColumnMap,columnAtReal,Algebra.TensorProduct.tmul_mul_tmul]

end Langlands.Global.WeilSiegel
