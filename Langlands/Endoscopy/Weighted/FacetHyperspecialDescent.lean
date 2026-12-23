import Langlands.Endoscopy.Weighted.FacetHyperspecial
import Langlands.Endoscopy.Weighted.LocalModelPrimitive

/-! # Descent of the geometric model lattice and the test chart comparisons -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.LocalModel
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped ValuativeRel

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F
local notation "vK" => LocalField.algebraicExtensionAddValuation F K

/-- An element of the base field of nonnegative valuation in the separable
closure is integral. -/
theorem mem_integer_of_value {c : F} (h : 0 ≤ vK (algebraMap F K c)) : c ∈ 𝒪[F] := by
  by_cases hc : c = 0
  · rw [hc]
    exact zero_mem _
  let u := Units.mk0 c hc
  apply (FML.ord_nonneg_iff_mem_integer F _).mp
  change 0 ≤ vK (algebraMap F K (u : F)) at h
  rw [LocalField.algebraicExtensionAddValuation_base_unit, WithTop.coe_nonneg] at h
  change 0 ≤ FML.ord F (u : F)
  rw [Plancherel.fieldOrderUnits_ord, WithTop.coe_nonneg]
  exact_mod_cast h

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (B : IntegralModel ↥𝒪[F] F G)

/-- Integral coordinates on the geometric Lie algebra together with the
rational lattice vectors that they come from. -/
theorem integralBasis (hB : B.IsSmooth) :
    ∃ (n : ℕ) (b : Fin n → RationalLie.Space G)
      (e : Additive (lieKernel G K) ≃ₗ[K] (Fin n → K)),
      (∀ i, b i ∈ RationalLie.lattice B) ∧
      (∀ a, e.symm a = ∑ i, a i • (GeometricLie.extend K G (b i)).val) ∧
      (∀ y : RationalLie.Space G, ∃ z : Fin n → F, y = ∑ i, z i • b i) ∧
      ∀ x, x ∈ geometricLattice B ↔ ∀ i, 0 ≤ vK (e x i) := by
  classical
  let : Submodule.IsLattice F B.lieLattice := B.lieLattice_isLattice hB
  let n := Module.finrank ↥𝒪[F] B.lieLattice
  let b₀ : Module.Basis (Fin n) ↥𝒪[F] B.lieLattice := Module.finBasis _ _
  let E := GenericLie.equiv ↥𝒪[F] G
  let b := (b₀.extendOfIsLattice F).map E
  let C := Lie.finiteCoordinatesOfBasis G b
  let e : Additive (lieKernel G K) ≃ₗ[K] (Fin n → K) := C.equiv (CommAlgCat.of F K)
  have hsymm (a : Fin n → K) :
      e.symm a = ∑ i, a i • (GeometricLie.extend K G (b i)).val := by
    change Lie.kernelScalarExtension G K ((b.baseChange K).equivFun.symm a) = _
    simp only [Module.Basis.equivFun_symm_apply, map_sum, map_smul,
      Module.Basis.baseChange_apply, Lie.kernelScalarExtension_tmul, one_smul]
    rfl
  have hb (i : Fin n) : b i = E (b₀ i).val := by
    simp only [b, Module.Basis.map_apply, Module.Basis.extendOfIsLattice_apply]
  have hbl (i : Fin n) : b i ∈ RationalLie.lattice B := by
    change E.symm (b i) ∈ B.lieLattice
    rw [hb, E.symm_apply_apply]
    exact (b₀ i).property
  refine ⟨n, b, e, hbl, hsymm, fun y => ⟨b.repr y, (b.sum_repr y).symm⟩, ?_⟩
  have hint (y : RationalLie.Space G) (hy : y ∈ RationalLie.lattice B) (j : Fin n) :
      0 ≤ vK (e (GeometricLie.extend K G y).val j) := by
    let z : B.lieLattice := ⟨E.symm y, hy⟩
    let a : Fin n → K := fun i => algebraMap F K (b₀.repr z i : F)
    have ha : e (GeometricLie.extend K G y).val = a := by
      apply e.symm.injective
      rw [e.symm_apply_apply, hsymm]
      have hyz : y = E (∑ i, b₀.repr z i • b₀ i : B.lieLattice).val := by
        rw [b₀.sum_repr]
        exact (E.apply_symm_apply y).symm
      change lieKernelMapLinear G (Algebra.ofId F K) y = _
      rw [hyz, Submodule.coe_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Submodule.coe_smul, GenericLie.smul_def, map_smul, map_smulₛₗ, hb]
      rfl
    rw [ha]
    by_cases h0 : (b₀.repr z j : F) = 0
    · simp [a, h0]
    let u := Units.mk0 (b₀.repr z j : F) h0
    have hu : 0 ≤ FML.ord F (u : F) := (FML.ord_nonneg_iff_mem_integer F _).mpr (b₀.repr z j).property
    rw [Plancherel.fieldOrderUnits_ord, WithTop.coe_nonneg] at hu
    change 0 ≤ vK (algebraMap F K (u : F))
    rw [LocalField.algebraicExtensionAddValuation_base_unit, WithTop.coe_nonneg]
    exact_mod_cast hu
  intro x
  constructor
  · rintro ⟨m, y, a, hy, ha, rfl⟩ j
    rw [map_sum, Finset.sum_apply]
    apply AddValuation.map_le_sum
    intro i _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, AddValuation.map_mul]
    exact add_nonneg (ha i) (hint (y i) (hy i) j)
  · intro hx
    exact ⟨n, b, e x, hbl, hx, (hsymm (e x)).symm.trans (e.symm_apply_apply x)⟩

/-- A rational Lie vector lies in the model lattice exactly when its extension
to the separable closure lies in the geometric lattice. -/
theorem extend_mem_geometricLattice_iff (hB : B.IsSmooth) (y : RationalLie.Space G) :
    (GeometricLie.extend K G y).val ∈ geometricLattice B ↔ y ∈ RationalLie.lattice B := by
  constructor
  · intro hy
    obtain ⟨n, b, e, hb, hsymm, hspan, hl⟩ := integralBasis B hB
    obtain ⟨z, rfl⟩ := hspan y
    have he : e (GeometricLie.extend K G (∑ i, z i • b i)).val =
        fun i => algebraMap F K (z i) := by
      apply e.symm.injective
      rw [e.symm_apply_apply, hsymm]
      change lieKernelMapLinear G (Algebra.ofId F K) (∑ i, z i • b i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smulₛₗ]
      rfl
    have hz (i : Fin n) : z i ∈ 𝒪[F] := by
      apply mem_integer_of_value
      have := (hl _).mp hy i
      rwa [he] at this
    have hsum : (GenericLie.equiv ↥𝒪[F] G).symm (∑ i, z i • b i) =
        ∑ i, (⟨z i, hz i⟩ : ↥𝒪[F]) • (GenericLie.equiv ↥𝒪[F] G).symm (b i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, GenericLie.smul_def]
      rfl
    have hmem : (GenericLie.equiv ↥𝒪[F] G).symm (∑ i, z i • b i) ∈ B.lieLattice := by
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)
    exact hmem
  · intro hy
    refine ⟨1, fun _ => y, fun _ => 1, fun _ => hy, fun _ => by simp, by simp⟩

/-- The geometric lattice is stable under the Galois group. -/
theorem galois_mem_geometricLattice_iff (hB : B.IsSmooth) (σ : K ≃ₐ[F] K)
    (x : Additive (lieKernel G K)) :
    lieKernelMapLinear G σ.toAlgHom x ∈ geometricLattice B ↔ x ∈ geometricLattice B := by
  obtain ⟨n, e, he, hl⟩ := integralCoordinates B hB
  rw [hl, hl]
  simp only [he, LocalField.algebraicExtensionAddValuation_invariant]

end Langlands.Endoscopy.Weighted.LocalModel

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] affineBaseChange rootsFinite

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
  {w : Words (Set.univ : Set D.I)}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K

namespace TestPinning

variable {C : LocalLevi π ρ S} (a : TestPinning C) (e : (a.data P).Expansion w)

open Classical in
/-- A multiple of a chart root vector has a single root coordinate. -/
theorem expand_symm_smul_root (b : (Set.univ : Set D.I)) (z : K) :
    e.chart.expand.symm (z • e.chart.root b) = (0, Pi.single b z) := by
  classical
  apply e.chart.expand.injective
  rw [LinearEquiv.apply_symm_apply, e.chart.roots, Finset.sum_eq_single b]
  · rw [Pi.single_eq_same]
    rfl
  · intro c _ hc
    rw [Pi.single_eq_of_ne hc, zero_smul]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

variable {a e}

/-- If the geometric lattice is given by integrality of the chart coordinates,
then so is each line through a chart root vector. -/
theorem smul_root_mem_iff
    (h : ∀ x, x ∈ C.geometricLattice ↔
      (∀ χ, 0 ≤ ν ((e.chart.expand.symm x).1 χ)) ∧ ∀ b, 0 ≤ ν ((e.chart.expand.symm x).2 b))
    (b : (Set.univ : Set D.I)) (z : K) :
    z • e.chart.root b ∈ C.geometricLattice ↔ 0 ≤ ν z := by
  classical
  rw [h, expand_symm_smul_root a e b z]
  constructor
  · rintro ⟨-, h2⟩
    simpa using h2 b
  · intro hz
    refine ⟨fun χ => by simp, fun c => ?_⟩
    by_cases hc : c = b
    · subst hc
      simpa using hz
    · simp [Pi.single_eq_of_ne hc]

/-- Integrality of the chart coordinates identifies the chart lattice at
position and depth zero with the rational model lattice. -/
theorem lattice_eq_of_expansion
    (h : ∀ x, x ∈ C.geometricLattice ↔
      (∀ χ, 0 ≤ ν ((e.chart.expand.symm x).1 χ)) ∧ ∀ b, 0 ≤ ν ((e.chart.expand.symm x).2 b))
    (f : e.chart.Coordinates) :
    (f.lattice 0 0 : Set (RationalLie.Space e.chart.G)) = RationalLie.lattice C.B := by
  ext X
  rw [SetLike.mem_coe, ← f.splitBound_iff]
  change _ ↔ X ∈ RationalLie.lattice C.B
  rw [← LocalModel.extend_mem_geometricLattice_iff C.B C.smooth X]
  change _ ↔ (GeometricLie.extend K C.G X).val ∈ C.geometricLattice
  rw [h]
  simp [Chart.splitBound, rootDepth]
  exact Iff.rfl

/-- Integrality of the chart coordinates forces every realized root shift
to vanish: the multiplier of a Galois element between two primitive root
vectors is a unit. -/
theorem shift_eq_zero_of_expansion
    (h : ∀ x, x ∈ C.geometricLattice ↔
      (∀ χ, 0 ≤ ν ((e.chart.expand.symm x).1 χ)) ∧ ∀ b, 0 ≤ ν ((e.chart.expand.symm x).2 b))
    {t : Transport (Set.univ : Set D.I) k} (ht : e.chart.Realizes t) (τ : TameOperator k)
    (b : (Set.univ : Set D.I)) : t.shift τ b = 0 := by
  obtain ⟨σ, hσ⟩ := exists_realizedBy B τ
  obtain ⟨c, hc, hcs⟩ := ht.multiplier τ σ hσ b
  set b' := t.index τ b
  have hgal (s : K ≃ₐ[F] K) (x : Additive (lieKernel C.G K)) :
      s • x ∈ C.geometricLattice ↔ x ∈ C.geometricLattice :=
    LocalModel.galois_mem_geometricLattice_iff C.B C.smooth s x
  have hone (d : (Set.univ : Set D.I)) : e.chart.root d ∈ C.geometricLattice := by
    have := (smul_root_mem_iff h d 1).mpr (by simp)
    rwa [one_smul] at this
  -- the multiplier is nonzero
  have hc0 : c.val.val ≠ 0 := by
    intro h0
    have hz : c = 0 := Subtype.ext (Subtype.ext h0)
    rw [hz, map_zero] at hc
    exact (t.residue τ b).ne_zero hc.symm
  -- nonnegative valuation of the multiplier
  have h1 : 0 ≤ ν c.val.val := by
    have := (hgal σ _).mpr (hone b)
    rw [hcs] at this
    exact (smul_root_mem_iff h b' _).mp this
  -- nonnegative valuation of its inverse
  have h2 : 0 ≤ ν (c.val.val)⁻¹ := by
    have hb : σ⁻¹ • e.chart.root b' ∈ C.geometricLattice := (hgal σ⁻¹ _).mpr (hone b')
    have hback : e.chart.root b = (σ⁻¹ c.val.val) • (σ⁻¹ • e.chart.root b') := by
      have := congrArg (fun x => σ⁻¹ • x) hcs
      simp only [inv_smul_smul] at this
      rw [this]
      exact map_smulₛₗ (lieKernelMapLinear C.G (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) _ _
    have hne : σ⁻¹ c.val.val ≠ 0 := by
      intro h0
      exact hc0 ((map_eq_zero_iff _ (σ⁻¹ : K ≃ₐ[F] K).injective).mp h0)
    have hinv : σ⁻¹ • e.chart.root b' = (σ⁻¹ c.val.val)⁻¹ • e.chart.root b := by
      rw [hback, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hinv] at hb
    have := (smul_root_mem_iff h b _).mp hb
    rwa [← map_inv₀, LocalField.algebraicExtensionAddValuation_invariant] at this
  have hzero : ν c.val.val = 0 := by
    rw [AddValuation.map_inv] at h2
    have hne : ν c.val.val ≠ ⊤ := (AddValuation.ne_top_iff _).mpr hc0
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hr] at h1 h2 ⊢
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg] at h2
    have h1' : (0 : ℝ) ≤ r := WithTop.coe_nonneg.mp h1
    have h2' : (0 : ℝ) ≤ -r := WithTop.coe_nonneg.mp h2
    rw [show r = 0 by linarith]
    rfl
  -- the graded valuation of the multiplier is exactly the shift
  have hle := (P.graded.mem_piece _ _).mp c.property
  have hnlt : ¬ ((t.shift τ b : ℚ) : WithTop ℚ) < P.graded.val c.val := by
    rw [← P.graded.ker_reduce, hc]
    exact (t.residue τ b).ne_zero
  have heq : P.graded.val c.val = ((t.shift τ b : ℚ) : WithTop ℚ) :=
    le_antisymm (not_lt.mp hnlt) hle
  have hv := P.val_eq c.val
  rw [heq, hzero] at hv
  have : ((t.shift τ b : ℝ) : WithTop ℝ) = ((0 : ℝ) : WithTop ℝ) := hv
  exact_mod_cast WithTop.coe_injective this

/-- Integrality of the chart coordinates gives both comparisons of
`TestLatticeStatement` for these data. -/
theorem testLattice_of_expansion
    (h : ∀ x, x ∈ C.geometricLattice ↔
      (∀ χ, 0 ≤ ν ((e.chart.expand.symm x).1 χ)) ∧ ∀ b, 0 ≤ ν ((e.chart.expand.symm x).2 b)) :
    (∀ f : e.chart.Coordinates,
        (f.lattice 0 0 : Set (RationalLie.Space e.chart.G)) = RationalLie.lattice C.B) ∧
      ∀ t, e.chart.Realizes t → ∀ τ b, t.shift τ b = 0 :=
  ⟨lattice_eq_of_expansion h, fun _ ht τ b => shift_eq_zero_of_expansion h ht τ b⟩

end TestPinning

end Langlands.Endoscopy.Weighted.Facet
