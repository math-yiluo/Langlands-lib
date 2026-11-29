import Langlands.Geometry.Building.DepthZero.GeneralLinearVertexParahoricProof
import Langlands.Geometry.Building.DepthZero.GeneralLinear.ChamberPoint
import Langlands.Geometry.Building.BuildingFacetVertices
import Langlands.Geometry.Building.ValuationBuildingDistance
import Langlands.Geometry.Building.GenericApartmentInjection

/-! # A coordinate on the apartment of building data of `GL_2`

For building data `D` of `G = GL_2` over a nonarchimedean local field `F` satisfying the
one-group axioms, this file identifies the apartment of `D` with the real line and reads off
the vertices, the chambers and the vertex parahorics of the reduced building
(Kaletha–Prasad, Example 1.5.10 and §15.1).

* On the apartment of the diagonal torus every root value is determined by `c_{01}`
  (`rootValue_two_eq`); its affine roots are `±c_{01} + m` with `m ∈ ℤ` and its vertices are the
  points with `c_{01} ∈ ℤ` (`affineRoot_apply_coord`, `isVertex_iff_coord`).
* `diagPow n` is the rational point `diag(1, ϖ^n)` and `integralK` is `GL_2(𝒪_F)`;
  `eq_zero_of_map_conj_diagPow_eq`: `diag(1, ϖ^k)` normalizes `GL_2(𝒪_F)` only for `k = 0`.
* `TreeChart D` bundles a coordinate `coord` on the apartment of `D` with these properties and
  an element `g₀` with: the parahoric of the vertex facet `{h · z}` with `coord z = n` is
  `GL_2(𝒪_F)` conjugated by `h g₀⁻¹ diag(1, ϖ^n)`. `nonempty_treeChart` constructs one by
  transporting `D` along the conjugacy of maximal split tori to the diagonal torus.
* From a chart: a chamber `C` has the vertex set `{h · a, h · b}` with `coord a = n`,
  `coord b = n + 1` (`TreeChart.exists_buildingFacetVertices_eq_of_isChamber`), every such pair
  is the vertex set of a chamber (`TreeChart.exists_isChamber_buildingFacetVertices_eq`), and a
  vertex is determined by its parahoric (`TreeChart.eq_of_parahoric_eq`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open BruhatTits.IntegralModels GeneralLinearParahoric

namespace GeneralLinearTree

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-! ### The apartment of the diagonal torus of `GL_2` -/

section Diagonal

variable (A : KPApartmentData (diagTorus F 2) (localFieldOrder F))

/-- On the apartment of the diagonal torus of `GL_2` every root value is determined by
`c_{01}`: `c_{kl}(x) = z_k − z_l` with `z = (c_{01}(x), 0)`. -/
theorem rootValue_two_eq (x : A.Apartment) (k l : Fin 2) :
    rootValue A x k l = (![rootValue A x 0 1, 0] : Fin 2 → ℝ) k -
      (![rootValue A x 0 1, 0] : Fin 2 → ℝ) l := by
  fin_cases k <;> fin_cases l
  · simp [rootValue]
  · simp
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero,
      zero_sub]
    exact rootValue_swap A x 0 1
  · simp [rootValue]

/-- If `c_{01}(x) = n` is an integer then `c_{kl}(x) = y_k − y_l` with `y = (0, −n)`. -/
theorem rootValue_eq_intCast_sub (x : A.Apartment) (n : ℤ) (h : rootValue A x 0 1 = n) :
    ∀ k l, rootValue A x k l =
      (((![0, -n] : Fin 2 → ℤ) k : ℤ) : ℝ) - (((![0, -n] : Fin 2 → ℤ) l : ℤ) : ℝ) := by
  intro k l
  rw [rootValue_two_eq A x k l, h]
  fin_cases k <;> fin_cases l <;> simp

variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
  (E : X ≃ᵃ[ℝ] A.Apartment) {Ψ : Set (X →ᵃ[ℝ] ℝ)}

theorem coord_injective : Function.Injective fun z : X => rootValue A (E z) 0 1 := by
  intro z z' h
  apply E.injective
  apply eq_of_rootValue_eq A
  intro k l
  rw [rootValue_two_eq A (E z), rootValue_two_eq A (E z')]
  simp only at h
  rw [h]

theorem coord_surjective : Function.Surjective fun z : X => rootValue A (E z) 0 1 := by
  intro r
  obtain ⟨x, hx⟩ := exists_rootValue_eq_sub_of A (![r, 0] : Fin 2 → ℝ)
  refine ⟨E.symm x, ?_⟩
  simp only [AffineEquiv.apply_symm_apply, hx]
  simp

variable {E}

theorem affineRoot_apply_coord (hΨ : AffineRootSystem.transportedRoots E Ψ = A.affineRoots)
    {ψ : X →ᵃ[ℝ] ℝ} (hψ : ψ ∈ Ψ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ m : ℤ, ∀ z, ψ z = s * rootValue A (E z) 0 1 + m := by
  have hmem : AffineRootSystem.affineFunctionalTransport E ψ ∈ A.affineRoots := by
    rw [← hΨ]
    exact ⟨ψ, hψ, rfl⟩
  obtain ⟨k, l, hkl, m, hm⟩ := affineRoot_apply_eq A hmem
  have hψz : ∀ z, ψ z = rootValue A (E z) k l + m := by
    intro z
    have := hm (E z)
    rwa [AffineRootSystem.affineFunctionalTransport_apply, AffineEquiv.symm_apply_apply] at this
  fin_cases k <;> fin_cases l
  · exact absurd rfl hkl
  · exact ⟨1, Or.inl rfl, m, fun z => by rw [hψz z]; simp⟩
  · refine ⟨-1, Or.inr rfl, m, fun z => ?_⟩
    rw [hψz z, rootValue_two_eq A (E z)]
    simp
  · exact absurd rfl hkl

theorem exists_affineRoot_coord (hΨ : AffineRootSystem.transportedRoots E Ψ = A.affineRoots)
    (m : ℤ) : ∃ ψ ∈ Ψ, ∀ z, ψ z = rootValue A (E z) 0 1 + m := by
  obtain ⟨ψ', hψ', hψ'v⟩ := exists_affineRoot_eq A (show (0 : Fin 2) ≠ 1 by decide) m
  rw [← hΨ] at hψ'
  obtain ⟨ψ, hψ, rfl⟩ := hψ'
  refine ⟨ψ, hψ, fun z => ?_⟩
  have := hψ'v (E z)
  rwa [AffineRootSystem.affineFunctionalTransport_apply, AffineEquiv.symm_apply_apply] at this

theorem exists_affineRoot_neg_coord (hΨ : AffineRootSystem.transportedRoots E Ψ = A.affineRoots)
    (m : ℤ) : ∃ ψ ∈ Ψ, ∀ z, ψ z = -rootValue A (E z) 0 1 + m := by
  obtain ⟨ψ', hψ', hψ'v⟩ := exists_affineRoot_eq A (show (1 : Fin 2) ≠ 0 by decide) m
  rw [← hΨ] at hψ'
  obtain ⟨ψ, hψ, rfl⟩ := hψ'
  refine ⟨ψ, hψ, fun z => ?_⟩
  have := hψ'v (E z)
  rwa [AffineRootSystem.affineFunctionalTransport_apply, AffineEquiv.symm_apply_apply,
    rootValue_swap A (E z) 0 1] at this

theorem isVertex_iff_coord (hΨ : AffineRootSystem.transportedRoots E Ψ = A.affineRoots)
    (z : X) : AffineRootSystem.IsVertex Ψ z ↔ ∃ n : ℤ, rootValue A (E z) 0 1 = n := by
  rw [← AffineRootSystem.isVertex_transportedRoots_iff E, hΨ, isVertex_iff]
  constructor
  · intro h
    exact h 0 1
  · rintro ⟨n, hn⟩ k l
    rw [rootValue_two_eq A (E z), hn]
    fin_cases k <;> fin_cases l
    · exact ⟨0, by simp⟩
    · exact ⟨n, by simp⟩
    · exact ⟨-n, by simp⟩
    · exact ⟨0, by simp⟩

end Diagonal

/-! ### The elements `diag(1, ϖ^n)` and the group `GL_2(𝒪_F)` -/

/-- The rational point `diag(1, ϖ^n)` of `GL_2`. -/
def diagPow (n : ℤ) : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)) :=
  toMatrixGL.symm (diagGL ![1, SplitTorusValuation.uniformizerUnit F ^ n])

theorem uniformizerDiag_eq (n : ℤ) :
    uniformizerDiag (F := F) ![0, -n] = ![1, SplitTorusValuation.uniformizerUnit F ^ n] := by
  funext k
  fin_cases k <;> simp [uniformizerDiag]

theorem diagPow_add (a b : ℤ) : (diagPow (F := F) (a + b)) = diagPow a * diagPow b := by
  apply toMatrixGL.injective
  rw [map_mul, diagPow, diagPow, diagPow, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply, diagGL_mul]
  congr 1
  funext k
  fin_cases k <;> simp [zpow_add]

theorem diagPow_zero : (diagPow (F := F) 0) = 1 := by
  apply toMatrixGL.injective
  rw [diagPow, MulEquiv.apply_symm_apply, map_one]
  ext i j : 2
  rw [coe_diagGL]
  fin_cases i <;> fin_cases j <;> simp

theorem diagPow_neg (a : ℤ) : (diagPow (F := F) (-a)) = (diagPow a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← diagPow_add, neg_add_cancel, diagPow_zero]

/-- The group `K = GL_2(𝒪[F])` of integral points of the standard model. -/
abbrev integralK :
    Subgroup (rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))) :=
  (GeneralLinear.standardIntegralModel 𝒪[F] F (Fin 2)).integralPoints

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem transvectionPoint_one_mem_integralK {k l : Fin 2} (hkl : k ≠ l) :
    transvectionPoint hkl (1 : F) ∈ integralK (F := F) := by
  rw [mem_integralPoints_iff]
  refine ⟨transvectionUnit hkl 1, ?_⟩
  rw [glIntegralInclusion_transvectionUnit, transvectionPoint, MulEquiv.apply_symm_apply]
  simp

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_integer_of_transvectionPoint_mem {k l : Fin 2} (hkl : k ≠ l) {t : F}
    (h : transvectionPoint hkl t ∈ integralK (F := F)) : t ∈ 𝒪[F] := by
  obtain ⟨u, hu⟩ := (mem_integralPoints_iff _).1 h
  have h1 := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F) k l) hu
  simp only [transvectionPoint, MulEquiv.apply_symm_apply, coe_transvectionGL, Matrix.add_apply,
    Matrix.one_apply_ne hkl, Matrix.single_apply_same, zero_add,
    Matrix.GeneralLinearGroup.map_apply] at h1
  rw [h1]
  exact ((u : Matrix (Fin 2) (Fin 2) 𝒪[F]) k l).2

theorem localFieldOrder_uniformizerUnit_zpow (k : ℤ) :
    localFieldOrder F (SplitTorusValuation.uniformizerUnit F ^ k) = k := by
  simp [localFieldOrder, SplitTorusValuation.fieldOrderUnits_uniformizerUnit]

/-- `diag(1, ϖ^k)` normalizes `GL_2(𝒪_F)` only for `k = 0`. -/
theorem eq_zero_of_map_conj_diagPow_eq {k : ℤ}
    (h : (integralK (F := F)).map (MulAut.conj (diagPow (F := F) k)).toMonoidHom = integralK) :
    k = 0 := by
  have hmem : ∀ {a b : Fin 2} (hab : a ≠ b), transvectionPoint hab
      (((![1, SplitTorusValuation.uniformizerUnit F ^ k] : Fin 2 → Fˣ) a : F) * 1 *
        (((![1, SplitTorusValuation.uniformizerUnit F ^ k] : Fin 2 → Fˣ) b)⁻¹ : Fˣ)) ∈
        integralK (F := F) := by
    intro a b hab
    rw [← conj_diagPoint_transvectionPoint, ← h]
    exact ⟨_, transvectionPoint_one_mem_integralK hab, rfl⟩
  have h01 := mem_integer_of_transvectionPoint_mem _ (hmem (show (0 : Fin 2) ≠ 1 by decide))
  have h10 := mem_integer_of_transvectionPoint_mem _ (hmem (show (1 : Fin 2) ≠ 0 by decide))
  have e1 := (localFieldOrder_nonneg_iff ((SplitTorusValuation.uniformizerUnit F ^ k)⁻¹)).2
    (by simpa using h01)
  have e2 := (localFieldOrder_nonneg_iff (SplitTorusValuation.uniformizerUnit F ^ k)).2
    (by simpa using h10)
  rw [localFieldOrder_inv, localFieldOrder_uniformizerUnit_zpow] at e1
  rw [localFieldOrder_uniformizerUnit_zpow] at e2
  have : (k : ℝ) = 0 := by linarith
  exact_mod_cast this

/-! ### Charts -/

/-- A coordinate chart on the apartment of building data `D` of `GL_2`: a real coordinate
`coord` identifying the apartment with `ℝ`, in which the affine roots are `±coord + m` with
`m ∈ ℤ` and the parahoric of the vertex with coordinate `n` is `K` conjugated by
`h g₀⁻¹ diag(1, ϖ^n)`. -/
structure TreeChart
    (D : KPBuildingDatum (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))) where
  /-- The conjugating element. -/
  g₀ : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))
  /-- The coordinate. -/
  coord : D.base.Apartment → ℝ
  coord_injective : Function.Injective coord
  coord_surjective : Function.Surjective coord
  affineRoot_apply : ∀ ψ ∈ D.base.affineRoots, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∃ m : ℤ, ∀ z, ψ z = s * coord z + m
  exists_affineRoot : ∀ m : ℤ, ∃ ψ ∈ D.base.affineRoots, ∀ z, ψ z = coord z + m
  exists_affineRoot_neg : ∀ m : ℤ, ∃ ψ ∈ D.base.affineRoots, ∀ z, ψ z = -coord z + m
  isVertex_iff : ∀ z, AffineRootSystem.IsVertex D.base.affineRoots z ↔ ∃ n : ℤ, coord z = n
  parahoric_eq : ∀ z (n : ℤ), coord z = n →
    ∀ (h : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))
      (x : BuildingFacet D.base.toValuationBuildingData),
      x.val = {h • D.base.apartmentMap z} →
        D.parahoric x = integralK.map (MulAut.conj (h * (g₀⁻¹ * diagPow n))).toMonoidHom

theorem nonempty_treeChart
    (D : KPBuildingDatum (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))
    (hD : D.SatisfiesGroupAxioms) : Nonempty (TreeChart D) := by
  obtain ⟨g₀, e, he⟩ := (maximalSplitTorusConjugacy F _ D.base.isConnectedReductive).1
    D.base.S (diagonalSplitTorus F 2) D.base.i (diagTorus F 2) D.base.isMaximalSplitTorus
    (GeneralLinear.isMaximalSplitTorus_diagonalTorus F)
  let σ : D.base.S ≅ diagonalSplitTorus F 2 :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  have hσ : D.base.i ≫ ((GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)).innerIso g₀).hom =
      CommGroupScheme.groupHom σ.hom ≫ diagTorus F 2 := he
  have hD' := hD.basedTransport σ _ hσ
  have hZ : (D.base.basedTransport σ _ hσ).HasZeroFixerGenerators :=
    hD'.satisfiesPartialBuildingAxioms.hasZeroFixerGenerators
  have hφ : rationalPoints.map
      ((GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)).innerIso g₀).hom =
      (MulAut.conj g₀).toMonoidHom :=
    MonoidHom.ext fun x => map_innerIso_hom_apply g₀ x
  have hroots := D.base.toValuationBuildingData.transportedRoots_basedApartmentEquiv σ _ hσ
  refine ⟨⟨g₀, fun z => rootValue (D.base.basedTransport σ _ hσ).apartment
      (D.base.toValuationBuildingData.basedApartmentEquiv σ _ hσ z) 0 1,
    coord_injective (D.base.basedTransport σ _ hσ).apartment _,
    coord_surjective (D.base.basedTransport σ _ hσ).apartment _,
    fun ψ hψ => affineRoot_apply_coord (D.base.basedTransport σ _ hσ).apartment hroots hψ,
    exists_affineRoot_coord (D.base.basedTransport σ _ hσ).apartment hroots,
    exists_affineRoot_neg_coord (D.base.basedTransport σ _ hσ).apartment hroots,
    isVertex_iff_coord (D.base.basedTransport σ _ hσ).apartment hroots, ?_⟩⟩
  intro z n hz h x hx
  let x₁ : (D.base.basedTransport σ _ hσ).Apartment :=
    D.base.toValuationBuildingData.basedApartmentEquiv σ _ hσ z
  have hy := rootValue_eq_intCast_sub (D.base.basedTransport σ _ hσ).apartment x₁ n hz
  have hQ := nonnegativeRootSubgroup_singleton_eq_of_intCast_sub D.base σ _ hσ x₁ _ hy
  rw [uniformizerDiag_eq] at hQ
  have hzf : (D.base.basedTransport σ _ hσ).pointwiseFixer
        {(D.base.basedTransport σ _ hσ).apartmentMap x₁} ⊓
        (D.base.basedTransport σ _ hσ).zeroSubgroup =
      integralK.map (MulAut.conj (diagPow (F := F) n)).toMonoidHom := by
    rw [diagPow, ← hQ, ← hZ {x₁} (Set.singleton_nonempty _) (fun f =>
        ⟨f x₁, by rintro _ ⟨z, hz, rfl⟩; exact le_of_eq (congrArg f hz)⟩),
      ParahoricBuildingData.zeroFixer, Set.image_singleton, inf_comm]
  have hP := D.parahoric_eq_pointwiseFixer_inf hD x
  rw [hx] at hP
  have hmap : (D.parahoric x).map (MulAut.conj g₀).toMonoidHom =
      integralK.map (MulAut.conj (MulAut.conj g₀ h * diagPow (F := F) n)).toMonoidHom := by
    rw [hP, Subgroup.map_inf_eq _ _ _ (MulAut.conj g₀).injective, ← hφ,
      D.base.toValuationBuildingData.map_pointwiseFixer_basedTransport σ _ hσ,
      ← ParahoricBuildingData.basedTransport_zeroSubgroup, Set.image_singleton,
      ValuationBuildingData.basedBuildingEquiv_smul,
      ValuationBuildingData.basedBuildingEquiv_apartmentMap, hφ]
    change (D.base.basedTransport σ _ hσ).pointwiseFixer
        {MulAut.conj g₀ h • (D.base.basedTransport σ _ hσ).apartmentMap x₁} ⊓
        (D.base.basedTransport σ _ hσ).zeroSubgroup = _
    rw [pointwiseFixer_smul_singleton_inf_zeroSubgroup, hzf,
      ParahoricBuildingData.map_conj_map_conj]
  have hback := congrArg (fun Q => Q.map (MulAut.conj g₀⁻¹).toMonoidHom) hmap
  rw [ParahoricBuildingData.map_conj_map_conj, ParahoricBuildingData.map_conj_map_conj,
    inv_mul_cancel, ParahoricBuildingData.map_conj_one, MulAut.conj_apply] at hback
  rw [hback]
  have hg : g₀⁻¹ * (g₀ * h * g₀⁻¹ * diagPow (F := F) n) = h * (g₀⁻¹ * diagPow n) := by
    group
  rw [hg]

namespace TreeChart

variable {D : KPBuildingDatum (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))}
  (T : TreeChart D)

/-- A point lies on no root hyperplane exactly when its coordinate is not an integer. -/
theorem forall_affineRoot_ne_zero_iff (x : D.base.Apartment) :
    (∀ ψ ∈ D.base.affineRoots, ψ x ≠ 0) ↔ ∀ n : ℤ, T.coord x ≠ n := by
  constructor
  · intro h n hn
    obtain ⟨ψ, hψ, hψv⟩ := T.exists_affineRoot (-n)
    apply h ψ hψ
    rw [hψv, hn]
    push_cast
    ring
  · intro h ψ hψ hψx
    obtain ⟨s, hs, m, hm⟩ := T.affineRoot_apply ψ hψ
    rw [hm] at hψx
    rcases hs with rfl | rfl
    · exact h (-m) (by push_cast; linarith)
    · exact h m (by linarith)

/-- The vertices in the closure of the chamber of a point `x` with non-integral coordinate are
the two points with coordinates `⌊x⌋` and `⌊x⌋ + 1`. -/
theorem mem_facetClosure_isVertex_iff {x : D.base.Apartment} (hx : ∀ n : ℤ, T.coord x ≠ n)
    (y : D.base.Apartment) :
    (y ∈ AffineRootSystem.facetClosure D.base.affineRoots x ∧
      AffineRootSystem.IsVertex D.base.affineRoots y) ↔
      (T.coord y = ⌊T.coord x⌋ ∨ T.coord y = ⌊T.coord x⌋ + 1) := by
  set n := ⌊T.coord x⌋ with hn
  have h1 : (n : ℝ) < T.coord x := lt_of_le_of_ne (Int.floor_le _) (fun h => hx n h.symm)
  have h2 : T.coord x < n + 1 := Int.lt_floor_add_one _
  constructor
  · rintro ⟨hcl, hv⟩
    obtain ⟨k, hk⟩ := (T.isVertex_iff y).1 hv
    obtain ⟨ψ₁, hψ₁, hψ₁v⟩ := T.exists_affineRoot (-n)
    obtain ⟨ψ₂, hψ₂, hψ₂v⟩ := T.exists_affineRoot_neg (n + 1)
    have hx1 : 0 < ψ₁ x := by
      rw [hψ₁v]
      push_cast
      linarith
    have hx2 : 0 < ψ₂ x := by
      rw [hψ₂v]
      push_cast
      linarith
    have hy1 : 0 ≤ ψ₁ y := by
      rcases hcl ψ₁ hψ₁ with h | h
      · exact (sign_eq_zero_iff.1 h).ge
      · rw [sign_pos hx1] at h
        exact (sign_eq_one_iff.1 h).le
    have hy2 : 0 ≤ ψ₂ y := by
      rcases hcl ψ₂ hψ₂ with h | h
      · exact (sign_eq_zero_iff.1 h).ge
      · rw [sign_pos hx2] at h
        exact (sign_eq_one_iff.1 h).le
    rw [hψ₁v, hk] at hy1
    rw [hψ₂v, hk] at hy2
    have hk1 : n ≤ k := by
      have : (n : ℝ) ≤ k := by push_cast at hy1; linarith
      exact_mod_cast this
    have hk2 : k ≤ n + 1 := by
      have : (k : ℝ) ≤ n + 1 := by push_cast at hy2; linarith
      exact_mod_cast this
    rcases (show k = n ∨ k = n + 1 by omega) with rfl | rfl
    · exact Or.inl hk
    · right
      rw [hk]
      push_cast
      ring
  · intro hy
    obtain ⟨k, hk, hkx⟩ : ∃ k : ℤ, T.coord y = k ∧ |T.coord x - k| < 1 := by
      rcases hy with hy | hy
      · exact ⟨n, hy, by rw [abs_lt]; constructor <;> linarith⟩
      · refine ⟨n + 1, by rw [hy]; push_cast; ring, ?_⟩
        rw [abs_lt]
        push_cast
        constructor <;> linarith
    refine ⟨fun ψ hψ => ?_, (T.isVertex_iff y).2 ⟨k, hk⟩⟩
    obtain ⟨s, hs, m, hm⟩ := T.affineRoot_apply ψ hψ
    by_cases h0 : ψ y = 0
    · left
      rw [h0, sign_zero]
    · right
      obtain ⟨j, hj⟩ : ∃ j : ℤ, ψ y = j := by
        rcases hs with rfl | rfl
        · exact ⟨k + m, by rw [hm, hk]; push_cast; ring⟩
        · exact ⟨-k + m, by rw [hm, hk]; push_cast; ring⟩
      have hj0 : j ≠ 0 := by
        rintro rfl
        exact h0 (by rw [hj]; simp)
      have habs : (1 : ℝ) ≤ |ψ y| := by
        rw [hj, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hj0
      have hxy : ψ x = ψ y + s * (T.coord x - k) := by
        rw [hm, hm, hk]
        ring
      have hd : |s * (T.coord x - k)| < |ψ y| := by
        calc |s * (T.coord x - k)| = |T.coord x - k| := by
              rcases hs with rfl | rfl <;> simp [abs_sub_comm]
          _ < 1 := hkx
          _ ≤ |ψ y| := habs
      rw [hxy, sign_add_eq_of_abs_lt hd]

/-- The apartment axioms of `D`. -/
theorem apartmentAxioms (hD : D.SatisfiesGroupAxioms) :
    D.base.toValuationBuildingData.SatisfiesApartmentAxioms :=
  hD.affineRootSystem.apartmentAxioms

theorem apartmentMap_injective : Function.Injective D.base.apartmentMap :=
  D.base.apartment.apartmentMap_injective D.base.isConnectedReductive D.base.isMaximalSplitTorus

/-- The vertices of the chamber `h · facet(x)` of a point `x` with non-integral coordinate are
`h · a` and `h · b` for the points `a`, `b` with coordinates `⌊x⌋`, `⌊x⌋ + 1`. -/
theorem buildingFacetVertices_eq_pair (hD : D.SatisfiesGroupAxioms)
    (C : BuildingFacet D.base.toValuationBuildingData)
    (h : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))
    {x : D.base.Apartment} (hx : ∀ n : ℤ, T.coord x ≠ n)
    (hC : C.val = (fun z => h • D.base.apartmentMap z) ''
      AffineRootSystem.facet D.base.affineRoots x)
    {a b : D.base.Apartment} (ha : T.coord a = ⌊T.coord x⌋) (hb : T.coord b = ⌊T.coord x⌋ + 1) :
    D.base.toValuationBuildingData.buildingFacetVertices C =
      {h • D.base.apartmentMap a, h • D.base.apartmentMap b} := by
  rw [ValuationBuildingData.buildingFacetVertices_eq_image _ (apartmentAxioms hD)
    apartmentMap_injective C h x hC]
  have hset : {q | q ∈ AffineRootSystem.facetClosure D.base.affineRoots x ∧
      AffineRootSystem.IsVertex D.base.affineRoots q} = {a, b} := by
    ext q
    rw [Set.mem_ofPred_eq, T.mem_facetClosure_isVertex_iff hx, Set.mem_insert_iff,
      Set.mem_singleton_iff, ← hb, ← ha]
    exact or_congr T.coord_injective.eq_iff T.coord_injective.eq_iff
  rw [hset, Set.image_pair]
  rfl

/-- **Chambers have two vertices.** The vertex set of a chamber is `{h · a, h · b}` for points
`a`, `b` of the apartment with coordinates `n` and `n + 1`. -/
theorem exists_buildingFacetVertices_eq_of_isChamber (hD : D.SatisfiesGroupAxioms)
    (C : BuildingFacet D.base.toValuationBuildingData)
    (hC : D.base.toValuationBuildingData.IsChamber C.val) :
    ∃ (h : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))
      (a b : D.base.Apartment) (n : ℤ), T.coord a = n ∧ T.coord b = n + 1 ∧
      D.base.toValuationBuildingData.buildingFacetVertices C =
        {h • D.base.apartmentMap a, h • D.base.apartmentMap b} := by
  obtain ⟨g, Ca, ⟨x, hx0, rfl⟩, hCa⟩ := hC
  have hx : ∀ n : ℤ, T.coord x ≠ n := (T.forall_affineRoot_ne_zero_iff x).1 hx0
  obtain ⟨a, ha⟩ := T.coord_surjective ⌊T.coord x⌋
  obtain ⟨b, hb⟩ := T.coord_surjective (⌊T.coord x⌋ + 1)
  exact ⟨g, a, b, ⌊T.coord x⌋, ha, hb, T.buildingFacetVertices_eq_pair hD C g hx hCa ha hb⟩

/-- **Every pair of consecutive vertices of a translated apartment spans a chamber.** -/
theorem exists_isChamber_buildingFacetVertices_eq (hD : D.SatisfiesGroupAxioms)
    (h : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))
    {a b : D.base.Apartment} (n : ℤ) (ha : T.coord a = n) (hb : T.coord b = n + 1) :
    ∃ C : BuildingFacet D.base.toValuationBuildingData,
      D.base.toValuationBuildingData.IsChamber C.val ∧
      D.base.toValuationBuildingData.buildingFacetVertices C =
        {h • D.base.apartmentMap a, h • D.base.apartmentMap b} := by
  obtain ⟨x, hxc⟩ := T.coord_surjective (n + 1 / 2)
  have hfl : ⌊T.coord x⌋ = n := by
    rw [Int.floor_eq_iff, hxc]
    constructor <;> linarith
  have hx : ∀ m : ℤ, T.coord x ≠ m := by
    intro m hm
    rw [hxc] at hm
    have h1 : (n : ℝ) < m := by linarith
    have h2 : (m : ℝ) < n + 1 := by linarith
    have h1' : n < m := by exact_mod_cast h1
    have h2' : m < n + 1 := by exact_mod_cast h2
    omega
  let C : BuildingFacet D.base.toValuationBuildingData :=
    ⟨(fun z => h • D.base.apartmentMap z) '' AffineRootSystem.facet D.base.affineRoots x,
      ⟨h, _, AffineRootSystem.isFacet_facet _ _, rfl⟩⟩
  refine ⟨C, ⟨h, _, ⟨x, (T.forall_affineRoot_ne_zero_iff x).2 hx, rfl⟩, rfl⟩, ?_⟩
  exact T.buildingFacetVertices_eq_pair hD C h hx rfl (by rw [hfl, ha]) (by rw [hfl, hb])

include T in
/-- **The parahoric of a vertex determines the vertex.** -/
theorem eq_of_parahoric_eq (hD : D.SatisfiesGroupAxioms)
    {v w : D.base.ReducedBuilding} (hv : D.base.IsVertex v) (hw : D.base.IsVertex w)
    (x y : BuildingFacet D.base.toValuationBuildingData) (hx : x.val = {v}) (hy : y.val = {w})
    (h : D.parahoric x = D.parahoric y) : v = w := by
  obtain ⟨P⟩ := D.base.toValuationBuildingData.nonempty_pairApartmentPresentation D.realization
    hD.building.isBuilding v w
  have hva : AffineRootSystem.IsVertex D.base.affineRoots P.first := by
    rw [← D.base.toValuationBuildingData.isVertex_translatedApartmentMap_iff (apartmentAxioms hD)
      apartmentMap_injective P.group P.first]
    change D.base.IsVertex (P.group • D.base.apartmentMap P.first)
    rw [P.map_first]
    exact hv
  have hwb : AffineRootSystem.IsVertex D.base.affineRoots P.second := by
    rw [← D.base.toValuationBuildingData.isVertex_translatedApartmentMap_iff (apartmentAxioms hD)
      apartmentMap_injective P.group P.second]
    change D.base.IsVertex (P.group • D.base.apartmentMap P.second)
    rw [P.map_second]
    exact hw
  obtain ⟨n, hn⟩ := (T.isVertex_iff _).1 hva
  obtain ⟨m, hm⟩ := (T.isVertex_iff _).1 hwb
  have h1 := T.parahoric_eq P.first n hn P.group x (by rw [hx, P.map_first])
  have h2 := T.parahoric_eq P.second m hm P.group y (by rw [hy, P.map_second])
  rw [h1, h2] at h
  have h3 := congrArg
    (fun Q => Q.map (MulAut.conj (P.group * (T.g₀⁻¹ * diagPow n))⁻¹).toMonoidHom) h
  simp only [ParahoricBuildingData.map_conj_map_conj] at h3
  rw [inv_mul_cancel, ParahoricBuildingData.map_conj_one] at h3
  have h4 : (P.group * (T.g₀⁻¹ * diagPow n))⁻¹ * (P.group * (T.g₀⁻¹ * diagPow m)) =
      diagPow (F := F) (m - n) := by
    rw [sub_eq_neg_add, diagPow_add, diagPow_neg]
    group
  rw [h4] at h3
  have h5 := eq_zero_of_map_conj_diagPow_eq h3.symm
  have hab : P.first = P.second := T.coord_injective (by
    rw [hn, hm]
    congr 1
    omega)
  calc v = P.group • D.base.apartmentMap P.first := P.map_first.symm
    _ = P.group • D.base.apartmentMap P.second := by rw [hab]
    _ = w := P.map_second

end TreeChart

end GeneralLinearTree

end Langlands.Geometry.Building
