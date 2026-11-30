import Langlands.Geometry.Building.GeneralLinearTree.Chart
import Langlands.Geometry.Building.GeneralLinearTreeStatement

/-! # Vertices of the building of `GL_2` and homothety classes of lattices

For building data `D` of `G = GL_2` over a nonarchimedean local field `F` satisfying the
one-group axioms, a chart `T : TreeChart D` (module
`Langlands.Geometry.Building.GeneralLinearTree.Chart`) and the facts about `𝒪[F]`-lattices in
`F²` collected in `LatticeTreeInput F`, this file identifies the vertices of the reduced
building with the homothety classes of lattices and the chamber-vertex graph with the graph of
lattice classes (Kaletha–Prasad, *Bruhat–Tits theory: a new approach*, Example 1.5.10, 15.1.23
and Proposition 15.1.31).

* Lattice lemmas: `GL_2(F)` preserves strict inclusions and the relation `𝔪 L ⊊ L' ⊊ L`
  (`smul_lt_of_lt`); homothetic lattices have the same stabilizer
  (`stabilizer_eq_of_homothetic`); for the standard lattice `N = 𝒪[F]²` and `δ = diag(1, ϖ)`,
  `𝔪 N ⊊ δ N ⊊ N` (`maximalIdeal_smul_lt_glImage_diagPow_lt`).
* `LatticeTreeInput F` bundles a standard lattice `std` with: `GL_2(F)` is transitive on
  lattices, the stabilizer of `std` is `GL_2(𝒪_F)`, lattices with equal stabilizers in `GL_2(F)`
  have equal homothety classes, the relation `𝔪 L ⊊ L' ⊊ L` is the `GL_2(F)`-orbit of
  `(std, δ std)`, and a graph on lattice classes, adjacent exactly for `𝔪 L ⊊ L' ⊊ L`, which is
  a tree with all vertex degrees `q + 1`, `q = #𝓀[F]`.
* `latticeClassOf I T v`: writing a vertex as `v = h · z` with `coord z = n`, its class is
  `[h g₀⁻¹ diag(1, ϖ^n) · std]`; it does not depend on the presentation because for every
  presentation the stabilizer of the representative lattice, pulled back along `toMatrixGL`,
  is the parahoric of `{v}`, and lattices with equal stabilizers have equal classes
  (`latticeClassOf_eq`).
  `latticeClassEquiv` is a bijection, equivariant for `G(F) ≅ GL_2(F)` (`latticeClassOf_smul`),
  and two vertices are adjacent iff their classes are (`chamberVertexGraph_adj_iff`).
* `treeStatement_of_input` and `latticeClassStatement_of_input` are the bodies of the
  propositions `GeneralLinearTwoTreeStatement` and `GeneralLinearTwoLatticeClassStatement` for
  given `I`, `T` and `D.SatisfiesGroupAxioms`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Pointwise
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open BruhatTits.IntegralModels GeneralLinearParahoric

namespace GeneralLinearTree

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-! ### Lattices -/

section Lattice

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An invertible matrix acts injectively on `𝒪[F]`-submodules of `F²`. -/
theorem glImage_injective (g : GL (Fin 2) F) : Function.Injective (glImage F (Fin 2) g) := by
  intro N M h
  have := congrArg (glImage F (Fin 2) g⁻¹) h
  rwa [← glImage_mul, ← glImage_mul, inv_mul_cancel, glImage_one, glImage_one] at this

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An invertible matrix preserves strict inclusions of `𝒪[F]`-submodules of `F²`. -/
theorem glImage_lt_glImage (g : GL (Fin 2) F) {N M : Submodule 𝒪[F] (Fin 2 → F)} (h : N < M) :
    glImage F (Fin 2) g N < glImage F (Fin 2) g M :=
  lt_of_le_of_ne (Submodule.map_mono h.le) fun e => h.ne (glImage_injective g e)

/-- `g (𝔪 N) = 𝔪 (g N)`. -/
theorem glImage_maximalIdeal_smul (g : GL (Fin 2) F) (N : Submodule 𝒪[F] (Fin 2 → F)) :
    glImage F (Fin 2) g (IsLocalRing.maximalIdeal 𝒪[F] • N) =
      IsLocalRing.maximalIdeal 𝒪[F] • glImage F (Fin 2) g N := by
  rw [glImage, glImage, Submodule.map_smul'']

/-- The relation `𝔪 L ⊊ L' ⊊ L` is preserved by `GL_2(F)`. -/
theorem smul_lt_of_lt {L L' : ValuationRingLattice F (Fin 2)}
    (h1 : IsLocalRing.maximalIdeal 𝒪[F] • L.carrier < L'.carrier) (h2 : L'.carrier < L.carrier)
    (g : GL (Fin 2) F) :
    IsLocalRing.maximalIdeal 𝒪[F] • (g • L).carrier < (g • L').carrier ∧
      (g • L').carrier < (g • L).carrier := by
  rw [ValuationRingLattice.carrier_smul, ValuationRingLattice.carrier_smul,
    ← glImage_maximalIdeal_smul]
  exact ⟨glImage_lt_glImage g h1, glImage_lt_glImage g h2⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Homothetic lattices have the same stabilizer. -/
theorem stabilizer_eq_of_homothetic {L M : ValuationRingLattice F (Fin 2)} (h : L.Homothetic M) :
    MulAction.stabilizer (GL (Fin 2) F) L = MulAction.stabilizer (GL (Fin 2) F) M := by
  obtain ⟨a, ha⟩ := h
  ext g
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    apply ValuationRingLattice.ext
    rw [ValuationRingLattice.carrier_smul, ha, glImage_smul, ← ValuationRingLattice.carrier_smul,
      hg]
  · intro hg
    apply ValuationRingLattice.ext
    have h1 : a • glImage F (Fin 2) g L.carrier = a • L.carrier := by
      rw [← glImage_smul, ← ha, ← ValuationRingLattice.carrier_smul, hg]
    have h2 := congrArg (fun N : Submodule 𝒪[F] (Fin 2 → F) => a⁻¹ • N) h1
    simp only [inv_smul_smul] at h2
    rw [ValuationRingLattice.carrier_smul]
    exact h2

/-- The matrix of `diag(1, ϖ)`. -/
theorem coe_toMatrixGL_diagPow_one {ϖ : 𝒪[F]}
    (hϖF : (ϖ : F) = (SplitTorusValuation.uniformizerUnit F : F)) :
    ((toMatrixGL (diagPow (F := F) 1) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.diagonal ![1, (ϖ : F)] := by
  rw [diagPow, MulEquiv.apply_symm_apply, coe_diagGL]
  congr 1
  funext k
  fin_cases k <;> simp [hϖF]

/-- For the standard lattice `N = 𝒪[F]²` and `δ = diag(1, ϖ)`: `𝔪 N ⊊ δ N ⊊ N`. -/
theorem maximalIdeal_smul_lt_glImage_diagPow_lt {N : Submodule 𝒪[F] (Fin 2 → F)}
    (hN : ∀ v, v ∈ N ↔ ∀ i, v i ∈ 𝒪[F]) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)
    (hϖF : (ϖ : F) = (SplitTorusValuation.uniformizerUnit F : F)) :
    IsLocalRing.maximalIdeal 𝒪[F] • N < glImage F (Fin 2) (toMatrixGL (diagPow (F := F) 1)) N ∧
      glImage F (Fin 2) (toMatrixGL (diagPow (F := F) 1)) N < N := by
  have hϖ0 : (ϖ : F) ≠ 0 := by rw [hϖF]; exact Units.ne_zero _
  have hϖinv : (ϖ : F)⁻¹ ∉ 𝒪[F] := by
    intro h
    apply hϖ.not_isUnit
    refine IsUnit.of_mul_eq_one (⟨_, h⟩ : 𝒪[F]) (Subtype.ext ?_)
    simp [mul_inv_cancel₀ hϖ0]
  have hmem : ∀ w, w ∈ glImage F (Fin 2) (toMatrixGL (diagPow (F := F) 1)) N ↔
      ∃ v ∈ N, (fun i => (![1, (ϖ : F)] : Fin 2 → F) i * v i) = w := by
    intro w
    rw [glImage, Submodule.mem_map]
    refine exists_congr fun v => and_congr Iff.rfl ?_
    rw [LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, coe_toMatrixGL_diagPow_one hϖF]
    constructor <;> intro h <;> rw [← h] <;> funext i <;> rw [Matrix.mulVec_diagonal]
  have hsmul : ∀ x, x ∈ IsLocalRing.maximalIdeal 𝒪[F] • N ↔ ∃ y ∈ N, ϖ • y = x := by
    intro x
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hϖ,
      Submodule.ideal_span_singleton_smul]
    exact Submodule.mem_smul_pointwise_iff_exists x ϖ N
  have hcoord : ∀ (y : Fin 2 → F) (i : Fin 2), (ϖ • y) i = (ϖ : F) * y i := fun _ _ => rfl
  constructor
  · refine lt_of_le_of_ne ?_ fun e => ?_
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := (hsmul x).1 hx
      rw [hmem]
      refine ⟨![(ϖ : F) * y 0, y 1], (hN _).2 fun i => ?_, ?_⟩
      · fin_cases i
        · exact mul_mem ϖ.2 ((hN y).1 hy 0)
        · exact (hN y).1 hy 1
      · funext i
        fin_cases i <;> simp [hcoord]
    · have h1 : ![(1 : F), 0] ∈ glImage F (Fin 2) (toMatrixGL (diagPow (F := F) 1)) N := by
        rw [hmem]
        refine ⟨![1, 0], (hN _).2 fun i => ?_, ?_⟩
        · fin_cases i
          · exact one_mem _
          · exact zero_mem _
        · funext i
          fin_cases i <;> simp
      rw [← e, hsmul] at h1
      obtain ⟨y, hy, hyx⟩ := h1
      have h0 := congrFun hyx 0
      rw [hcoord] at h0
      simp only [Fin.isValue, Matrix.cons_val_zero] at h0
      have hy0 := (hN _).1 hy 0
      rw [eq_inv_of_mul_eq_one_right h0] at hy0
      exact hϖinv hy0
  · refine lt_of_le_of_ne ?_ fun e => ?_
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := (hmem w).1 hw
      rw [hN] at hv ⊢
      intro i
      fin_cases i
      · simpa using hv 0
      · simpa using mul_mem ϖ.2 (hv 1)
    · have h1 : ![(0 : F), 1] ∈ N := (hN _).2 fun i => by
        fin_cases i
        · exact zero_mem _
        · exact one_mem _
      rw [← e, hmem] at h1
      obtain ⟨v, hv, hvw⟩ := h1
      have h0 := congrFun hvw 1
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h0
      have hv1 := (hN _).1 hv 1
      rw [eq_inv_of_mul_eq_one_right h0] at hv1
      exact hϖinv hv1

end Lattice

/-! ### The lattice facts -/

/-- The facts about `𝒪[F]`-lattices in `F²` used to identify the building of `GL_2` with the
tree of homothety classes of lattices. -/
structure LatticeTreeInput (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  /-- The standard lattice `𝒪[F]²`. -/
  std : ValuationRingLattice F (Fin 2)
  /-- `GL_2(F)` acts transitively on lattices. -/
  exists_smul_std : ∀ L : ValuationRingLattice F (Fin 2), ∃ g : GL (Fin 2) F, g • std = L
  /-- The stabilizer of `std` in `G(F) ≅ GL_2(F)` is `GL_2(𝒪_F)`. -/
  smul_std_eq_iff : ∀ k : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)),
    toMatrixGL k • std = std ↔ k ∈ integralK (F := F)
  /-- Lattices with the same stabilizer are homothetic. -/
  mk_eq_of_stabilizer_eq : ∀ L M : ValuationRingLattice F (Fin 2),
    MulAction.stabilizer (GL (Fin 2) F) L = MulAction.stabilizer (GL (Fin 2) F) M →
      LatticeClass.mk L = LatticeClass.mk M
  /-- `𝔪 std ⊊ δ std` for `δ = diag(1, ϖ)`. -/
  maximalIdeal_smul_std_lt : IsLocalRing.maximalIdeal 𝒪[F] • std.carrier <
    (toMatrixGL (diagPow (F := F) 1) • std).carrier
  /-- `δ std ⊊ std` for `δ = diag(1, ϖ)`. -/
  smul_std_lt : (toMatrixGL (diagPow (F := F) 1) • std).carrier < std.carrier
  /-- Every pair `𝔪 L ⊊ L' ⊊ L` is a translate of `(std, δ std)`. -/
  exists_smul_std_pair : ∀ L L' : ValuationRingLattice F (Fin 2),
    IsLocalRing.maximalIdeal 𝒪[F] • L.carrier < L'.carrier → L'.carrier < L.carrier →
      ∃ g : GL (Fin 2) F, g • std = L ∧ g • toMatrixGL (diagPow (F := F) 1) • std = L'
  /-- The graph of lattice classes. -/
  graph : SimpleGraph (LatticeClass F (Fin 2))
  /-- Two classes are adjacent iff they have representatives with `𝔪 L ⊊ L' ⊊ L`. -/
  graph_adj : ∀ x y, graph.Adj x y ↔ ∃ L L' : ValuationRingLattice F (Fin 2),
    x = LatticeClass.mk L ∧ y = LatticeClass.mk L' ∧
      IsLocalRing.maximalIdeal 𝒪[F] • L.carrier < L'.carrier ∧ L'.carrier < L.carrier
  /-- The graph of lattice classes is a tree. -/
  isTree : graph.IsTree
  /-- Every lattice class has `q + 1` neighbours, `q = #𝓀[F]`. -/
  encard_neighborSet : ∀ x, (graph.neighborSet x).encard = ((Nat.card 𝓀[F] + 1 : ℕ) : ℕ∞)

namespace LatticeTreeInput

variable (I : LatticeTreeInput F)

/-- The stabilizer of `t · std`, pulled back to `G(F)`, is `t GL_2(𝒪_F) t⁻¹`. -/
theorem comap_stabilizer_smul_std
    (t : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))) :
    (MulAction.stabilizer (GL (Fin 2) F) (toMatrixGL t • I.std)).comap
        (toMatrixGL (F := F) (N := 2)).toMonoidHom =
      integralK.map (MulAut.conj t).toMonoidHom := by
  ext k
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Subgroup.mem_map_equiv,
    ← I.smul_std_eq_iff, MulAut.conj_symm_apply, map_mul, map_mul, map_inv, mul_smul, mul_smul,
    inv_smul_eq_iff, MulEquiv.coe_toMonoidHom]

end LatticeTreeInput

/-! ### Vertices and lattice classes -/

/-- The vertices of the reduced building of `D`. -/
abbrev Vertex (D : KPBuildingDatum (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))) :
    Type u :=
  {y : D.base.ReducedBuilding // D.base.IsVertex y}

variable {D : KPBuildingDatum (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))}
  (I : LatticeTreeInput F) (T : TreeChart D)

/-- The lattice `h g₀⁻¹ diag(1, ϖ^n) · 𝒪[F]²` of the vertex `h · z` with `coord z = n`. -/
def chartLattice
    (h : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))) (n : ℤ) :
    ValuationRingLattice F (Fin 2) :=
  toMatrixGL (h * (T.g₀⁻¹ * diagPow n)) • I.std

/-- The parahoric of the vertex facet `{h · z}` with `coord z = n` is the stabilizer of
`chartLattice I T h n`. -/
theorem parahoric_eq_chartLattice {z : D.base.Apartment} {n : ℤ} (hz : T.coord z = n)
    (h : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))
    (x : BuildingFacet D.base.toValuationBuildingData)
    (hx : x.val = {h • D.base.apartmentMap z}) :
    D.parahoric x = (MulAction.stabilizer (GL (Fin 2) F) (chartLattice I T h n)).comap
      (toMatrixGL (F := F) (N := 2)).toMonoidHom := by
  rw [T.parahoric_eq z n hz h x hx, chartLattice, I.comap_stabilizer_smul_std]

/-- `chartLattice I T h (n + 1) = (h g₀⁻¹ diag(1, ϖ^n)) · δ · std`. -/
theorem chartLattice_add_one
    (h : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))) (n : ℤ) :
    chartLattice I T h (n + 1) =
      toMatrixGL (h * (T.g₀⁻¹ * diagPow n)) • toMatrixGL (diagPow (F := F) 1) • I.std := by
  rw [chartLattice, diagPow_add, show h * (T.g₀⁻¹ * (diagPow n * diagPow 1)) =
    h * (T.g₀⁻¹ * diagPow n) * diagPow 1 by simp only [mul_assoc], map_mul, mul_smul]

/-- The classes of `chartLattice I T h n` and `chartLattice I T h (n + 1)` are adjacent. -/
theorem graph_adj_chartLattice
    (h : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))) (n : ℤ) :
    I.graph.Adj (LatticeClass.mk (chartLattice I T h n))
      (LatticeClass.mk (chartLattice I T h (n + 1))) := by
  rw [I.graph_adj]
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [chartLattice_add_one, chartLattice]
  exact smul_lt_of_lt I.maximalIdeal_smul_std_lt I.smul_std_lt _

/-- A presentation `v = h · z` of a vertex with `coord z = n`. -/
theorem exists_presentation (v : Vertex D) :
    ∃ p : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)) ×
      D.base.Apartment × ℤ, T.coord p.2.1 = p.2.2 ∧ p.1 • D.base.apartmentMap p.2.1 = v.val := by
  obtain ⟨h, z, hz, hv⟩ := v.2
  obtain ⟨n, hn⟩ := (T.isVertex_iff z).1 hv
  exact ⟨(h, z, n), hn, hz⟩

/-- A presentation `v = h · z` of a vertex with `coord z = n`, in unbundled form. -/
theorem exists_presentation' (v : Vertex D) :
    ∃ (h : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))
      (z : D.base.Apartment) (n : ℤ), T.coord z = n ∧ h • D.base.apartmentMap z = v.val := by
  obtain ⟨h, z, hz, hv⟩ := v.2
  obtain ⟨n, hn⟩ := (T.isVertex_iff z).1 hv
  exact ⟨h, z, n, hn, hz⟩

/-- The homothety class of lattices attached to a vertex. -/
def latticeClassOf (v : Vertex D) : LatticeClass F (Fin 2) :=
  LatticeClass.mk (chartLattice I T (exists_presentation T v).choose.1
    (exists_presentation T v).choose.2.2)

/-- The vertex facet `{v}`. -/
def vertexFacet (v : Vertex D) : BuildingFacet D.base.toValuationBuildingData :=
  ⟨{v.val}, v.2.isFacet_singleton _⟩

variable {T} in
/-- The parahoric of the vertex facet of `v = h · z`, `coord z = n`, is the stabilizer of
`chartLattice I T h n`. -/
theorem parahoric_vertexFacet_eq (v : Vertex D) {z : D.base.Apartment} {n : ℤ}
    (hz : T.coord z = n)
    {h : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))}
    (hv : h • D.base.apartmentMap z = v.val) :
    D.parahoric (vertexFacet v) =
      (MulAction.stabilizer (GL (Fin 2) F) (chartLattice I T h n)).comap
        (toMatrixGL (F := F) (N := 2)).toMonoidHom :=
  parahoric_eq_chartLattice I T hz h _
    (by rw [show (vertexFacet v).val = {v.val} from rfl, hv])

/-- The parahoric of the vertex facet of `v` for the presentation chosen in `latticeClassOf`. -/
theorem parahoric_vertexFacet_eq_latticeClassOf (v : Vertex D) :
    D.parahoric (vertexFacet v) =
      (MulAction.stabilizer (GL (Fin 2) F) (chartLattice I T (exists_presentation T v).choose.1
        (exists_presentation T v).choose.2.2)).comap
        (toMatrixGL (F := F) (N := 2)).toMonoidHom :=
  parahoric_vertexFacet_eq I v (exists_presentation T v).choose_spec.1
    (exists_presentation T v).choose_spec.2

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Pulling back subgroups along `G(F) ≅ GL_2(F)` is injective. -/
theorem comap_toMatrixGL_injective :
    Function.Injective (Subgroup.comap (toMatrixGL (F := F) (N := 2)).toMonoidHom) :=
  Subgroup.comap_injective (toMatrixGL (F := F) (N := 2)).surjective

variable {T} in
/-- Any presentation of a vertex computes its lattice class. -/
theorem latticeClassOf_eq (v : Vertex D) {z : D.base.Apartment} {n : ℤ} (hz : T.coord z = n)
    {h : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))}
    (hv : h • D.base.apartmentMap z = v.val) :
    latticeClassOf I T v = LatticeClass.mk (chartLattice I T h n) := by
  apply I.mk_eq_of_stabilizer_eq
  apply comap_toMatrixGL_injective
  rw [← parahoric_vertexFacet_eq_latticeClassOf, parahoric_vertexFacet_eq I v hz hv]

/-- `latticeClassOf` is equivariant: `Φ (g · v) = g · Φ v`. -/
theorem latticeClassOf_smul
    (g : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))
    (v w : Vertex D) (hw : w.val = g • v.val) :
    latticeClassOf I T w = toMatrixGL g • latticeClassOf I T v := by
  obtain ⟨h, z, n, hz, hv⟩ := exists_presentation' T v
  rw [latticeClassOf_eq I v hz hv, latticeClassOf_eq I w (h := g * h) hz
    (by rw [hw, ← hv, mul_smul]), LatticeClass.smul_mk, chartLattice, chartLattice, mul_assoc,
    map_mul, mul_smul]

/-- The parahoric of `{v}` is the stabilizer of any lattice in the class of `v`. -/
theorem parahoric_eq_stabilizer (v : Vertex D) (x : BuildingFacet D.base.toValuationBuildingData)
    (hx : x.val = {v.val}) (L : ValuationRingLattice F (Fin 2))
    (hL : latticeClassOf I T v = LatticeClass.mk L) :
    D.parahoric x = (MulAction.stabilizer (GL (Fin 2) F) L).comap
      (toMatrixGL (F := F) (N := 2)).toMonoidHom := by
  obtain ⟨h, z, n, hz, hv⟩ := exists_presentation' T v
  rw [latticeClassOf_eq I v hz hv, LatticeClass.mk_eq_mk_iff] at hL
  rw [parahoric_eq_chartLattice I T hz h x (by rw [hx, hv]), stabilizer_eq_of_homothetic hL]

/-- Distinct vertices have distinct lattice classes. Equal homothety classes give equal
representative-lattice stabilizers, hence equal vertex parahorics, and
`TreeChart.eq_of_parahoric_eq` then gives equality of the vertices. -/
theorem latticeClassOf_injective (hD : D.SatisfiesGroupAxioms) :
    Function.Injective (latticeClassOf I T) := by
  intro v w h
  have hv := parahoric_vertexFacet_eq_latticeClassOf I T v
  have hw := parahoric_vertexFacet_eq_latticeClassOf I T w
  unfold latticeClassOf at h
  rw [LatticeClass.mk_eq_mk_iff] at h
  rw [stabilizer_eq_of_homothetic h] at hv
  exact Subtype.ext (T.eq_of_parahoric_eq hD v.2 w.2 (vertexFacet v) (vertexFacet w) rfl rfl
    (hv.trans hw.symm))

/-- The vertex `h · z` for `coord z = n`. -/
def chartVertex (h : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))
    {z : D.base.Apartment} {n : ℤ} (hz : T.coord z = n) : Vertex D :=
  ⟨h • D.base.apartmentMap z, ⟨h, z, rfl, (T.isVertex_iff z).2 ⟨n, hz⟩⟩⟩

/-- The class of the vertex `h · z`, `coord z = n`. -/
theorem latticeClassOf_chartVertex
    (h : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))
    {z : D.base.Apartment} {n : ℤ} (hz : T.coord z = n) :
    latticeClassOf I T (chartVertex T h hz) = LatticeClass.mk (chartLattice I T h n) :=
  latticeClassOf_eq I _ hz rfl

/-- Every lattice class `[s · std]` is the class of the vertex `s g₀ · z` with `coord z = 0`. -/
theorem latticeClassOf_surjective : Function.Surjective (latticeClassOf I T) := by
  intro c
  obtain ⟨L, rfl⟩ := LatticeClass.mk_surjective c
  obtain ⟨s, rfl⟩ := I.exists_smul_std L
  obtain ⟨z, hz⟩ := T.coord_surjective ((0 : ℤ) : ℝ)
  refine ⟨chartVertex T (toMatrixGL.symm s * T.g₀) hz, ?_⟩
  rw [latticeClassOf_chartVertex, chartLattice, diagPow_zero, mul_one, mul_inv_cancel_right,
    MulEquiv.apply_symm_apply]

/-- The bijection from vertices to lattice classes. -/
def latticeClassEquiv (hD : D.SatisfiesGroupAxioms) : Vertex D ≃ LatticeClass F (Fin 2) :=
  Equiv.ofBijective (latticeClassOf I T)
    ⟨latticeClassOf_injective I T hD, latticeClassOf_surjective I T⟩

/-- Two vertices are adjacent in the chamber-vertex graph iff their lattice classes are adjacent:
a chamber has vertices `h · a`, `h · b` with consecutive coordinates, whose classes are
adjacent by `graph_adj_chartLattice`; conversely an adjacent pair of classes is a translate of
`([std], [δ std])` and is the class of the vertices of a chamber. -/
theorem chamberVertexGraph_adj_iff (hD : D.SatisfiesGroupAxioms) (v w : Vertex D) :
    D.base.toValuationBuildingData.chamberVertexGraph.Adj v w ↔
      I.graph.Adj (latticeClassOf I T v) (latticeClassOf I T w) := by
  constructor
  · rintro ⟨hne, C, hC, hv, hw⟩
    obtain ⟨h, a, b, n, ha, hb, hCv⟩ := T.exists_buildingFacetVertices_eq_of_isChamber hD C hC
    rw [hCv] at hv hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    have hb' : T.coord b = ((n + 1 : ℤ) : ℝ) := by rw [hb]; norm_cast
    have hadj := graph_adj_chartLattice I T h n
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact absurd (Subtype.ext (hv.trans hw.symm)) hne
    · rw [latticeClassOf_eq I v ha hv.symm, latticeClassOf_eq I w hb' hw.symm]
      exact hadj
    · rw [latticeClassOf_eq I v hb' hv.symm, latticeClassOf_eq I w ha hw.symm]
      exact hadj.symm
    · exact absurd (Subtype.ext (hv.trans hw.symm)) hne
  · intro hadj
    have hne : v ≠ w := fun e => hadj.ne (congrArg (latticeClassOf I T) e)
    obtain ⟨L, L', hL, hL', h1, h2⟩ := (I.graph_adj _ _).1 hadj
    obtain ⟨g, rfl, rfl⟩ := I.exists_smul_std_pair L L' h1 h2
    obtain ⟨a, ha⟩ := T.coord_surjective ((0 : ℤ) : ℝ)
    obtain ⟨b, hb⟩ := T.coord_surjective (((0 : ℤ) : ℝ) + 1)
    have hb' : T.coord b = ((0 + 1 : ℤ) : ℝ) := by rw [hb]; norm_num
    obtain ⟨C, hC, hCv⟩ := T.exists_isChamber_buildingFacetVertices_eq hD
      (toMatrixGL.symm g * T.g₀) 0 ha hb
    have hva : chartVertex T (toMatrixGL.symm g * T.g₀) ha = v := by
      apply latticeClassOf_injective I T hD
      rw [latticeClassOf_chartVertex, hL, chartLattice, diagPow_zero, mul_one,
        mul_inv_cancel_right, MulEquiv.apply_symm_apply]
    have hvb : chartVertex T (toMatrixGL.symm g * T.g₀) hb' = w := by
      apply latticeClassOf_injective I T hD
      rw [latticeClassOf_chartVertex, hL', chartLattice_add_one, diagPow_zero, mul_one,
        mul_inv_cancel_right, MulEquiv.apply_symm_apply]
    refine ⟨hne, C, hC, ?_, ?_⟩
    · rw [hCv, ← hva]
      exact Or.inl rfl
    · rw [hCv, ← hvb]
      exact Or.inr rfl

/-! ### The two comparisons for given lattice facts -/

include I T in
/-- The body of `GeneralLinearTwoTreeStatement` for given lattice facts `I` and chart `T`. -/
theorem treeStatement_of_input (hD : D.SatisfiesGroupAxioms) :
    let B := D.base.toValuationBuildingData
    let Γ := B.chamberVertexGraph
    Γ.IsTree ∧
      (∀ v, (Γ.neighborSet v).encard = ((Nat.card 𝓀[F] + 1 : ℕ) : ℕ∞)) ∧
      ∀ C : BuildingFacet B, B.IsChamber C.val →
        ∃ v w, B.buildingFacetVertices C = {v.val, w.val} ∧ Γ.Adj v w := by
  intro B Γ
  let Φ := latticeClassEquiv I T hD
  let e : Γ ≃g I.graph := ⟨Φ, fun {v w} => (chamberVertexGraph_adj_iff I T hD v w).symm⟩
  refine ⟨e.isTree_iff.2 I.isTree, fun v => ?_, fun C hC => ?_⟩
  · have himg : Φ '' Γ.neighborSet v = I.graph.neighborSet (Φ v) := by
      ext c
      obtain ⟨w, rfl⟩ := Φ.surjective c
      rw [Set.mem_image, SimpleGraph.mem_neighborSet]
      constructor
      · rintro ⟨w', hw', hw'w⟩
        rw [← hw'w]
        exact (chamberVertexGraph_adj_iff I T hD v w').1 hw'
      · intro hw
        exact ⟨w, (chamberVertexGraph_adj_iff I T hD v w).2 hw, rfl⟩
    rw [← I.encard_neighborSet (Φ v), ← himg, Φ.injective.injOn.encard_image]
  · obtain ⟨h, a, b, n, ha, hb, hCv⟩ := T.exists_buildingFacetVertices_eq_of_isChamber hD C hC
    have hb' : T.coord b = ((n + 1 : ℤ) : ℝ) := by rw [hb]; norm_cast
    refine ⟨chartVertex T h ha, chartVertex T h hb', hCv, ?_, C, hC, ?_, ?_⟩
    · intro e
      have hab : a = b := TreeChart.apartmentMap_injective (MulAction.injective h
        (congrArg Subtype.val e))
      rw [hab, hb] at ha
      linarith
    · rw [hCv]
      exact Or.inl rfl
    · rw [hCv]
      exact Or.inr rfl

include I T in
/-- The body of `GeneralLinearTwoLatticeClassStatement` for given lattice facts `I` and chart
`T`. -/
theorem latticeClassStatement_of_input (hD : D.SatisfiesGroupAxioms) :
    let B := D.base.toValuationBuildingData
    let ρ : rationalPoints (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)) →*
        GL (Fin 2) F :=
      (GeneralLinear.rationalPointsEquiv 2 (CommRingCat.of F)).toMonoidHom
    ∃ Φ : {y : B.ReducedBuilding // B.IsVertex y} ≃ LatticeClass F (Fin 2),
      (∀ g (v w : {y : B.ReducedBuilding // B.IsVertex y}),
        w.val = g • v.val → Φ w = ρ g • Φ v) ∧
      (∀ v w, B.chamberVertexGraph.Adj v w ↔
        ∃ L L' : ValuationRingLattice F (Fin 2), Φ v = LatticeClass.mk L ∧
          Φ w = LatticeClass.mk L' ∧
          IsLocalRing.maximalIdeal 𝒪[F] • L.carrier < L'.carrier ∧ L'.carrier < L.carrier) ∧
      ∀ (v : {y : B.ReducedBuilding // B.IsVertex y}) (x : BuildingFacet B), x.val = {v.val} →
        ∀ L : ValuationRingLattice F (Fin 2), Φ v = LatticeClass.mk L →
          D.parahoric x = (MulAction.stabilizer (GL (Fin 2) F) L).comap ρ := by
  intro B ρ
  refine ⟨latticeClassEquiv I T hD, fun g v w hw => latticeClassOf_smul I T g v w hw,
    fun v w => ?_, fun v x hx L hL => parahoric_eq_stabilizer I T v x hx L hL⟩
  rw [chamberVertexGraph_adj_iff I T hD v w, I.graph_adj]
  rfl

end GeneralLinearTree

end Langlands.Geometry.Building
