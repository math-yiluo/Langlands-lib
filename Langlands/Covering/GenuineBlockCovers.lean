import Langlands.Covering.GenuineLeviAutomorphicForms
import Langlands.Automorphic.BlockShapeSingleCut

/-!
# Block covers inside the preimage of a block Levi subgroup

Let `p : E →* GL_r(𝔸_K)` be a group homomorphism and `B` an ordered block shape
`r = r₁ + ⋯ + r_k`, with Levi subgroup `M = GL_{r₁} × ⋯ × GL_{r_k}` and preimage
`M̃ = coveredLevi p B`. This module defines, inside `M̃`:

* the block coordinates `coveredLeviCoordinates p B : M̃ →* M(𝔸)`;
* for each block `i`, the preimage `coveredBlock p B i` of the `i`-th block `GL_{r_i}(𝔸)`,
  embedded with the other blocks equal to `1`, and its projection
  `coveredBlockProjection p B i` to `GL_{r_i}(𝔸)`; it is an open map when `p` is;
* the restrictions of a coefficient embedding and of a lift of the rational points to the
  blocks;
* for `n : ℕ`, the preimages `GL̃^{(n)}_{r_i}(𝔸)` and `M̃^{(n)}(𝔸)` of the elements whose block
  determinants are `n`-th powers of ideles, and the subgroups
  `H_i = GL_{r_i}(K) GL̃^{(n)}_{r_i}(𝔸)` and `H = M(K) M̃^{(n)}(𝔸)` of Takeda;
* the ordered product `(h_i)_i ↦ h₁ ⋯ h_k` from `∏ H_i` to `H`.

The blocks of `M̃` need not commute with each other, so the ordered product is only a map of
sets in this generality.
-/

noncomputable section

universe u v w

open Filter Topology Langlands.Global
open Langlands.GeneralLinear (BlockShape)
open Langlands.Automorphic (blockShapeSingleEmbedding)

namespace Langlands.Covering.GenuineAutomorphic

section Embedding

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} (B : BlockShape r)

private theorem leviEmbedding_map' {A C : Type u} [CommRing A] [CommRing C] (f : A →+* C)
    (m : B.Levi A) :
    Matrix.GeneralLinearGroup.map f (B.leviEmbedding A m) =
      B.leviEmbedding C (fun j => Matrix.GeneralLinearGroup.map f (m j)) := by
  apply Units.ext
  change ((Matrix.blockDiagonal' (fun j => (m j).val)).map f).submatrix
    B.indexEquiv.symm B.indexEquiv.symm =
    (Matrix.blockDiagonal' (fun j => ((Matrix.GeneralLinearGroup.map f) (m j)).val)).submatrix
      B.indexEquiv.symm B.indexEquiv.symm
  rw [Matrix.blockDiagonal'_map _ _ (map_zero f)]
  rfl

/-- The block embedding commutes with the diagonal embedding of the rational points. -/
theorem rational_blockShapeSingleEmbedding (i : Fin B.length) (γ : RationalGL K (B.size i)) :
    AdelicGL.rational K r (blockShapeSingleEmbedding B K i γ) =
      blockShapeSingleEmbedding B (Adeles K) i (AdelicGL.rational K (B.size i) γ) := by
  change Matrix.GeneralLinearGroup.map _ (B.leviEmbedding K (Pi.mulSingle i γ)) =
    B.leviEmbedding _ (Pi.mulSingle i (Matrix.GeneralLinearGroup.map _ γ))
  rw [leviEmbedding_map' B]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Pi.mulSingle_eq_same]
  · simp only [Pi.mulSingle_eq_of_ne hj, map_one]

theorem blockShapeSingleEmbedding_injective (A : Type u) [CommRing A] (i : Fin B.length) :
    Function.Injective (blockShapeSingleEmbedding B A i) :=
  (B.leviEmbedding_injective A).comp
    (Pi.mulSingle_injective (M := fun j => Langlands.GeneralLinear (B.size j) A) i)

theorem continuous_blockShapeSingleEmbedding (i : Fin B.length) :
    Continuous (blockShapeSingleEmbedding B (Adeles K) i) :=
  (B.leviEmbeddingContinuous (Adeles K)).continuous.comp
    (continuous_mulSingle (A := fun j => AdelicGL K (B.size j)) i)

end Embedding

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E]
  (p : E →* AdelicGL K r) (B : BlockShape r)

section Blocks

/-- The block coordinates of an element of `M̃`: the diagonal blocks of its image in `M(𝔸)`. -/
def coveredLeviCoordinates : coveredLevi p B →* B.Levi (Adeles K) :=
  (B.leviEquiv (Adeles K)).symm.toMonoidHom.comp
    ((coveredLeviProjection p B).codRestrict _ (coveredLeviProjection_mem p B))

omit [TopologicalSpace E] in
theorem coveredLeviCoordinates_apply (m : coveredLevi p B) (j : Fin B.length)
    (a b : Fin (B.size j)) :
    coveredLeviCoordinates p B m j a b = p m (B.index j a) (B.index j b) :=
  rfl

omit [TopologicalSpace E] in
/-- The block diagonal matrix of the block coordinates is the image in `GL_r(𝔸)`. -/
theorem leviEmbedding_coveredLeviCoordinates (m : coveredLevi p B) :
    B.leviEmbedding (Adeles K) (coveredLeviCoordinates p B m) = p m :=
  congrArg Subtype.val ((B.leviEquiv (Adeles K)).apply_symm_apply ⟨p m, m.property⟩)

/-- The preimage `GL̃_{r_i}(𝔸)` in `M̃` of the `i`-th block `GL_{r_i}(𝔸)`, embedded with the
other blocks equal to `1`. -/
def coveredBlock (i : Fin B.length) : Subgroup (coveredLevi p B) :=
  (MonoidHom.mulSingle (fun j => AdelicGL K (B.size j)) i).range.comap
    (coveredLeviCoordinates p B)

/-- The projection of `GL̃_{r_i}(𝔸)` to `GL_{r_i}(𝔸)`: the `i`-th block coordinate. -/
def coveredBlockProjection (i : Fin B.length) : coveredBlock p B i →* AdelicGL K (B.size i) :=
  (Pi.evalMonoidHom (fun j => AdelicGL K (B.size j)) i).comp
    ((coveredLeviCoordinates p B).comp (coveredBlock p B i).subtype)

variable {p B}

omit [TopologicalSpace E] in
/-- The block coordinates of an element of `GL̃_{r_i}(𝔸)` are trivial outside the block `i`. -/
theorem coveredLeviCoordinates_coveredBlock {i : Fin B.length} (x : coveredBlock p B i) :
    coveredLeviCoordinates p B x = Pi.mulSingle i (coveredBlockProjection p B i x) := by
  obtain ⟨g, hg⟩ := x.property
  change _ = Pi.mulSingle (M := fun j => AdelicGL K (B.size j)) i
    (coveredLeviCoordinates p B x i)
  rw [← hg, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]

omit [TopologicalSpace E] in
/-- The image in `GL_r(𝔸)` of an element of `GL̃_{r_i}(𝔸)` is the block embedding of its
projection. -/
theorem blockShapeSingleEmbedding_coveredBlockProjection {i : Fin B.length}
    (x : coveredBlock p B i) :
    blockShapeSingleEmbedding B (Adeles K) i (coveredBlockProjection p B i x) =
      p ((x : coveredLevi p B) : E) := by
  change B.leviEmbedding (Adeles K) (Pi.mulSingle i _) = _
  rw [← coveredLeviCoordinates_coveredBlock, leviEmbedding_coveredLeviCoordinates]

omit [TopologicalSpace E] in
/-- An element of `M̃` lies in `GL̃_{r_i}(𝔸)` exactly when its image is in the `i`-th block. -/
theorem mem_coveredBlock_iff {i : Fin B.length} (m : coveredLevi p B) :
    m ∈ coveredBlock p B i ↔
      ∃ g : AdelicGL K (B.size i), blockShapeSingleEmbedding B (Adeles K) i g = p m := by
  constructor
  · intro hm
    exact ⟨coveredBlockProjection p B i ⟨m, hm⟩,
      blockShapeSingleEmbedding_coveredBlockProjection ⟨m, hm⟩⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, B.leviEmbedding_injective (Adeles K) ?_⟩
    rw [leviEmbedding_coveredLeviCoordinates, MonoidHom.mulSingle_apply]
    exact hg

/-- The projection of `GL̃_{r_i}(𝔸)` to `GL_{r_i}(𝔸)` is an open map when `p` is. -/
theorem coveredBlockProjection_isOpenMap (hp : IsOpenMap p) (i : Fin B.length) :
    IsOpenMap (coveredBlockProjection p B i) := by
  intro U hU
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp ht
  have himage : coveredBlockProjection p B i ''
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' W : Set (coveredLevi p B))) =
        blockShapeSingleEmbedding B (Adeles K) i ⁻¹' (p '' W) := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨((x : coveredLevi p B) : E), hx, (blockShapeSingleEmbedding_coveredBlockProjection x).symm⟩
    · rintro ⟨w, hw, hwg⟩
      have hwM : w ∈ coveredLevi p B := by
        rw [mem_coveredLevi_iff, hwg]
        exact ⟨Pi.mulSingle i g, rfl⟩
      have hwB : (⟨w, hwM⟩ : coveredLevi p B) ∈ coveredBlock p B i :=
        (mem_coveredBlock_iff _).mpr ⟨g, hwg.symm⟩
      refine ⟨⟨⟨w, hwM⟩, hwB⟩, hw, ?_⟩
      apply blockShapeSingleEmbedding_injective B (Adeles K) i
      rw [blockShapeSingleEmbedding_coveredBlockProjection]
      exact hwg
  rw [himage]
  exact (hp W hW).preimage (continuous_blockShapeSingleEmbedding B i)

variable (p B)

/-- A coefficient embedding into the kernel of `p`, viewed as an embedding into `GL̃_{r_i}(𝔸)`. -/
def coveredBlockCoefficient {A : Type w} [Group A] (ι : A →* E) (hι : ∀ a, p (ι a) = 1)
    (i : Fin B.length) : A →* coveredBlock p B i :=
  (coveredLeviCoefficient p B ι hι).codRestrict (coveredBlock p B i) fun a =>
    (mem_coveredBlock_iff _).mpr ⟨1, by
      rw [map_one]
      exact (hι a).symm⟩

omit [TopologicalSpace E] in
@[simp]
theorem coe_coveredBlockCoefficient {A : Type w} [Group A] (ι : A →* E) (hι : ∀ a, p (ι a) = 1)
    (i : Fin B.length) (a : A) :
    ((coveredBlockCoefficient p B ι hι i a : coveredLevi p B) : E) = ι a :=
  rfl

omit [TopologicalSpace E] in
theorem coveredBlockProjection_coveredBlockCoefficient {A : Type w} [Group A] (ι : A →* E)
    (hι : ∀ a, p (ι a) = 1) (i : Fin B.length) (a : A) :
    coveredBlockProjection p B i (coveredBlockCoefficient p B ι hι i a) = 1 := by
  apply blockShapeSingleEmbedding_injective B (Adeles K) i
  rw [blockShapeSingleEmbedding_coveredBlockProjection, coe_coveredBlockCoefficient, hι a,
    map_one]

/-- The rational points of the `i`-th block, embedded in the rational Levi. -/
def rationalBlockInclusion (i : Fin B.length) : RationalGL K (B.size i) →* B.leviSubgroup K :=
  (blockShapeSingleEmbedding B K i).codRestrict (B.leviSubgroup K) fun γ => ⟨Pi.mulSingle i γ, rfl⟩

/-- A lift `s` of the rational points restricts to a lift of the rational points of the `i`-th
block into `GL̃_{r_i}(𝔸)`. -/
def coveredBlockRationalLift (s : RationalGL K r →* E) (hs : p.comp s = AdelicGL.rational K r)
    (i : Fin B.length) : RationalGL K (B.size i) →* coveredBlock p B i :=
  ((coveredLeviRationalLift p B s hs).comp (rationalBlockInclusion B i)).codRestrict
    (coveredBlock p B i) fun γ => (mem_coveredBlock_iff _).mpr
      ⟨AdelicGL.rational K (B.size i) γ, by
        rw [← rational_blockShapeSingleEmbedding]
        exact (DFunLike.congr_fun hs _).symm⟩

omit [TopologicalSpace E] in
@[simp]
theorem coe_coveredBlockRationalLift (s : RationalGL K r →* E)
    (hs : p.comp s = AdelicGL.rational K r) (i : Fin B.length) (γ : RationalGL K (B.size i)) :
    ((coveredBlockRationalLift p B s hs i γ : coveredLevi p B) : E) =
      s (blockShapeSingleEmbedding B K i γ) :=
  rfl

omit [TopologicalSpace E] in
/-- The restricted lift is a lift of the rational points of the block. -/
theorem coveredBlockProjection_comp_rationalLift (s : RationalGL K r →* E)
    (hs : p.comp s = AdelicGL.rational K r) (i : Fin B.length) :
    (coveredBlockProjection p B i).comp (coveredBlockRationalLift p B s hs i) =
      AdelicGL.rational K (B.size i) := by
  ext1 γ
  apply blockShapeSingleEmbedding_injective B (Adeles K) i
  rw [MonoidHom.comp_apply, blockShapeSingleEmbedding_coveredBlockProjection,
    coe_coveredBlockRationalLift, ← rational_blockShapeSingleEmbedding]
  exact DFunLike.congr_fun hs _

end Blocks

section PowerSubgroups

variable (n : ℕ)

/-- `GL̃^{(n)}_{r_i}(𝔸)`: the elements of `GL̃_{r_i}(𝔸)` whose determinant is an `n`-th power
of an idele. -/
def coveredBlockPowerSubgroup (i : Fin B.length) : Subgroup (coveredBlock p B i) :=
  (powMonoidHom (α := Ideles K) n).range.comap
    (Matrix.GeneralLinearGroup.det.comp (coveredBlockProjection p B i))

/-- Takeda's `H_i = GL_{r_i}(K) GL̃^{(n)}_{r_i}(𝔸)`: the subgroup of `GL̃_{r_i}(𝔸)` generated by
the lifted rational points of the block and `GL̃^{(n)}_{r_i}(𝔸)`. -/
def coveredBlockRationalPowerSubgroup (s : RationalGL K r →* E)
    (hs : p.comp s = AdelicGL.rational K r) (i : Fin B.length) : Subgroup (coveredBlock p B i) :=
  (coveredBlockRationalLift p B s hs i).range ⊔ coveredBlockPowerSubgroup p B n i

/-- `M̃^{(n)}(𝔸)`: the elements of `M̃` all of whose block determinants are `n`-th powers of
ideles. -/
def coveredLeviPowerSubgroup : Subgroup (coveredLevi p B) :=
  ⨅ j : Fin B.length, (powMonoidHom (α := Ideles K) n).range.comap
    (Matrix.GeneralLinearGroup.det.comp
      ((Pi.evalMonoidHom (fun j => AdelicGL K (B.size j)) j).comp (coveredLeviCoordinates p B)))

/-- Takeda's `H = M(K) M̃^{(n)}(𝔸)`: the subgroup of `M̃` generated by the lifted rational Levi
and `M̃^{(n)}(𝔸)`. -/
def coveredLeviRationalPowerSubgroup (s : RationalGL K r →* E)
    (hs : p.comp s = AdelicGL.rational K r) : Subgroup (coveredLevi p B) :=
  (coveredLeviRationalLift p B s hs).range ⊔ coveredLeviPowerSubgroup p B n

variable {p B n}

omit [TopologicalSpace E] in
theorem mem_coveredLeviPowerSubgroup_iff (m : coveredLevi p B) :
    m ∈ coveredLeviPowerSubgroup p B n ↔
      ∀ j : Fin B.length, Matrix.GeneralLinearGroup.det (coveredLeviCoordinates p B m j) ∈
        (powMonoidHom (α := Ideles K) n).range := by
  simp only [coveredLeviPowerSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap,
    MonoidHom.comp_apply, Pi.evalMonoidHom_apply]

omit [TopologicalSpace E] in
/-- `GL̃^{(n)}_{r_i}(𝔸)` lies in `M̃^{(n)}(𝔸)`. -/
theorem coveredBlockPowerSubgroup_le (i : Fin B.length) :
    (coveredBlockPowerSubgroup p B n i).map (coveredBlock p B i).subtype ≤
      coveredLeviPowerSubgroup p B n := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_coveredLeviPowerSubgroup_iff]
  intro j
  change Matrix.GeneralLinearGroup.det
    (coveredLeviCoordinates p B (x : coveredLevi p B) j) ∈ _
  rw [coveredLeviCoordinates_coveredBlock]
  by_cases hj : j = i
  · subst j
    rw [Pi.mulSingle_eq_same]
    exact hx
  · rw [Pi.mulSingle_eq_of_ne hj, map_one]
    exact one_mem _

omit [TopologicalSpace E] in
/-- `H_i` lies in `H`. -/
theorem coveredBlockRationalPowerSubgroup_le (s : RationalGL K r →* E)
    (hs : p.comp s = AdelicGL.rational K r) (i : Fin B.length) :
    (coveredBlockRationalPowerSubgroup p B n s hs i).map (coveredBlock p B i).subtype ≤
      coveredLeviRationalPowerSubgroup p B n s hs := by
  rw [coveredBlockRationalPowerSubgroup, Subgroup.map_sup]
  refine sup_le ?_ ((coveredBlockPowerSubgroup_le i).trans le_sup_right)
  rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
  exact le_sup_left (a := (coveredLeviRationalLift p B s hs).range)
    ⟨rationalBlockInclusion B i γ, rfl⟩

omit [TopologicalSpace E] in
theorem coe_mem_coveredLeviRationalPowerSubgroup (s : RationalGL K r →* E)
    (hs : p.comp s = AdelicGL.rational K r) {i : Fin B.length}
    (h : coveredBlockRationalPowerSubgroup p B n s hs i) :
    ((h : coveredBlock p B i) : coveredLevi p B) ∈ coveredLeviRationalPowerSubgroup p B n s hs :=
  coveredBlockRationalPowerSubgroup_le s hs i ⟨h, h.property, rfl⟩

variable (p B n)

/-- The ordered product `(h_i)_i ↦ h₁ ⋯ h_k` from `∏_i H_i` to `H`. -/
def coveredBlockProduct (s : RationalGL K r →* E) (hs : p.comp s = AdelicGL.rational K r)
    (h : ∀ i : Fin B.length, coveredBlockRationalPowerSubgroup p B n s hs i) :
    coveredLeviRationalPowerSubgroup p B n s hs :=
  ⟨(List.ofFn fun i => ((h i : coveredBlock p B i) : coveredLevi p B)).prod, by
    refine (coveredLeviRationalPowerSubgroup p B n s hs).list_prod_mem ?_
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact coe_mem_coveredLeviRationalPowerSubgroup s hs (h i)⟩

omit [TopologicalSpace E] in
theorem coe_coveredBlockProduct (s : RationalGL K r →* E) (hs : p.comp s = AdelicGL.rational K r)
    (h : ∀ i : Fin B.length, coveredBlockRationalPowerSubgroup p B n s hs i) :
    (coveredBlockProduct p B n s hs h : coveredLevi p B) =
      (List.ofFn fun i => ((h i : coveredBlock p B i) : coveredLevi p B)).prod :=
  rfl

end PowerSubgroups

end Langlands.Covering.GenuineAutomorphic
