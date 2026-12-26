import Langlands.Endoscopy.Weighted.LeadingChambersFan
import Langlands.Endoscopy.Weighted.FacetLowerSum
import Langlands.Endoscopy.Weighted.FacetLeviSlice
import Langlands.Endoscopy.Weighted.FacetProjection
import Batteries.Tactic.OpenPrivate

/-! # Embeddings of apartments by Levi–Weyl elements

An automorphism of the character lattice acts on `V` through `e`; an element of the Weyl group
of `R` carrying the fixed apartment of one transport into that of another gives an isometric
embedding (`weylEmbedding`), and for an element of the Weyl group of `S` this embedding is the
identity on the flat of `S` (`fixesFlat_weylEmbedding`). -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard GMFamily
open scoped RealInnerProductSpace TensorProduct

universe i x y r w
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum.{i,x,y}} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- Base change to `ℚ` of a composite of lattice automorphisms. -/
theorem baseChange_apply_baseChange (f g : D.X ≃ₗ[ℤ] D.X) (z : D.XQ) :
    g.baseChange ℤ ℚ _ _ (f.baseChange ℤ ℚ _ _ z) = (f.trans g).baseChange ℤ ℚ _ _ z := by
  induction z using TensorProduct.inductionOn with
  | tmul q χ => simp [LinearEquiv.baseChange_tmul]
  | add z z' hz hz' => simp only [map_add, hz, hz']

open private Langlands.Endoscopy.Weighted.Facet.Transport.act from
  Langlands.Endoscopy.Weighted.FacetProjection

/-- The action of an automorphism of the character lattice on `V`, by the transpose of its
inverse. -/
def latticeAct (e : V ≃ₗ[ℝ] RealCocharacters D) (a : D.X ≃ₗ[ℤ] D.X) : V ≃ₗ[ℝ] V :=
  Langlands.Endoscopy.Weighted.Facet.Transport.act e a

theorem latticeAct_apply (a : D.X ≃ₗ[ℤ] D.X) (v : V) :
    latticeAct e a v = e.symm (LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _) (e v)) := rfl

theorem apply_latticeAct (a : D.X ≃ₗ[ℤ] D.X) (v : V) (z : D.XQ) :
    e (latticeAct e a v) z = e v ((a.baseChange ℤ ℚ _ _).symm z) := by
  simp [latticeAct_apply]

/-- Evaluation of the characters at a vector of the flat of `S` is invariant under the Weyl group
of `S`: each reflection in a root of `S` changes a character by a multiple of that root, which
vanishes on the flat. -/
theorem apply_leviWeyl {S : Set D.I} {v : V} (hv : v ∈ geometricFlat e S)
    {a : D.X ≃ₗ[ℤ] D.X} (ha : a ∈ leviWeyl D S) (z : D.XQ) :
    e v (a.baseChange ℤ ℚ _ _ z) = e v z := by
  let G : Subgroup (D.X ≃ₗ[ℤ] D.X) :=
    { carrier := {c | ∀ χ : D.X, e v (ratMap D.X (c χ)) = e v (ratMap D.X χ)}
      mul_mem' := fun {c d} hc hd χ => by
        change e v (ratMap D.X (c (d χ))) = _
        rw [hc, hd]
      one_mem' := fun χ => rfl
      inv_mem' := fun {c} hc χ => by
        have h := hc (c⁻¹ χ)
        change e v (ratMap D.X (c (c.symm χ))) = e v (ratMap D.X (c.symm χ)) at h
        rw [LinearEquiv.apply_symm_apply] at h
        exact h.symm }
  have hS : D.datum.reflection '' S ⊆ G := by
    rintro _ ⟨α, hα, rfl⟩ χ
    have h0 : e v (ratMap D.X (D.datum.root α)) = 0 := hv _ ⟨α, hα, rfl⟩
    change e v (ratMap D.X (D.datum.reflection α χ)) = _
    rw [RootPairing.reflection_apply, map_sub, map_zsmul, map_sub, map_zsmul, h0, smul_zero,
      sub_zero]
  have haG : a ∈ G := (Subgroup.closure_le G).mpr hS ha
  induction z using TensorProduct.inductionOn with
  | tmul q χ =>
    have h1 : ∀ ψ : D.X, (q ⊗ₜ[ℤ] ψ : D.XQ) = q • ratMap D.X ψ := fun ψ => by
      simp [ratMap, TensorProduct.smul_tmul']
    rw [LinearEquiv.baseChange_tmul, h1, h1, map_smul, map_smul, haG χ]
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- A Levi–Weyl element of `S` fixes the flat of `S`. -/
theorem latticeAct_eq_self {S : Set D.I} {v : V} (hv : v ∈ geometricFlat e S)
    {a : D.X ≃ₗ[ℤ] D.X} (ha : a ∈ leviWeyl D S) : latticeAct e a v = v := by
  apply e.injective
  refine LinearMap.ext fun z => ?_
  rw [apply_latticeAct]
  have h := apply_leviWeyl hv ha ((a.baseChange ℤ ℚ _ _).symm z)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

variable {R S T : Set D.I} {k : Type r} [Field k]

/-- Twisting a transport by the Weyl group of `S` does not change its flat of `S`. -/
theorem flat_eq_of_leviWeyl {t s : Transport R k}
    (hts : ∀ τ, (t.weight τ).symm.trans (s.weight τ) ∈ leviWeyl D S) :
    s.flat e S = t.flat e S := by
  ext v
  change (v ∈ geometricFlat e S ∧ ∀ τ z, e v ((s.weight τ).baseChange ℤ ℚ _ _ z) = e v z) ↔
    (v ∈ geometricFlat e S ∧ ∀ τ z, e v ((t.weight τ).baseChange ℤ ℚ _ _ z) = e v z)
  refine and_congr_right fun hv => forall_congr' fun τ => forall_congr' fun z => ?_
  have hc := apply_leviWeyl hv (hts τ) ((t.weight τ).baseChange ℤ ℚ _ _ z)
  rw [baseChange_apply_baseChange,
    show (t.weight τ).trans ((t.weight τ).symm.trans (s.weight τ)) = s.weight τ from
      LinearEquiv.ext fun χ => by simp] at hc
  rw [hc]

section Embedding

variable {t : Transport R k} {u : Transport T k} {a : D.X ≃ₗ[ℤ] D.X}

/-- The isometric embedding of the fixed apartment of `u` into that of `t` given by a Levi–Weyl
element of `R` which carries the one into the other. It is isometric because the metric is
invariant under the Weyl group of `R`. -/
def weylEmbedding (ht : t.Invariant e) (haR : a ∈ leviWeyl D R)
    (hmaps : ∀ v ∈ u.flat e ∅, latticeAct e a v ∈ t.flat e ∅) :
    u.flat e ∅ →ₗᵢ[ℝ] t.flat e ∅ where
  toLinearMap := LinearMap.codRestrict (t.flat e ∅)
    ((latticeAct e a).toLinearMap.comp (u.flat e ∅).subtype) fun v => hmaps v.val v.property
  norm_map' v := ht.weyl a haR v.val

theorem weylEmbedding_apply (ht : t.Invariant e) (haR : a ∈ leviWeyl D R)
    (hmaps : ∀ v ∈ u.flat e ∅, latticeAct e a v ∈ t.flat e ∅) (v : u.flat e ∅) :
    (weylEmbedding ht haR hmaps v).val = latticeAct e a v.val := rfl

/-- If `u` is the restriction of a twist `s` of `t` by the Weyl group of `S`, then the embedding
given by a Levi–Weyl element of `S` fixes the flat of `S`. -/
theorem fixesFlat_weylEmbedding [FiniteDimensional ℝ V] {s : Transport R k} (hT : T ⊆ R)
    (hs : s.Restricts u hT) (hts : ∀ τ, (t.weight τ).symm.trans (s.weight τ) ∈ leviWeyl D S)
    (hSR : S ⊆ R) (ht : t.Invariant e) (haS : a ∈ leviWeyl D S)
    (hmaps : ∀ v ∈ u.flat e ∅, latticeAct e a v ∈ t.flat e ∅) :
    FixesFlat t S u e (weylEmbedding ht (leviWeyl_mono hSR haS) hmaps) := by
  intro x
  have hx : x.val ∈ u.flat e (S ∩ T) := by
    have hxs : x.val ∈ s.flat e S := by
      rw [flat_eq_of_leviWeyl (s := s) hts]
      exact x.property
    rw [hs.flat_eq]
    exact s.flat_anti e Set.inter_subset_left hxs
  refine ⟨⟨x.val, hx⟩, rfl, ?_⟩
  apply Subtype.ext
  exact latticeAct_eq_self (show x.val ∈ geometricFlat e S from x.property.1) haS

/-- The base change of a lattice automorphism sends the image of a character to the image of its
transform. -/
theorem baseChange_ratMap (a : D.X ≃ₗ[ℤ] D.X) (χ : D.X) :
    a.baseChange ℤ ℚ _ _ (ratMap D.X χ) = ratMap D.X (a χ) := by
  simp [ratMap, LinearEquiv.baseChange_tmul]

/-- The embedding given by a Levi–Weyl element carries the root vector of a root `j` of `u` to the
root vector of its transform `j'` in `t`, for the pairing with the image. -/
theorem inner_rootVector_weylEmbedding [FiniteDimensional ℝ V] (ht : t.Invariant e)
    (haR : a ∈ leviWeyl D R) (hmaps : ∀ v ∈ u.flat e ∅, latticeAct e a v ∈ t.flat e ∅)
    {j j' : D.I} (hj : a (D.datum.root j) = D.datum.root j') (v : u.flat e ∅) :
    ⟪t.rootVector e j', weylEmbedding ht haR hmaps v⟫ = ⟪u.rootVector e j, v⟫ := by
  rw [Transport.inner_rootVector, Transport.inner_rootVector, weylEmbedding_apply,
    apply_latticeAct]
  congr 1
  rw [LinearEquiv.symm_apply_eq, baseChange_ratMap, hj]

end Embedding

end Langlands.Endoscopy.Weighted.Facet
