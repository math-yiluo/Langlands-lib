import Langlands.Stabilization.Geometric.StableLeviCuspidal
import Langlands.Stabilization.Geometric.TwoPlaceEpsilon

/-! # The stable epsilon maps on simultaneous two-place restrictions -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests LeviMeasuredPlaces
attribute [local instance] FullTestProducts.points_nonempty

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ξ : Z.Character} (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (K₀ : ArchCompact Z V) (φ : V → HaarFrame.{u}) (hξ : ξ.IsUnitary) (U : HaarFamily Z V)
    (J : ∀ i, Submodule ℂ (Factors ξ K₀ i)) {ζ : W.Character}
    (K : ArchCompact W V) (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary)
    (P : HaarFamily W V) (l : GlobalLeviEmbedding M G) (s : Finset V)

local notation "H" => heckeProducts ξ hV K₀
local notation "σ" => U.transfer K₀ φ hξ
local notation "D" => measuredPlaces K frame hζ
local notation "O" => P.fibreTests K frame hζ
local notation "R" => P.fibreRows K frame hζ

variable (b : ∀ i, Factors ξ K₀ i →ₗ[ℂ] (P.fibreTests K frame hζ i).Q)
    (hb : ∀ i x, (measuredPlaces K frame hζ).rowCompact (P.fibreRows K frame hζ) i (b i x))
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)
    (C : ∀ i, Submodule ℂ (Factors ξ K₀ i))
    (L : ∀ i, Submodule ℂ (P.fibreTests K frame hζ i).Q)
    (bc : ∀ i f, f ∈ J i → f ∈ C i → b i f ∈ L i)

local instance twoPlaceStableDecidableEq : DecidableEq V := fun _ _ => Classical.propDecidable _

/-- The stable source with the two-place, local zero and unstable conditions. -/
abbrev stableTwoSource := twoPlaceZero (H).prod C Set.univ J ⊓
  LinearMap.ker (stableIntegrals hV K₀ φ hξ U)

theorem stableTwoSource_eq : U.stableTwoSource hV K₀ φ hξ J C =
    products (H).prod (fun f => AtTwo C f ∧ (∀ i, f i ∈ J i) ∧ ∃ i, unstableAt K₀ U i (f i)) := by
  rw [stableTwoSource, U.transfer_kernel,
    (H).evaluation.twoPlaceZero_inf_ker C J (σ) _ ((H).evaluation.tensorTransfer_product (σ))]
  simp only [HasUnstable,transfer_zero]

include bc in
private theorem atTwo_update (f : ∀ i, Factors ξ K₀ i) (hf : ∀ i, f i ∈ J i) (hc : AtTwo C f)
    (v : V) (a : ((O) v).Q) (ha : f v ∈ C v → a ∈ L v) :
    AtTwo L (Function.update (fun i => b i (f i)) v a) := by
  have aux (i : V) (hi : f i ∈ C i) : Function.update (fun j => b j (f j)) v a i ∈ L i := by
    by_cases e : i = v
    · subst i
      rw [Function.update_self]
      exact ha hi
    rw [Function.update_of_ne e]
    exact bc i _ (hf i) hi
  obtain ⟨i,j,hij,hi,hj⟩ := hc
  exact ⟨i,j,hij,aux i hi,aux j hj⟩

section Auxiliary
variable (d : ∀ v : s, J v →ₗ[ℂ] (P.fibreTests K frame hζ v).Q)
    (hd : ∀ (v : s) x, (measuredPlaces K frame hζ).rowProjected l (P.fibreRows K frame hζ) v (d v x))

include bc in
theorem auxiliary_cuspidal (dc : ∀ (v : s) (f : J v), f.val ∈ C v → d v f ∈ L v)
    (x : globalZero (H).prod Set.univ J) (hx : x.val ∈ twoPlace (H).prod C) :
    auxiliaryClass hV K₀ J K frame hζ P l s b d hb hd x ∈
      P.cuspidalLevi K frame hζ l s hp c N L hw := by
  let A := auxiliaryClass hV K₀ J K frame hζ P l s b d hb hd
  let S := P.cuspidalLevi K frame hζ l s hp c N L hw
  have h : twoPlaceZero (H).prod C Set.univ J ≤
      (S.comap A).map (globalZero (H).prod Set.univ J).subtype := by
    rw [(H).evaluation.twoPlaceZero_eq C J]
    apply products_le.mpr
    rintro f ⟨hc,hf⟩
    refine ⟨⟨_,product_mem (fun i _ => hf i)⟩,?_,rfl⟩
    change A ⟨(H).prod f,product_mem (fun i _ => hf i)⟩ ∈ S
    unfold A
    rw [auxiliary_sum hV K₀ J K frame hζ P l s b hb d hd f hf]
    refine S.sum_mem fun v _ => ?_
    apply singleClass_mem
    exact atTwo_update K₀ J K frame hζ P b C L bc f hf hc v.val _ (dc v ⟨f v,hf v⟩)
  obtain ⟨y,hy,ey⟩ := h (show x.val ∈ _ from ⟨hx,x.property⟩)
  exact (Subtype.ext ey : y = x) ▸ (show A y ∈ S from hy)
end Auxiliary

section Principal
variable (hk : ∀ i f, unstableAt K₀ U i f → b i f = 0)
    (d : ∀ v : s, (J v ⊓ LinearMap.ker (U.transfer K₀ φ hξ v) : Submodule ℂ (Factors ξ K₀ v)) →ₗ[ℂ]
      (P.fibreTests K frame hζ v).Q)
    (hd : ∀ (v : s) x, (measuredPlaces K frame hζ).rowProjected l (P.fibreRows K frame hζ) v (d v x))

include bc in
theorem principal_cuspidal
    (dc : ∀ (v : s) (f : ↥(J v ⊓ LinearMap.ker ((σ) v) : Submodule ℂ (Factors ξ K₀ v))),
      f.val ∈ C v → d v f ∈ L v)
    (x : U.unstableSource hV K₀ φ hξ J) (hx : x.val ∈ twoPlace (H).prod C) :
    principalClass hV K₀ φ hξ U J K frame hζ P l s b d hb hk hd x ∈
      P.cuspidalLevi K frame hζ l s hp c N L hw := by
  let A := principalClass hV K₀ φ hξ U J K frame hζ P l s b d hb hk hd
  let S := P.cuspidalLevi K frame hζ l s hp c N L hw
  have h : U.stableTwoSource hV K₀ φ hξ J C ≤
      (S.comap A).map (U.unstableSource hV K₀ φ hξ J).subtype := by
    rw [stableTwoSource_eq]
    apply products_le.mpr
    rintro f ⟨hc,hf,hu⟩
    refine ⟨⟨_,U.unstable_mem hV K₀ φ hξ J f hf hu⟩,?_,rfl⟩
    change A ⟨(H).prod f,U.unstable_mem hV K₀ φ hξ J f hf hu⟩ ∈ S
    unfold A
    rw [principal_sum hV K₀ φ hξ U J K frame hζ P l s b hb hk d hd f hf hu]
    refine S.sum_mem fun v _ => ?_
    apply singleClass_mem
    exact atTwo_update K₀ J K frame hζ P b C L bc f hf hc v.val.val _
      (dc v.val ⟨f v.val,hf v.val,(U.transfer_zero K₀ φ hξ v.val (f v.val)).mpr v.property⟩)
  obtain ⟨y,hy,ey⟩ := h (show x.val ∈ _ from ⟨⟨hx,x.property.1⟩,x.property.2⟩)
  exact (Subtype.ext ey : y = x) ▸ (show A y ∈ S from hy)
end Principal

end Langlands.Stabilization.Geometric.HaarFamily
