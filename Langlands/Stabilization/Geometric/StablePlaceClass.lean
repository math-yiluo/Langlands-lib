import Langlands.Stabilization.Geometric.StableBlockSlice
import Langlands.Stabilization.Geometric.StableLeviSum
import Langlands.Stabilization.Geometric.LeviPointwise

/-! # Singular evaluation and splitting of a stable place sum -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests LeviMeasuredPlaces GermTensor

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} (K : ArchCompact W V) (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary)
    (P : HaarFamily W V) (l : GlobalLeviEmbedding M G) (s : Finset V)

local instance placeClassDecidableEq : DecidableEq V := fun _ _ => Classical.propDecidable _
local notation "D" => measuredPlaces K frame hζ
local notation "O" => P.fibreTests K frame hζ
local notation "R" => P.fibreRows K frame hζ

section General
variable {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    (J : ∀ i, Submodule ℂ (H i)) (b : ∀ i, H i →ₗ[ℂ] (P.fibreTests K frame hζ i).Q)
    (d : ∀ v : s, J v →ₗ[ℂ] (P.fibreTests K frame hζ v).Q)
    (hb : ∀ i x, (measuredPlaces K frame hζ).rowCompact (P.fibreRows K frame hζ) i (b i x))
    (hd : ∀ (v : s) x, (measuredPlaces K frame hζ).rowProjected l (P.fibreRows K frame hζ) v (d v x))

/-- The product formula in the full Levi quotient. At a place outside
its local domain the corresponding summand is omitted. -/
def placeClass (hb : ∀ i x, (D).rowCompact (R) i (b i x))
    (hd : ∀ (v : s) x, (D).rowProjected l (R) v (d v x)) (f : ∀ i, H i) :
    P.LeviQ K frame hζ l s :=
  ∑ v : s, if hv : f v ∈ J v then
    P.singleClass K frame hζ l s v (d v ⟨f v,hv⟩) (fun i => b i (f i)) (hd v _) (fun i => hb i _)
  else 0

variable {K P} {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N) (δ : ↥B.Δ)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)

local notation "A" => BlockDist frame hζ K P (Sigma.fst (Subtype.val δ))

theorem placeClass_apply (f : ∀ i, H i) :
    leviForm N δ frame hζ l s hp c hw (P.placeClass K frame hζ l s J b d hb hd f) =
      ∑ v : s, if hv : f v ∈ J v then
        (blockSlice N δ frame hζ l s hp c hw v (fun i => b i (f i))).val (d v ⟨f v,hv⟩)
      else 0 := by
  rw [placeClass,map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : f v ∈ J v
  · rw [dite_eq_left hv,dite_eq_left hv]
    exact (blockSlice_singleClass N hw δ frame hζ l s hp c v (d v ⟨f v,hv⟩)
      (fun i => b i (f i)) (hd v _) (fun i => hb i _)).symm
  rw [dite_eq_right hv,dite_eq_right hv,map_zero]

/-- Match the individual terms of an all-place splitting with the class sum,
using only the local identities at tuples of geometric distributions. -/
theorem placeClass_split (E : EpsilonData s J (∀ i, (A) i)) (f : ∀ i, H i)
    (y : (∀ i, (A) i) → ℂ) (he : E.SplitsAt f y) (hf : E.Allowed f)
    (eb : ∀ j i, E.b i (f i) (E.loc j i) = (j i).val (b i (f i)))
    (ed : ∀ j (v : s) (hv : f v ∈ J v),
      E.a v ⟨f v,hv⟩ (E.loc j v) = (j v).val (d v ⟨f v,hv⟩)) :
    y = blockValues frame hζ l s K P δ.val.1 (P.placeClass K frame hζ l s J b d hb hd f) := by
  obtain ⟨z,hz,hy,h₀⟩ := he
  funext j
  rw [hy,← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => h₀ j i hi), hz.sum hf,
    placeClass,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : f v ∈ J v
  · rw [dite_eq_left hv,dite_eq_left hv,ed]
    simp only [eb]
    exact (P.distribution_singleClass K frame hζ l s v (d v ⟨f v,hv⟩) (fun i => b i (f i))
      (hd v _) (fun i => hb i _) (fun i => geometricValues ((O) i) (P.nearBlock δ.val.1 i)) j).symm
  rw [dite_eq_right hv,dite_eq_right hv,map_zero]
  rfl

end General

variable {ξ : Z.Character} (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (K₀ : ArchCompact Z V) (φ : V → HaarFrame.{u}) (hξ : ξ.IsUnitary) (U : HaarFamily Z V)
    (J : ∀ i, Submodule ℂ (Factors ξ K₀ i))
    (b : ∀ i, Factors ξ K₀ i →ₗ[ℂ] (P.fibreTests K frame hζ i).Q)
    (hb : ∀ i x, (measuredPlaces K frame hζ).rowCompact (P.fibreRows K frame hζ) i (b i x))

local notation "H" => heckeProducts ξ hV K₀
local notation "σ" => U.transfer K₀ φ hξ

attribute [local instance] FullTestProducts.points_nonempty

theorem auxiliary_placeClass (d : ∀ v : s, J v →ₗ[ℂ] ((O) v).Q)
    (hd : ∀ (v : s) x, (D).rowProjected l (R) v (d v x))
    (f : ∀ i, Factors ξ K₀ i) (hf : ∀ i, f i ∈ J i) :
    auxiliaryClass hV K₀ J K frame hζ P l s b d hb hd
      ⟨(H).prod f,product_mem (fun i _ => hf i)⟩ = P.placeClass K frame hζ l s J b d hb hd f := by
  rw [auxiliary_sum hV K₀ J K frame hζ P l s b hb d hd f hf,placeClass]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [dite_eq_left (hf v)]

theorem principal_placeClass (hk : ∀ i f, unstableAt K₀ U i f → b i f = 0)
    (d : ∀ v : s, (J v ⊓ LinearMap.ker ((σ) v) : Submodule ℂ (Factors ξ K₀ v)) →ₗ[ℂ] ((O) v).Q)
    (hd : ∀ (v : s) x, (D).rowProjected l (R) v (d v x))
    (f : ∀ i, Factors ξ K₀ i) (hf : ∀ i, f i ∈ J i) (hu : ∃ i, unstableAt K₀ U i (f i)) :
    principalClass hV K₀ φ hξ U J K frame hζ P l s b d hb hk hd
      ⟨(H).prod f,U.unstable_mem hV K₀ φ hξ J f hf hu⟩ =
      P.placeClass K frame hζ l s (fun i => J i ⊓ LinearMap.ker ((σ) i)) b d hb hd f := by
  rw [principal_sum hV K₀ φ hξ U J K frame hζ P l s b hb hk d hd f hf hu,placeClass]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : ↥s => unstableAt K₀ U v (f v))]
  conv_rhs => rhs; arg 2; ext v; rw [dite_eq_right (show f v.val ∉ J v.val ⊓ LinearMap.ker ((σ) v.val)
    from fun h => v.property ((U.transfer_zero K₀ φ hξ v.val (f v.val)).mp h.2))]
  rw [Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv : f v.val ∈ J v.val ⊓ LinearMap.ker ((σ) v.val) :=
    ⟨hf v.val,(U.transfer_zero K₀ φ hξ v.val (f v.val)).mpr v.property⟩
  rw [dite_eq_left hv]

end Langlands.Stabilization.Geometric.HaarFamily
