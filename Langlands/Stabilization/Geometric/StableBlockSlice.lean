import Langlands.Stabilization.Geometric.StableLeviSingle

/-! # Partial evaluation of a stable basis element on Levi products -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests GermTensor LeviMeasuredPlaces

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {P : HaarFamily W V}
    {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N) (δ : ↥B.Δ)
    (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary)
    (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)

local instance blockSliceDecidableEq : DecidableEq V := fun _ _ => Classical.propDecidable _
local notation "O" => P.fibreTests K frame hζ
local notation "J" => BlockDist frame hζ K P (Sigma.fst (Subtype.val δ))

/-- Partial evaluation with an arbitrary scalar function on tuples of local
block distributions as multiplier. -/
def blockContract (hw : P.OnLifts N) (v : V) :
    ((∀ i, (J) i) → ℂ) →ₗ[ℂ] (J) v := by
  let α := (block_factor N hw δ frame hζ l s hp c).choose
  let e : ((∀ i, (J) i) → ℂ) →ₗ[ℂ] (((O) v).Q →ₗ[ℂ] ((∀ i, (J) i) → ℂ)) :=
    { toFun := fun t => LinearMap.pi fun j => t j • (j v).val
      map_add' := by
        intro t r
        ext a j
        simp [add_mul]
      map_smul' := by
        intro z t
        ext a j
        simp [mul_assoc] }
  refine ((LinearMap.llcomp ℂ _ _ _ α).comp e).codRestrict _ ?_
  intro t
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro a ha
  change α (e t a) = 0
  have h : e t a = 0 := by
    funext j
    change t j * (j v).val a = 0
    rw [(Submodule.mem_dualAnnihilator _).mp (j v).property a ha,mul_zero]
  rw [h,map_zero]

theorem blockContract_apply (v : V) (t : (∀ i, (J) i) → ℂ) (a : ((O) v).Q) :
    (blockContract N δ frame hζ l s hp c hw v t).val a =
      (block_factor N hw δ frame hζ l s hp c).choose (fun j => t j * (j v).val a) := rfl

/-- Hold every factor away from `v` fixed in the block functional. -/
def blockSlice (hw : P.OnLifts N) (v : V) (b : ∀ i, ((O) i).Q) : (J) v :=
  blockContract N δ frame hζ l s hp c hw v
    (fun j => ∏ i ∈ Finset.univ.erase v, (j i).val (b i))

theorem blockSlice_congr (v : V) (b b' : ∀ i, ((O) i).Q)
    (h : ∀ i, i ≠ v → b i - b' i ∈ vanishing ((O) i) (P.nearBlock δ.val.1 i)) :
    blockSlice N δ frame hζ l s hp c hw v b = blockSlice N δ frame hζ l s hp c hw v b' := by
  unfold blockSlice
  apply congrArg
  funext j
  apply Finset.prod_congr rfl
  intro i hi
  exact sub_eq_zero.mp ((map_sub (j i).val _ _).symm.trans
    ((Submodule.mem_dualAnnihilator _).mp (j i).property _ (h i (Finset.mem_erase.mp hi).1)))

theorem blockSlice_zero (v : V) (b : ∀ i, ((O) i).Q)
    (i : V) (hi : i ≠ v) (hz : b i ∈ vanishing ((O) i) (P.nearBlock δ.val.1 i)) :
    blockSlice N δ frame hζ l s hp c hw v b = 0 := by
  unfold blockSlice
  refine (congrArg _ ?_).trans (map_zero _)
  funext j
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
    ((Submodule.mem_dualAnnihilator _).mp (j i).property _ hz)

theorem blockSlice_singleClass (v : s) (a : ((O) v).Q) (b : ∀ i, ((O) i).Q)
    (ha : (measuredPlaces K frame hζ).rowProjected l (P.fibreRows K frame hζ) v a)
    (hb : ∀ i, (measuredPlaces K frame hζ).rowCompact (P.fibreRows K frame hζ) i (b i)) :
    (blockSlice N δ frame hζ l s hp c hw v b).val a =
      leviForm N δ frame hζ l s hp c hw (P.singleClass K frame hζ l s v a b ha hb) := by
  rw [blockSlice,blockContract_apply,← (block_factor N hw δ frame hζ l s hp c).choose_spec]
  apply congrArg
  funext j
  rw [mul_comm]
  exact (P.distribution_singleClass K frame hζ l s v a b ha hb
    (fun i => geometricValues ((O) i) (P.nearBlock δ.val.1 i)) j).symm

end Langlands.Stabilization.Geometric.HaarFamily
