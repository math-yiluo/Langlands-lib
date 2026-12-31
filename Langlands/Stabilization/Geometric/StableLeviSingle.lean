import Langlands.Stabilization.Geometric.StableBlockProducts

/-! # A stable Levi class with one exceptional local factor -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u t
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests RegularOrbit LeviMeasuredPlaces GermTensor

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} (K : ArchCompact W V) (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary)
    (P : HaarFamily W V) (l : GlobalLeviEmbedding M G) (s : Finset V)

local instance singleClassDecidableEq : DecidableEq V := fun _ _ => Classical.propDecidable _

local notation "D" => measuredPlaces K frame hζ
local notation "O" => P.fibreTests K frame hζ
local notation "R" => P.fibreRows K frame hζ

variable (v : s) (a : (P.fibreTests K frame hζ v).Q)
    (b : ∀ i, (P.fibreTests K frame hζ i).Q)
    (ha : (measuredPlaces K frame hζ).rowProjected l (P.fibreRows K frame hζ) v a)
    (hb : ∀ i, (measuredPlaces K frame hζ).rowCompact (P.fibreRows K frame hζ) i (b i))

include ha hb in
theorem exists_singleClass :
    ∃! x : P.LeviQ K frame hζ l s, leviRead frame hζ l s K P x = fun r =>
      regularValues ((O) v) a (r v) * ∏ i ∈ Finset.univ.erase v.val, regularValues ((O) i) (b i) (r i) := by
  obtain ⟨f,hf,ef⟩ := (D).rowProjected_lift l s (R) v ha
  choose g hg eg using fun i => (D).rowCompact_lift (R) i (hb i)
  let y : (∀ i : V, (M.localGroup i.val).toMultipleGroup.points) → ℂ := fun j =>
    (D).places.embed v f (j v) * ∏ i ∈ Finset.univ.erase v.val, (D).places.embed i (g i) (j i)
  let z : (D).places.functions l s := ⟨onComponents M V y, y, Submodule.subset_span
    ⟨v, ⟨_,hf,f,rfl⟩, fun i => ⟨_,hg i,g i,rfl⟩, rfl⟩, rfl⟩
  have he : leviRead frame hζ l s K P ((LinearMap.ker (P.leviValues frame hζ l s K)).mkQ z) =
      fun r => regularValues ((O) v) a (r v) *
        ∏ i ∈ Finset.univ.erase v.val, regularValues ((O) i) (b i) (r i) := by
    let L := fun i => orbitalOnFunctions ((O) i) ((D).places.embed i) ((D).places.faithful i)
    change productTransform L y = _
    unfold y
    rw [productTransform_single L v.val ((D).places.embed v f) (fun i => (D).places.embed i (g i))]
    have h (i : V) (u : ((O) i).Test) (x : ((O) i).Q) (hu : ((O) i).classOf u = x) :
        L i ((D).places.embed i u) = regularValues ((O) i) x :=
      (orbitalOnFunctions_apply ((O) i) _ ((D).places.faithful i) u).trans
        (congrArg (regularValues ((O) i)) hu)
    funext j
    exact congrArg₂ (· * ·) (congrFun (h v f a ef) (j v))
      (Finset.prod_congr rfl fun i _ => congrFun (h i (g i) (b i) (eg i)) (j i))
  exact ⟨_,he,fun _ hx => leviRead_injective frame hζ l s (hx.trans he.symm)⟩

/-- The class of a projected factor at `v` and compact factors away from `v`. -/
def singleClass (ha : (D).rowProjected l (R) v a) (hb : ∀ i, (D).rowCompact (R) i (b i)) :
    P.LeviQ K frame hζ l s :=
  (P.exists_singleClass K frame hζ l s v a b ha hb).exists.choose

theorem leviRead_singleClass :
    leviRead frame hζ l s K P (P.singleClass K frame hζ l s v a b ha hb) = fun r =>
      regularValues ((O) v) a (r v) * ∏ i ∈ Finset.univ.erase v.val, regularValues ((O) i) (b i) (r i) :=
  (P.exists_singleClass K frame hζ l s v a b ha hb).exists.choose_spec

theorem distribution_singleClass {Γ : V → Type t} (A : ∀ i, ((O) i).Q →ₗ[ℂ] (Γ i → ℂ))
    (j : ∀ i, Γ i) :
    P.leviDistribution K frame hζ l s A (P.singleClass K frame hζ l s v a b ha hb) j =
      A v a (j v) * ∏ i ∈ Finset.univ.erase v.val, A i (b i) (j i) := by
  rw [leviDistribution,LinearMap.comp_apply,leviRead_singleClass,distributionProduct]
  let L := fun i => fromRegular ((O) i) (A i)
  rw [productTransform_single L v.val (regularValues ((O) v) a)
    (fun i => regularValues ((O) i) (b i))]
  exact congrArg₂ (· * ·) (congrFun (fromRegular_apply ((O) v) (A v) a) (j v))
    (Finset.prod_congr rfl fun i _ =>
      congrFun (fromRegular_apply ((O) i) (A i) (b i)) (j i))

variable {K P} {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N) (δ : ↥B.Δ)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)

/-- A common expansion for a finite collection of exceptional factors, even
when the prescribed stable distribution is singular. -/
theorem singleClass_interpolate {I : Type t} [Finite I] (w : I → ↥s)
    (d : ∀ k, ((O) (w k)).Q) (q : I → ∀ i, ((O) i).Q)
    (hd : ∀ k, (D).rowProjected l (R) (w k) (d k))
    (hq : ∀ k i, (D).rowCompact (R) i (q k i)) :
    ∃ a : (∀ i, BlockDist frame hζ K P δ.val.1 i) →₀ ℂ, ∀ k,
      leviForm N δ frame hζ l s hp c hw
        (P.singleClass K frame hζ l s (w k) (d k) (q k) (hd k) (hq k)) =
      ∑ j ∈ a.support, a j * ((j (w k)).val (d k) *
        ∏ i ∈ Finset.univ.erase (w k).val, (j i).val (q k i)) := by
  let x := fun k => P.singleClass K frame hζ l s (w k) (d k) (q k) (hd k) (hq k)
  let U := Submodule.span ℂ (Set.range x)
  let _ : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
  obtain ⟨a,ha⟩ := block_interpolate N hw δ frame hζ l s hp c U
  refine ⟨a,fun k => (ha (x k) (Submodule.subset_span ⟨k,rfl⟩)).trans ?_⟩
  refine Finset.sum_congr rfl fun j _ => congrArg (a j * ·) ?_
  exact P.distribution_singleClass K frame hζ l s (w k) (d k) (q k) (hd k) (hq k)
    (fun i => geometricValues ((O) i) (P.nearBlock δ.val.1 i)) j

end Langlands.Stabilization.Geometric.HaarFamily
