import Langlands.Stabilization.Geometric.FullLeviStable

/-! # Stable epsilon classes on full Hecke products -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj

universe u t
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests LeviMeasuredPlaces
attribute [local instance] FullTestProducts.points_nonempty

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ξ : Z.Character} (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (K₀ : ArchCompact Z V) (φ : V → HaarFrame.{u}) (hξ : ξ.IsUnitary) (U : HaarFamily Z V)

local notation "H" => heckeProducts ξ hV K₀

/-- The local map from compact tests to the quotient read by all measured stable fibres. -/
abbrev transfer (i : V) := FullTestProducts.localTransfer (measuredPlaces K₀ φ hξ)
  (measuredPlaces K₀ φ hξ).places.fromHecke (U.fibreRows K₀ φ hξ) i

theorem transfer_zero (i : V) (f : Factors ξ K₀ i) :
    U.transfer K₀ φ hξ i f = 0 ↔ unstableAt K₀ U i f := by
  rw [← (regularValues_injective (U.fibreTests K₀ φ hξ i)).eq_iff, map_zero, funext_iff]
  apply forall_congr'
  intro r
  let D := measuredPlaces K₀ φ hξ
  change (U.fibreTests K₀ φ hξ i).orbital r (D.places.fromHecke i f) = 0 ↔ _
  have h : D.places.embed i (D.places.fromHecke i f) = f.val :=
    LinearMap.congr_fun (D.places.embed_fromHecke i) f
  rw [U.fibre_value,h]

theorem transfer_kernel : LinearMap.ker (stableIntegrals hV K₀ φ hξ U) =
    LinearMap.ker ((H).evaluation.tensorTransfer (U.transfer K₀ φ hξ)) :=
  (H).rowReadings_ker (measuredPlaces K₀ φ hξ) (measuredPlaces K₀ φ hξ).places.fromHecke
    (U.fibreRows K₀ φ hξ)

variable (J : ∀ i, Submodule ℂ (Factors ξ K₀ i))

abbrev unstableSource := globalZero (H).prod Set.univ J ⊓
  LinearMap.ker (stableIntegrals hV K₀ φ hξ U)

local notation "σ" => U.transfer K₀ φ hξ

def toTensorKernel : U.unstableSource hV K₀ φ hξ J →ₗ[ℂ]
    (globalZero (H).prod Set.univ J ⊓ LinearMap.ker ((H).evaluation.tensorTransfer (σ)) : Submodule ℂ (H).space) :=
  Submodule.inclusion (inf_le_inf_left _ (U.transfer_kernel hV K₀ φ hξ).le)

theorem unstableSource_eq : U.unstableSource hV K₀ φ hξ J =
    products (H).prod (fun f => (∀ i, f i ∈ J i) ∧ ∃ i, unstableAt K₀ U i (f i)) := by
  rw [unstableSource, U.transfer_kernel, globalZero_inf_ker _ _ _
    ((H).evaluation.tensorTransfer_product (σ))]
  simp only [Set.mem_univ, forall_true_left, HasUnstable, transfer_zero]

theorem unstable_mem (f : ∀ i, Factors ξ K₀ i) (hf : ∀ i, f i ∈ J i)
    (hu : ∃ i, unstableAt K₀ U i (f i)) :
    (H).prod f ∈ U.unstableSource hV K₀ φ hξ J := by
  rw [unstableSource_eq]
  exact product_mem ⟨hf,hu⟩

variable {ζ : W.Character} (K : ArchCompact W V) (frame : V → HaarFrame.{u})
    (hζ : ζ.IsUnitary) (P : HaarFamily W V) (l : GlobalLeviEmbedding M G) (s : Finset V)

local notation "D" => measuredPlaces K frame hζ
local notation "O" => P.fibreTests K frame hζ

abbrev LeviQ := (D).places.functions l s ⧸ LinearMap.ker (P.leviValues frame hζ l s K)

/-- Evaluate a class by products of local distributions on the measured stable quotients. -/
def leviDistribution {Γ : V → Type t} (A : ∀ i, ((O) i).Q →ₗ[ℂ] (Γ i → ℂ)) :
    P.LeviQ K frame hζ l s →ₗ[ℂ] ((∀ i, Γ i) → ℂ) :=
  (distributionProduct (O) A).comp (leviRead frame hζ l s K P)

variable (b : ∀ i, Factors ξ K₀ i →ₗ[ℂ] (P.fibreTests K frame hζ i).Q)
    (hb : ∀ i x, (measuredPlaces K frame hζ).rowCompact (P.fibreRows K frame hζ) i (b i x))

include hb in
theorem full_auxiliary (d : ∀ v : s, J v →ₗ[ℂ] ((O) v).Q)
    (hd : ∀ (v : s) x, (D).rowProjected l (P.fibreRows K frame hζ) v (d v x)) :
    ∃! E : globalZero (H).prod Set.univ J →ₗ[ℂ] P.LeviQ K frame hζ l s,
      (∀ x, leviRead frame hζ l s K P (E x) =
        (H).evaluation.epsilon s J (fun v => (regularValues ((O) v)).comp (d v))
          (fun i => (regularValues ((O) i)).comp (b i)) x) ∧
      ∀ (Γ : V → Type t) (A : ∀ i, ((O) i).Q →ₗ[ℂ] (Γ i → ℂ)) x,
        P.leviDistribution K frame hζ l s A (E x) =
          (H).evaluation.epsilon s J (fun v => (A v).comp (d v)) (fun i => (A i).comp (b i)) x := by
  obtain ⟨L,hL,ha⟩ := LeviEpsilon.epsilon.{u,u,u+1,t,u,u,u}
    (O) (D).places.embed (D).places.faithful s ((D).places.special l s) (D).places.ordinary
    (H).evaluation J d b (fun i x => (D).rowCompact_lift _ i (hb i x))
      (fun v x => (D).rowProjected_lift l s _ v (hd v x))
  refine ⟨(LinearMap.ker (P.leviValues frame hζ l s K)).mkQ.comp L, ⟨hL,ha⟩, ?_⟩
  intro E he
  exact LinearMap.ext fun x => leviRead_injective frame hζ l s ((he.1 x).trans (hL x).symm)

variable (hk : ∀ i f, unstableAt K₀ U i f → b i f = 0)

include hb hk in
theorem full_principal (d : ∀ v : s,
    (J v ⊓ LinearMap.ker ((σ) v) : Submodule ℂ (Factors ξ K₀ v)) →ₗ[ℂ] ((O) v).Q)
    (hd : ∀ (v : s) x, (D).rowProjected l (P.fibreRows K frame hζ) v (d v x)) :
    ∃! E : U.unstableSource hV K₀ φ hξ J →ₗ[ℂ] P.LeviQ K frame hζ l s,
      (∀ x, leviRead frame hζ l s K P (E x) =
        (H).evaluation.unstableEpsilon s J (fun i => (regularValues ((O) i)).comp (b i)) (σ) ((H).evaluation.tensorTransfer (σ))
          (fun v => (regularValues ((O) v)).comp (d v)) (U.toTensorKernel hV K₀ φ hξ J x)) ∧
      ∀ (Γ : V → Type t) (A : ∀ i, ((O) i).Q →ₗ[ℂ] (Γ i → ℂ)) x,
        P.leviDistribution K frame hζ l s A (E x) =
          (H).evaluation.unstableEpsilon s J (fun i => (A i).comp (b i)) (σ) ((H).evaluation.tensorTransfer (σ))
            (fun v => (A v).comp (d v)) (U.toTensorKernel hV K₀ φ hξ J x) := by
  have hker (i : V) : LinearMap.ker ((σ) i) ≤ LinearMap.ker (b i) :=
    fun f hf => hk i f ((U.transfer_zero K₀ φ hξ i f).mp hf)
  obtain ⟨L,hL,ha⟩ := LeviEpsilon.unstable.{u,u,u+1,t,u,u,u,u}
    (O) (D).places.embed (D).places.faithful s ((D).places.special l s) (D).places.ordinary
    (H).evaluation J b (fun i x => (D).rowCompact_lift _ i (hb i x)) (σ) ((H).evaluation.tensorTransfer (σ))
    ((H).evaluation.tensorTransfer_product (σ)) d hker
    (fun v x => (D).rowProjected_lift l s _ v (hd v x))
  let j := U.toTensorKernel hV K₀ φ hξ J
  refine ⟨(LinearMap.ker (P.leviValues frame hζ l s K)).mkQ.comp (L.comp j),
    ⟨fun x => hL (j x),fun Γ A x => ha Γ A (j x)⟩, ?_⟩
  intro E he
  exact LinearMap.ext fun x => leviRead_injective frame hζ l s ((he.1 x).trans (hL (j x)).symm)

variable (d : ∀ v : s,
    (J v ⊓ LinearMap.ker (U.transfer K₀ φ hξ v) : Submodule ℂ (Factors ξ K₀ v)) →ₗ[ℂ]
      (P.fibreTests K frame hζ v).Q)
    (E : U.unstableSource hV K₀ φ hξ J →ₗ[ℂ] P.LeviQ K frame hζ l s)
    (hE : ∀ x, leviRead frame hζ l s K P (E x) =
      (heckeProducts ξ hV K₀).evaluation.unstableEpsilon s J
        (fun i => (regularValues (P.fibreTests K frame hζ i)).comp (b i)) (U.transfer K₀ φ hξ)
        ((heckeProducts ξ hV K₀).evaluation.tensorTransfer (U.transfer K₀ φ hξ))
        (fun v => (regularValues (P.fibreTests K frame hζ v)).comp (d v))
        (U.toTensorKernel hV K₀ φ hξ J x))

include hk hE in
theorem principal_product {Γ : V → Type t} (A : ∀ i, ((O) i).Q →ₗ[ℂ] (Γ i → ℂ))
    (f : ∀ i, Factors ξ K₀ i) (hf : ∀ i, f i ∈ J i) (hu : ∃ i, unstableAt K₀ U i (f i))
    (arg : ∀ i, Γ i) :
    P.leviDistribution K frame hζ l s A (E ⟨(H).prod f,U.unstable_mem hV K₀ φ hξ J f hf hu⟩) arg =
      ∑ v : s, if h : unstableAt K₀ U v (f v) then
        A v (d v ⟨f v,hf v,(U.transfer_zero K₀ φ hξ v (f v)).mpr h⟩) (arg v) *
          ∏ i ∈ Finset.univ.erase v.val, A i (b i (f i)) (arg i) else 0 := by
  have hker (i : V) : LinearMap.ker ((σ) i) ≤ LinearMap.ker (b i) :=
    fun g hg => hk i g ((U.transfer_zero K₀ φ hξ i g).mp hg)
  have ha (i : V) : LinearMap.ker ((σ) i) ≤ LinearMap.ker ((A i).comp (b i)) := by
    intro g hg
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp (hker i hg),map_zero]
  have hx : HasUnstable (σ) f :=
    hu.imp fun i hi => (U.transfer_zero K₀ φ hξ i (f i)).mpr hi
  have hq := (H).evaluation.tensorTransfer_product (σ)
  rw [leviDistribution,LinearMap.comp_apply,hE,
    (H).evaluation.unstableEpsilon_distributions (O) A s J b (σ) _ hq d hker]
  refine ((H).evaluation.unstableEpsilon_product s J _ (σ) _ hq _ ha f hf hx arg).trans ?_
  unfold epsilonFormula
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : unstableAt K₀ U v (f v)
  · have hv' : f v ∈ J v ⊓ LinearMap.ker ((σ) v) :=
      ⟨hf v,(U.transfer_zero K₀ φ hξ v (f v)).mpr hv⟩
    rw [dite_eq_left hv',dite_eq_left hv]
    refine congrArg (_ * ·) (Finset.prod_congr ?_ fun _ _ => rfl)
    ext i
    simp only [Finset.mem_erase]
  · have hv' : f v ∉ J v ⊓ LinearMap.ker ((σ) v) :=
      fun h => hv ((U.transfer_zero K₀ φ hξ v (f v)).mp h.2)
    rw [dite_eq_right hv',dite_eq_right hv]

include hk hE in
theorem principal_zero (f : ∀ i, Factors ξ K₀ i) (hf : ∀ i, f i ∈ J i)
    (hu : ∃ i, unstableAt K₀ U i (f i))
    (hoff : ∀ v : s, ∃ i, i ≠ v.val ∧ unstableAt K₀ U i (f i)) :
    E ⟨(H).prod f,U.unstable_mem hV K₀ φ hξ J f hf hu⟩ = 0 := by
  have hker (i : V) : LinearMap.ker ((σ) i) ≤
      LinearMap.ker ((regularValues ((O) i)).comp (b i)) := by
    intro g hg
    rw [LinearMap.mem_ker,LinearMap.comp_apply,hk i g ((U.transfer_zero K₀ φ hξ i g).mp hg),map_zero]
  have hx : HasUnstable (σ) f :=
    hu.imp fun i hi => (U.transfer_zero K₀ φ hξ i (f i)).mpr hi
  apply leviRead_injective frame hζ l s
  rw [hE,map_zero]
  funext arg
  refine ((H).evaluation.unstableEpsilon_product s J _ (σ) _
    ((H).evaluation.tensorTransfer_product (σ)) _ hker f hf hx arg).trans ?_
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨i,hi,hui⟩ := hoff v
  let : DecidableEq (↥V) := fun a b => Classical.propDecidable (a = b)
  split
  · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.mpr
      ⟨hi,Finset.mem_univ i⟩) ?_)
    rw [LinearMap.comp_apply,hk i _ hui,map_zero,Pi.zero_apply]
  · rfl

end Langlands.Stabilization.Geometric.HaarFamily
