import Langlands.Stabilization.Geometric.StableLeviSingle

/-! # Stable epsilon maps as sums in the full Levi quotient -/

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
attribute [local instance] FullTestProducts.points_nonempty

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ξ : Z.Character} (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (K₀ : ArchCompact Z V) (φ : V → HaarFrame.{u}) (hξ : ξ.IsUnitary) (U : HaarFamily Z V)
    (J : ∀ i, Submodule ℂ (Factors ξ K₀ i)) {ζ : W.Character}
    (K : ArchCompact W V) (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary)
    (P : HaarFamily W V) (l : GlobalLeviEmbedding M G) (s : Finset V)

local instance : DecidableEq V := fun _ _ => Classical.propDecidable _
local notation "H" => heckeProducts ξ hV K₀
local notation "σ" => U.transfer K₀ φ hξ
local notation "D" => measuredPlaces K frame hζ
local notation "O" => P.fibreTests K frame hζ
local notation "R" => P.fibreRows K frame hζ

variable (b : ∀ i, Factors ξ K₀ i →ₗ[ℂ] (P.fibreTests K frame hζ i).Q)
    (hb : ∀ i x, (measuredPlaces K frame hζ).rowCompact (P.fibreRows K frame hζ) i (b i x))
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N) (δ : ↥B.Δ)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)

section Auxiliary
variable (d : ∀ v : s, J v →ₗ[ℂ] (P.fibreTests K frame hζ v).Q)
    (hd : ∀ (v : s) x, (measuredPlaces K frame hζ).rowProjected l (P.fibreRows K frame hζ) v (d v x))

/-- The unique auxiliary map specified by the regular product identity. -/
def auxiliaryClass (hb : ∀ i x, (D).rowCompact (R) i (b i x))
    (hd : ∀ (v : s) x, (D).rowProjected l (R) v (d v x)) :
    globalZero (H).prod Set.univ J →ₗ[ℂ] P.LeviQ K frame hζ l s :=
  (full_auxiliary.{u,u} hV K₀ J K frame hζ P l s b hb d hd).exists.choose

theorem auxiliary_read (x : globalZero (H).prod Set.univ J) :
    leviRead frame hζ l s K P (auxiliaryClass hV K₀ J K frame hζ P l s b d hb hd x) =
    (H).evaluation.epsilon s J (fun v => (regularValues ((O) v)).comp (d v))
      (fun i => (regularValues ((O) i)).comp (b i)) x :=
  (full_auxiliary.{u,u} hV K₀ J K frame hζ P l s b hb d hd).exists.choose_spec.1 x

theorem auxiliary_sum (f : ∀ i, Factors ξ K₀ i) (hf : ∀ i, f i ∈ J i) :
    auxiliaryClass hV K₀ J K frame hζ P l s b d hb hd
      ⟨(H).prod f,product_mem (fun i _ => hf i)⟩ =
      ∑ v : s, P.singleClass K frame hζ l s v (d v ⟨f v,hf v⟩) (fun i => b i (f i))
        (hd v _) (fun i => hb i _) := by
  apply leviRead_injective frame hζ l s
  rw [auxiliary_read,map_sum]
  funext r
  rw [Finset.sum_apply,(H).evaluation.epsilon_product s J _ _ f hf]
  exact Finset.sum_congr rfl fun v _ =>
    (congrFun (P.leviRead_singleClass K frame hζ l s v (d v ⟨f v,hf v⟩)
      (fun i => b i (f i)) (hd v _) (fun i => hb i _)) r).symm

/-- At a prescribed stable distribution one row of local products evaluates
all the summands of the auxiliary epsilon class for this product test. -/
theorem auxiliary_eval (f : ∀ i, Factors ξ K₀ i) (hf : ∀ i, f i ∈ J i) :
    ∃ a : (∀ i, BlockDist frame hζ K P δ.val.1 i) →₀ ℂ,
      leviForm N δ frame hζ l s hp c hw (auxiliaryClass hV K₀ J K frame hζ P l s b d hb hd
        ⟨(H).prod f,product_mem (fun i _ => hf i)⟩) =
      ∑ v : s, ∑ j ∈ a.support, a j * ((j v).val (d v ⟨f v,hf v⟩) *
        ∏ i ∈ Finset.univ.erase v.val, (j i).val (b i (f i))) := by
  obtain ⟨a,ha⟩ := singleClass_interpolate frame hζ l s N hw δ hp c (fun v : ↥s => v)
    (fun v => d v ⟨f v,hf v⟩) (fun _ i => b i (f i))
    (fun v => hd v _) (fun _ i => hb i _)
  refine ⟨a,?_⟩
  rw [auxiliary_sum hV K₀ J K frame hζ P l s b hb d hd f hf,map_sum]
  exact Finset.sum_congr rfl fun v _ => ha v
end Auxiliary

section Principal
variable (hk : ∀ i f, unstableAt K₀ U i f → b i f = 0)
    (d : ∀ v : s, (J v ⊓ LinearMap.ker (U.transfer K₀ φ hξ v) : Submodule ℂ (Factors ξ K₀ v)) →ₗ[ℂ]
      (P.fibreTests K frame hζ v).Q)
    (hd : ∀ (v : s) x, (measuredPlaces K frame hζ).rowProjected l (P.fibreRows K frame hζ) v (d v x))

/-- The principal map on the intersection with the measured unstable kernel. -/
def principalClass (hb : ∀ i x, (D).rowCompact (R) i (b i x))
    (hk : ∀ i f, unstableAt K₀ U i f → b i f = 0)
    (hd : ∀ (v : s) x, (D).rowProjected l (R) v (d v x)) :
    U.unstableSource hV K₀ φ hξ J →ₗ[ℂ] P.LeviQ K frame hζ l s :=
  (full_principal.{u,u} hV K₀ φ hξ U J K frame hζ P l s b hb hk d hd).exists.choose

theorem principal_read (x : U.unstableSource hV K₀ φ hξ J) :
    leviRead frame hζ l s K P (principalClass hV K₀ φ hξ U J K frame hζ P l s b d hb hk hd x) =
    (H).evaluation.unstableEpsilon s J (fun i => (regularValues ((O) i)).comp (b i)) (σ)
      ((H).evaluation.tensorTransfer (σ)) (fun v => (regularValues ((O) v)).comp (d v))
      (U.toTensorKernel hV K₀ φ hξ J x) :=
  (full_principal.{u,u} hV K₀ φ hξ U J K frame hζ P l s b hb hk d hd).exists.choose_spec.1 x

/-- Only unstable exceptional factors occur in the principal sum. -/
theorem principal_sum (f : ∀ i, Factors ξ K₀ i) (hf : ∀ i, f i ∈ J i)
    (hu : ∃ i, unstableAt K₀ U i (f i)) :
    principalClass hV K₀ φ hξ U J K frame hζ P l s b d hb hk hd
      ⟨(H).prod f,U.unstable_mem hV K₀ φ hξ J f hf hu⟩ =
      ∑ v : {v : ↥s // unstableAt K₀ U v (f v)},
        P.singleClass K frame hζ l s v.val
          (d v.val ⟨f v.val,hf v.val,(U.transfer_zero K₀ φ hξ v.val (f v.val)).mpr v.property⟩)
          (fun i => b i (f i)) (hd v.val _) (fun i => hb i _) := by
  have hker (i : V) : LinearMap.ker ((σ) i) ≤
      LinearMap.ker ((regularValues ((O) i)).comp (b i)) := by
    intro g hg
    rw [LinearMap.mem_ker,LinearMap.comp_apply,hk i g ((U.transfer_zero K₀ φ hξ i g).mp hg),map_zero]
  have hx : HasUnstable (σ) f := hu.imp fun i hi => (U.transfer_zero K₀ φ hξ i (f i)).mpr hi
  apply leviRead_injective frame hζ l s
  rw [principal_read,map_sum]
  funext r
  rw [Finset.sum_apply]
  refine ((H).evaluation.unstableEpsilon_product s J _ (σ) _
    ((H).evaluation.tensorTransfer_product (σ)) _ hker f hf hx r).trans ?_
  unfold epsilonFormula
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : ↥s => unstableAt K₀ U v (f v))]
  conv_lhs => rhs; arg 2; ext v; rw [dite_eq_right (show f v.val ∉ J v.val ⊓ LinearMap.ker ((σ) v.val)
    from fun h => v.property ((U.transfer_zero K₀ φ hξ v.val (f v.val)).mp h.2))]
  rw [Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv : f v.val ∈ J v.val ⊓ LinearMap.ker ((σ) v.val) :=
    ⟨hf v.val,(U.transfer_zero K₀ φ hξ v.val (f v.val)).mpr v.property⟩
  rw [dite_eq_left hv,leviRead_singleClass]
  rfl

/-- In the principal calculation the finite interpolation is only needed
at unstable places in `s`. -/
theorem principal_eval (f : ∀ i, Factors ξ K₀ i) (hf : ∀ i, f i ∈ J i)
    (hu : ∃ i, unstableAt K₀ U i (f i)) :
    ∃ a : (∀ i, BlockDist frame hζ K P δ.val.1 i) →₀ ℂ,
      leviForm N δ frame hζ l s hp c hw (principalClass hV K₀ φ hξ U J K frame hζ P l s b d hb hk hd
        ⟨(H).prod f,U.unstable_mem hV K₀ φ hξ J f hf hu⟩) =
      ∑ v : {v : ↥s // unstableAt K₀ U v (f v)}, ∑ j ∈ a.support, a j *
        ((j v.val).val (d v.val ⟨f v.val,hf v.val,(U.transfer_zero K₀ φ hξ v.val (f v.val)).mpr v.property⟩) *
          ∏ i ∈ Finset.univ.erase v.val.val, (j i).val (b i (f i))) := by
  obtain ⟨a,ha⟩ := singleClass_interpolate frame hζ l s N hw δ hp c
    (fun v : {v : ↥s // unstableAt K₀ U v (f v)} => v.val)
    (fun v => d v.val ⟨f v.val,hf v.val,(U.transfer_zero K₀ φ hξ v.val (f v.val)).mpr v.property⟩)
    (fun _ i => b i (f i)) (fun v => hd v.val _) (fun _ i => hb i _)
  refine ⟨a,?_⟩
  rw [principal_sum hV K₀ φ hξ U J K frame hζ P l s b hb hk d hd f hf hu,map_sum]
  exact Finset.sum_congr rfl fun v _ => ha v
end Principal

end Langlands.Stabilization.Geometric.HaarFamily
