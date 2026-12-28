import Langlands.Stabilization.Geometric.LocalFactorTopology
import Langlands.Stabilization.Geometric.UnipotentLocalizationProof
import Langlands.Stabilization.Geometric.UnramifiedOrbitProducts
import Langlands.Stabilization.Geometric.Descent.UnipotentHeight
import Langlands.Stabilization.Geometric.CentralHeightProof

/-! # Restricting the original height on unipotent distributions -/

noncomputable section
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme Filter
open scoped Classical Topology CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
universe u

namespace Langlands.Stabilization.Geometric

attribute [local instance] Component.pointTopology

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V S : Finset (Place F)}

theorem GlobalKGroup.isLocallyConstant_localHeight (G : GlobalKGroup F) (i : G.Index)
    (v : FinitePlace F) : IsLocallyConstant (G.localHeight i (.inr v)) := by
  have hh := G.isLocallyConstant_factorHeight i v
  rw [IsLocallyConstant.iff_eventually_eq] at hh ⊢
  intro x
  filter_upwards [hh x] with y hy
  apply Multiplicative.toAdd.injective
  rw [localHeight_eq_finiteHeight,localHeight_eq_finiteHeight]
  unfold finiteHeight
  simp only [Function.comp_apply]
  exact congrArg _ hy

namespace GlobalCentralTorus

variable (Z) (h : V ⊆ S)

/-- Points of the large domain whose restriction still satisfies the
height condition at the original places. -/
def originalDomain : Set (Z.Domain S) :=
  {x | let y := G.restrictPoints h (GeometricTests.forgetHeight Z S x)
       y.2 ∈ Z.domain V y.1}

variable [DecidableEq (Place F)] (hv : ∀ w, Sum.inl w ∈ V)

include hv in
private theorem originalDomain_component (i : G.Index) (x : Z.domain S (G.indices S i)) :
    (⟨_,x⟩ : Z.Domain S) ∈ Z.originalDomain h ↔
      G.height (S \ V) i (fun v => x.val ⟨v.val,Finset.sdiff_subset v.property⟩) ∈ Z.heightImage i := by
  have hx := (congrArg (fun K : Subgroup (G.ComponentPoints S (G.indices S i)) => x.val ∈ K)
    (Z.domain_indices (fun w => h (hv w)) i)).mp x.property
  change G.height S i x.val ∈ Z.heightImage i at hx
  rw [height_restrict h] at hx
  change (fun v : V => x.val ⟨v.val,h v.property⟩) ∈ Z.domain V (G.indices V i) ↔ _
  rw [Z.domain_indices hv i]
  change G.height V i (fun v => x.val ⟨v.val,h v.property⟩) ∈ Z.heightImage i ↔ _
  exact ⟨fun e => ((Z.heightImage i).mul_mem_cancel_right e).mp hx,
    fun e => ((Z.heightImage i).mul_mem_cancel_left e).mp hx⟩

include hv in
theorem isClopen_originalDomain :
    letI := GeometricTests.domainTopology Z S
    IsClopen (Z.originalDomain h) := by
  let := GeometricTests.domainTopology Z S
  have hs (j : G.Indices S) : IsClopen (Sigma.mk j ⁻¹' Z.originalDomain h) := by
    obtain ⟨i,rfl⟩ := G.onto S j
    let a (x : Z.domain S (G.indices S i)) :=
      G.height (S \ V) i (fun v => x.val ⟨v.val,Finset.sdiff_subset v.property⟩)
    have ha : IsLocallyConstant a := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have hv' (v : ↥(S \ V)) : IsLocallyConstant (fun y : Z.domain S (G.indices S i) =>
          G.localHeight i v.val (y.val ⟨v.val,Finset.sdiff_subset v.property⟩)) := by
        rcases v with ⟨w | p,hp⟩
        · exact absurd (hv w) (Finset.mem_sdiff.mp hp).2
        · exact (G.isLocallyConstant_localHeight i p).comp_continuous
            ((continuous_apply (⟨Sum.inr p,Finset.sdiff_subset hp⟩ : S)).comp continuous_subtype_val)
      filter_upwards [eventually_all.mpr (fun v => (IsLocallyConstant.iff_eventually_eq _).mp (hv' v) x)] with y hy
      exact Finset.prod_congr rfl (fun v _ => hy v)
    have he : Sigma.mk (G.indices S i) ⁻¹' Z.originalDomain h = a ⁻¹' (Z.heightImage i : Set _) :=
      Set.ext (fun x => Z.originalDomain_component h hv i x)
    change IsClopen (Sigma.mk (G.indices S i) ⁻¹' Z.originalDomain h)
    rw [he]
    refine ⟨isOpen_compl_iff.mp ?_,ha _⟩
    rw [← Set.preimage_compl]
    exact ha _
  exact ⟨isClosed_sigma_iff.mpr fun j => (hs j).isClosed,isOpen_sigma_iff.mpr fun j => (hs j).isOpen⟩

omit [DecidableEq (Place F)] in
include hv in
theorem mem_originalDomain_of_unipotent (x : Z.Domain S)
    (hx : GeometricTests.forgetHeight Z S x ∈ UnipotentLocalization.unipotentTranslates Z S) :
    x ∈ Z.originalDomain h := by
  obtain ⟨j,y⟩ := x
  obtain ⟨t,u,hu,he⟩ := hx
  change G.ComponentPoints S j at u
  let k : G.Indices V := fun v => j ⟨v.val,h v.property⟩
  let z : Z.Points V := fun v => t ⟨v.val,h v.property⟩
  let b : G.ComponentPoints V k := fun v => u ⟨v.val,h v.property⟩
  change (fun v : V => y.val ⟨v.val,h v.property⟩) ∈ Z.domain V k
  change y.val = Z.embedAt S j t * u at he
  rw [he]
  exact (Z.domain V k).mul_mem ((centralHeight Z).2.2.2 V k z)
    (Z.unipotent_mem_domain hv k b fun v => hu ⟨v.val,h v.property⟩)

end GlobalCentralTorus

namespace DistributionBasis

variable [DecidableEq (Place F)] {T : GeometricTests ζ V} {U : GeometricTests ζ S}
    {D : DistributionBasis ζ V T} {E : DistributionBasis ζ S U}

/-- Agreement on the original height domain suffices even for distributions
that can see transverse derivatives. -/
theorem eval_originalDomain (h : V ⊆ S) (hv : ∀ w, Sum.inl w ∈ V) {p : ζ.Part S}
    (hp : ζ.IsUnipotentPart S p) (d : E.U p) (f g : U.space)
    (he : Set.EqOn f.val g.val (Z.originalDomain h)) : d.val f = d.val g := by
  let := GeometricTests.domainTopology Z S
  rw [← sub_eq_zero,← map_sub]
  apply UnipotentLocalization.unipotentSupported_of_mem_span (D := E) hp d
  have hf : Function.support (f - g).val ⊆ (Z.originalDomain h)ᶜ := by
    intro x hx hx'
    exact hx (sub_eq_zero.mpr (he hx'))
  have hc := closure_minimal hf (Z.isClopen_originalDomain h hv).isOpen.isClosed_compl
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ hu
  exact hc hx (Z.mem_originalDomain_of_unipotent h hv x hu)

/-- In a product evaluation the extension off the original height domain
may be chosen arbitrarily if it belongs to the enlarged test space. -/
theorem endoscopic_tensor_of_restriction (P : GlobalCentralTorus.UnramifiedProduct D E)
    (I : P.Indexed) (d : D.ΔE) (l : I.Stable)
    (hp : ζ.IsUnipotentPart S (I.productE d l).1) (f : T.space) (g : P.tests) (t : U.space)
    (he : Set.EqOn t.val (P.tensor f g).val (Z.originalDomain P.subset)) :
    E.endoscopic (I.productE d l) t = D.endoscopic d f * I.stableOrbital l g :=
  (eval_originalDomain (E := E) P.subset T.arch hp (E.B _ (I.productE d l).2) t _ he).trans
    (I.productE_apply d l f g)

end DistributionBasis
end Langlands.Stabilization.Geometric
