import Langlands.Stabilization.Local.FixedNorm
import Langlands.Endoscopy.LocalDuality.ComponentsProof
import Langlands.Topology.ComplexCharacterExtension

/-! # The norm image by restriction to the kernel of the lattice trace -/

noncomputable section
namespace Langlands.Stabilization.Local.FixedNorm

open Endoscopy Endoscopy.Nonstandard TwistedTerms Multiplicative
open private exists_additive_log from Langlands.Endoscopy.LocalDuality.ComponentsProof

universe u

variable {Γ : Type u} [Group Γ] [Fintype Γ] {D : BasedDatum.{0,0,0}}
  (σ : Γ →* D.datum.Aut) (N : Subgroup (DualTorus D)) [N.Normal]
  (hN : ∀ g, N ≤ N.comap (dualAction D (σ g)).toMonoidHom)

/-- The norm of a point of the dual torus is fixed by every element of the group. -/
theorem product_fixed (t : DualTorus D) (g : Γ) :
    dualAction D (σ g) (product σ t) = product σ t := by
  unfold product
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun k => ?_
  change _ = dualAction D (σ (g * k)) t
  rw [map_mul, map_mul]
  rfl

/-- The trace `∑ g, σ g` on the cocharacter lattice, written multiplicatively. -/
private def traceY : Multiplicative D.Y →* Multiplicative D.Y :=
  ∏ g : Γ, (σ g).coweightMap.toAddMonoidHom.toMultiplicative

/-- The norm of `t` evaluates at `y` as `t` evaluates at the trace of `y`. -/
private theorem product_apply (t : DualTorus D) (y : Multiplicative D.Y) :
    product σ t y = t (traceY σ y) := by
  unfold product traceY
  rw [MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply, map_prod]
  rfl

/-- The norm map is continuous for the evaluation topology. -/
private theorem continuous_product : Continuous (product σ) := by
  apply (continuous_induced_rng (f := evaluation D)).mpr
  refine continuous_pi fun y => ?_
  change Continuous fun t => product σ t (ofAdd y)
  simp only [product_apply]
  exact (continuous_apply (traceY σ (ofAdd y)).toAdd).comp
    (show Continuous (evaluation D) from continuous_induced_dom)

/-- A projected norm lies in the identity component of the fixed points: a complex
one-parameter family of characters joins `1` to `t`, and its norms join `1` to the norm. -/
private theorem product_component (t : DualTorus D) :
    QuotientGroup.mk' N (product σ t) ∈ connectedComponentIn (fixed σ N hN) 1 := by
  have torsion (x : Submodule.torsion ℤ D.Y) : t (ofAdd x.val) = 1 := by
    obtain ⟨y, hx⟩ := x
    change t (ofAdd y) = 1
    rw [Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance, Submodule.mem_bot] at hx
    rw [hx, ofAdd_zero, map_one]
  obtain ⟨l, hl⟩ := exists_additive_log t torsion
  let f (z : ℂ) : DualTorus D :=
    Complex.expMonoidHom.toHomUnits.comp (z • l).toAddMonoidHom.toMultiplicative
  have hf : Continuous f := by
    apply (continuous_induced_rng (f := evaluation D)).mpr
    refine continuous_pi fun y => Units.isEmbedding_val₀.continuous_iff.mpr ?_
    change Continuous (fun z : ℂ => Complex.exp (z * l y))
    exact Complex.continuous_exp.comp (continuous_id.mul continuous_const)
  have h0 : f 0 = 1 := by
    refine MonoidHom.ext fun y => Units.ext ?_
    change Complex.exp (0 * l y.toAdd) = 1
    rw [zero_mul, Complex.exp_zero]
  have h1 : f 1 = t := by
    refine MonoidHom.ext fun y => Units.ext ?_
    change Complex.exp (1 * l y.toAdd) = (t y : ℂ)
    rw [one_mul, hl, ofAdd_toAdd]
  let F (z : ℂ) := QuotientGroup.mk' N (product σ (f z))
  have cF : Continuous F := QuotientGroup.continuous_mk.comp ((continuous_product σ).comp hf)
  have hF : Set.range F ⊆ fixed σ N hN := by
    rintro _ ⟨z, rfl⟩ g
    exact congrArg (QuotientGroup.mk' N) (product_fixed σ (f z) g)
  have : PreconnectedSpace ℂ := ⟨(convex_univ (𝕜 := ℝ)).isPreconnected⟩
  exact (isPreconnected_range cF).subset_connectedComponentIn
    ⟨0, by simp [F, h0, product]⟩ hF ⟨1, by simp only [F, h1]⟩

/-- If `y` is killed by `N` and has trace zero, then every representative of a point of the
identity component of the fixed points takes the value `1` at `y`. -/
private theorem trace_kernel {y : Multiplicative D.Y} (hy : ∀ t ∈ N, t y = 1)
    (hy0 : traceY σ y = 1) (t : DualTorus D)
    (ht : QuotientGroup.mk' N t ∈ connectedComponentIn (fixed σ N hN) 1) : t y = 1 := by
  let ev : DualTorus D →* ℂˣ := { toFun := (· y), map_one' := rfl, map_mul' := fun _ _ => rfl }
  let e := QuotientGroup.lift N ev (show N ≤ ev.ker from fun a ha => hy a ha)
  have ce : Continuous e := by
    apply (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    exact (continuous_apply y.toAdd).comp (show Continuous (evaluation D) from continuous_induced_dom)
  let C := connectedComponentIn (fixed σ N hN) 1
  have fin : (e '' C).Finite := by
    refine (Set.finite_coe_iff.mp (inferInstance : Finite (rootsOfUnity (Fintype.card Γ) ℂ))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    have hf := connectedComponentIn_subset (fixed σ N hN) 1 hx
    have he (g : Γ) : dualAction D (σ g) a y = a y := congrArg e (hf g)
    apply (mem_rootsOfUnity _ _).mpr
    change a y ^ Fintype.card Γ = 1
    have hp := product_apply σ a y
    unfold product at hp
    rw [hy0, map_one, MonoidHom.finsetProd_apply] at hp
    simpa only [he, Finset.prod_const, Finset.card_univ] using hp
  have pc : IsPreconnected (e '' C) :=
    isPreconnected_connectedComponentIn.image e ce.continuousOn
  have h1 : (1 : DualTorus D ⧸ N) ∈ fixed σ N hN := fun _ => map_one _
  exact (pc.isDiscrete_iff_subsingleton.mp fin.isDiscrete) ⟨_, ht, rfl⟩
    ⟨1, mem_connectedComponentIn h1, map_one e⟩

/-- A complex character of `B` that is trivial on the kernel of `f : B →* C` is the
composite of `f` with a complex character of `C`. -/
private theorem extend {B C : Type} [CommGroup B] [CommGroup C]
    (f : B →* C) (a : B →* ℂˣ) (ha : f.ker ≤ a.ker) : ∃ t : C →* ℂˣ, t.comp f = a := by
  let g := f.rangeRestrict
  have hg : g.ker ≤ a.ker := fun _ h => ha (congrArg Subtype.val h)
  let b : f.range →* ℂˣ := g.liftOfSurjective f.rangeRestrict_surjective ⟨a, hg⟩
  have hb (x : B) : b (g x) = a x := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  obtain ⟨t, ht⟩ := Topology.exists_complex_character_extension f.range.subtype
    Subtype.val_injective b
  refine ⟨t, MonoidHom.ext fun x => ?_⟩
  exact (DFunLike.congr_fun ht (g x)).trans (hb x)

/-- For an invariant subgroup cut out by lattice equations, the identity component of the
fixed points of the quotient is the image of the norm. -/
theorem norm_image : Statement.{u} := by
  intro Γ _ _ D σ N _ hN A hA
  apply Set.Subset.antisymm _ (by rintro _ ⟨t, rfl⟩; exact product_component σ N hN t)
  intro x hx
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective N x
  let i := A.toSubgroup.subtype
  have hk : ((traceY σ).comp i).ker ≤ (t.comp i).ker := by
    intro y hy
    exact trace_kernel σ N hN (y := i y) (fun a ha => (hA ▸ ha : a ∈ latticeAnnihilator A)
      _ y.property) hy t hx
  obtain ⟨s, hs⟩ := extend _ _ hk
  refine ⟨s, QuotientGroup.eq_iff_div_mem.mpr ?_⟩
  rw [hA]
  intro y hy
  rw [MonoidHom.div_apply, product_apply, div_eq_one]
  exact DFunLike.congr_fun hs ⟨y, hy⟩

end Langlands.Stabilization.Local.FixedNorm
