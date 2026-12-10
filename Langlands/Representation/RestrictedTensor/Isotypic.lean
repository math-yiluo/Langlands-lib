import Langlands.Representation.CommutingFamilyUniqueness
import Langlands.Representation.RestrictedTensor.CyclicEvaluationEquivariant

/-!
# Isotypy for the restricted product

Local isotypy and fixedness by full reference tails give isotypy for the restricted
tensor product when the reference subgroups have one-dimensional local fixed spaces
at almost all indices.
-/

noncomputable section
open scoped Classical TensorProduct

namespace Langlands.RestrictedTensor

open CommutingFamily CyclicEvaluation

universe uK uI uG uV uW

private theorem mem_of_isImage_operators
    {K : Type uK} [Field K] {G : Type uG} [Monoid G]
    {V : Type uV} [AddCommGroup V] [Module K V]
    {W : Type uW} [AddCommGroup W] [Module K W]
    (τ : Representation K G W) (σ : Representation K G V) [τ.IsIrreducible]
    (hscalar : ∀ f : τ.IntertwiningMap τ, ∃ c : K, f = c • Representation.IntertwiningMap.id τ)
    (hiso : ⨆ f : τ.IntertwiningMap σ, LinearMap.range f.toLinearMap = ⊤)
    {w : W} (hw : w ≠ 0) (U : Submodule K V)
    (hstable : ∀ a : MonoidAlgebra K G, ∀ v ∈ U, σ.asAlgebraHom a v ∈ U)
    (x : V)
    (hmem : ∀ a : MonoidAlgebra K G, IsImage τ σ w (σ.asAlgebraHom a x) →
      σ.asAlgebraHom a x ∈ U) : x ∈ U := by
  obtain ⟨t, rfl⟩ := evalHom_surjective τ σ hiso x
  let c := Module.Basis.ofVectorSpace K W
  let coords := TensorProduct.equivFinsuppOfBasisRight c t
  have hextract (j : _) :
      ∃ a : MonoidAlgebra K G, σ.asAlgebraHom a (evalHom τ σ t) = coords j w := by
    obtain ⟨a, ha⟩ := exists_asAlgebraHom_eq_on τ hscalar ((c.coord j).smulRight w)
      (coords.support.image c)
    refine ⟨a, ?_⟩
    have hproj : LinearMap.lTensor _ (τ.asAlgebraHom a) t =
        LinearMap.lTensor _ ((c.coord j).smulRight w) t := by
      rw [lTensor_eq_sum c, lTensor_eq_sum c]
      exact Finsupp.sum_congr fun l hl => by rw [ha (c l) (Finset.mem_image_of_mem c hl)]
    rw [← evalHom_lTensor, hproj, lTensor_smulRight, evalHom_tmul]
    change _ = (TensorProduct.equivFinsuppOfBasisRight c t j) w
    rw [TensorProduct.equivFinsuppOfBasisRight_apply]
  have hsum : t = coords.sum (fun j f => f ⊗ₜ c j) := by
    simpa [coords] using lTensor_eq_sum c (LinearMap.id : W →ₗ[K] W) t
  suffices h : evalHom τ σ (coords.sum fun j f => f ⊗ₜ c j) ∈ U by
    rwa [← hsum] at h
  rw [map_finsuppSum]
  apply U.sum_mem
  intro j _
  obtain ⟨a, ha⟩ := hextract j
  obtain ⟨b, hb⟩ := exists_asAlgebraHom_apply_eq τ hw (c j)
  have haU := hmem a ⟨coords j, ha.symm⟩
  have h := hstable b _ haU
  rwa [ha, ← intertwining_asAlgebraHom, hb, ← evalHom_tmul] at h

section Product

variable {K : Type uK} [Field K] {ι : Type uI}
  {G : ι → Type uG} [∀ i, Group (G i)]
  {V : Type uV} [AddCommGroup V] [Module K V]
  {W : ι → Type uW} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
  (H : ∀ i, Subgroup (G i)) (π : Representation K (RestrictedGroup G H) V)
  (τ : ∀ i, Representation K (G i) (W i))
  (E : Finset ι) (w : ∀ i, W i) (hw : ∀ i, w i ≠ 0)
  (hfix : ∀ i ∉ E, ∀ g ∈ H i, τ i g (w i) = w i)

include hw in
private theorem isImage_of_localImages [∀ i, (τ i).IsIrreducible]
    {S : Finset ι} (hES : E ⊆ S) (y : V)
    (hy : ∀ i, IsImage (τ i) (localAction H π i) (w i) y)
    (htail : ∀ t ∈ tailReferenceSubgroup H S, π t y = y) :
    IsImage (representation H τ E w hfix) π (pure E w ⟨S, hES⟩ (fun i => w i)) y := by
  choose f hf using hy
  let gen i := Cyclic.generator (localAction H π i) y
  have hmem (i : ι) (v : W i) : f i v ∈ (Cyclic.orbitSpan (localAction H π i) y).toSubmodule := by
    obtain ⟨a, rfl⟩ := exists_asAlgebraHom_apply_eq (τ i) (hw i) v
    rw [intertwining_asAlgebraHom, hf i, ← Cyclic.range_algebraEvaluation]
    exact LinearMap.mem_range.mpr ⟨a, rfl⟩
  let m (i : ι) : W i →ₗ[K] (Cyclic.orbitSpan (localAction H π i) y).toSubmodule :=
    (f i).toLinearMap.codRestrict _ (hmem i)
  have hm (i : ι) : m i (w i) = gen i := Subtype.ext (hf i)
  have hint (i : ι) (g : G i) : (m i).comp (τ i g) =
      ((Cyclic.orbitSpan (localAction H π i) y).toRepresentation g).comp (m i) := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ (f i) g v)
  have hgen : ∀ i ∉ S, ∀ g ∈ H i,
      (Cyclic.orbitSpan (localAction H π i) y).toRepresentation g (gen i) = gen i := by
    intro i hi g hg
    rw [← hm i, ← LinearMap.comp_apply, ← hint, LinearMap.comp_apply,
      hfix i (fun hiE => hi (hES hiE)) g hg]
  have hevent : ∀ᶠ i in Filter.cofinite, m i (w i) = gen i :=
    Filter.Eventually.of_forall hm
  let toCyclic : (representation H τ E w hfix).IntertwiningMap (tensorAction H π y S hgen) :=
    { toLinearMap := map E S w gen m hevent
      isIntertwining' := map_intertwines H τ _ E S w gen hfix hgen m hevent hint }
  refine ⟨(evalIntertwiner H π y S hgen htail).comp toCyclic, ?_⟩
  change eval (localAction H π) (localAction_commuting H π) y S
    (map E S w gen m hevent (pure E w ⟨S, hES⟩ (fun i => w i))) = y
  rw [map_pure_of_preserves E S w gen m hevent ⟨S, hES⟩ (Finset.Subset.refl S)
    (fun i _ => hm i)]
  simp only [hm]
  exact eval_generator (localAction H π) (localAction_commuting H π) y S _

/-- If each local restriction is isotypic, and every vector is fixed by some full
reference tail, the ranges of intertwiners from the restricted tensor product
span the ambient representation, provided the local types are irreducible with scalar
self-intertwiners and the reference fixed spaces are almost all lines. -/
def LocalIsotypyAssembly : Prop :=
  (∀ i, (τ i).IsIrreducible) →
  (∀ i, w i ≠ 0) →
  (∀ i, ∀ f : (τ i).IntertwiningMap (τ i),
    ∃ c : K, f = c • Representation.IntertwiningMap.id (τ i)) →
  (∀ i, ⨆ f : (τ i).IntertwiningMap (localAction H π i),
    LinearMap.range f.toLinearMap = ⊤) →
  (∀ᶠ i in Filter.cofinite, ∀ v : W i,
    (∀ g ∈ H i, τ i g v = v) → ∃ c : K, v = c • w i) →
  (∀ x : V, ∃ S : Finset ι, ∀ t ∈ tailReferenceSubgroup H S, π t x = x) →
  ⨆ f : (representation H τ E w hfix).IntertwiningMap π, LinearMap.range f.toLinearMap = ⊤

theorem iSup_range_intertwiningMap_eq_top_of_local_isotypic :
    LocalIsotypyAssembly H π τ E w hfix := by
  intro hirr hw hscalar hiso hline hsmooth
  let _ : ∀ i, (τ i).IsIrreducible := hirr
  let ρ := representation H τ E w hfix
  let U : Submodule K V := ⨆ f : ρ.IntertwiningMap π, LinearMap.range f.toLinearMap
  have hrange (f : ρ.IntertwiningMap π) (z : Space K W E w) : f z ∈ U :=
    (le_iSup (fun f : ρ.IntertwiningMap π => LinearMap.range f.toLinearMap) f)
      (LinearMap.mem_range_self f.toLinearMap z)
  have hstable (g : RestrictedGroup G H) : U ≤ U.comap (π g) := by
    refine iSup_le fun f => ?_
    rintro v ⟨z, rfl⟩
    change π g (f z) ∈ U
    rw [← f.isIntertwining]
    exact hrange f (ρ g z)
  have halg (i : ι) (a : MonoidAlgebra K (G i)) (v : V) (hv : v ∈ U) :
      (localAction H π i).asAlgebraHom a v ∈ U := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, LinearMap.zero_apply]; exact U.zero_mem
    | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact U.add_mem ha hb
    | single g c =>
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
      exact U.smul_mem c (hstable _ hv)
  obtain ⟨B, hB⟩ := exists_finset_of_eventually hline
  apply top_unique
  intro x _
  obtain ⟨A, hA⟩ := hsmooth x
  let S := E ∪ (A ∪ B)
  have hES : E ⊆ S := Finset.subset_union_left
  have hAS : A ⊆ S := Finset.subset_union_left.trans Finset.subset_union_right
  have hBS : B ⊆ S := Finset.subset_union_right.trans Finset.subset_union_right
  have hstep (F : Finset ι) (hFS : F ⊆ S) (y : V)
      (hy : ∀ t ∈ tailReferenceSubgroup H S, π t y = y)
      (himage : ∀ i ∉ F, IsImage (τ i) (localAction H π i) (w i) y) : y ∈ U := by
    induction F using Finset.induction_on generalizing y with
    | empty =>
      obtain ⟨f, rfl⟩ := isImage_of_localImages H π τ E w hw hfix hES y (by simpa using himage) hy
      exact hrange f _
    | insert i F hi ih =>
      have hiS := hFS (Finset.mem_insert_self i F)
      refine mem_of_isImage_operators (τ i) (localAction H π i) (hscalar i) (hiso i)
        (hw i) U (halg i) y fun a ha => ?_
      apply ih (Finset.subset_insert i F |>.trans hFS)
      · intro t ht
        have h := LinearMap.congr_fun (commute_localAlgebra H π t i (ht.1 i hiS) a).eq y
        simpa only [Module.End.mul_apply, hy t ht] using h
      · intro j hj
        by_cases hij : i = j
        · subst j
          exact ha
        · refine (himage j (by simp [Ne.symm hij, hj])).of_commute _ ?_
          exact asAlgebraHom_commute _ (localAction_commuting H π) hij a
  have hx (t : RestrictedGroup G H) (ht : t ∈ tailReferenceSubgroup H S) : π t x = x :=
    hA t ⟨fun i hi => ht.1 i (hAS hi), fun i _ => tailReferenceSubgroup_integral H S ht i⟩
  apply hstep S (Finset.Subset.refl S) x hx
  intro i hi
  apply isImage_of_fixed (τ i) (localAction H π i) (hscalar i) (hiso i)
    (H i) (w i) (hB i (fun hiB => hi (hBS hiB)))
  intro g hg
  apply hx
  refine ⟨fun j hj => ?_, fun j _ => ?_⟩
  · simp [RestrictedProduct.mulSingleMonoidHom, show j ≠ i from fun h => hi (h ▸ hj)]
  · by_cases h : j = i
    · subst j
      simpa [RestrictedProduct.mulSingleMonoidHom] using hg
    · simp [RestrictedProduct.mulSingleMonoidHom, h]

end Product

end Langlands.RestrictedTensor
