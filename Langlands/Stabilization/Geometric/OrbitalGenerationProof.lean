import Langlands.Stabilization.Geometric.OrbitalGeneration
import Langlands.Stabilization.Geometric.CoefficientRecursionProof

/-! # Generation of the proper orbital sums by induction on auxiliary groups

The support argument at a fixed setting (generation of the residual and the
support bounds) and the inversion of the transfer rows that it uses are proved
here as private lemmas, followed by the projection argument through stable
restriction and the induction on `GlobalKGroup.inductionRank`. -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

namespace DistributionBasis

private theorem mapped {ι I M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (A : Module.Basis ι ℂ M) (e : ι ↪ I) (x : M)
    (g : M →ₗ[ℂ] N) (v : I → N) (hv : ∀ i, v (e i) = g (A i)) :
    Finsupp.linearCombination ℂ v (Finsupp.embDomain e (A.repr x)) = g x := by
  have h : v ∘ e = g ∘ A := funext hv
  rw [Finsupp.linearCombination_embDomain, h, ← Finsupp.apply_linearCombination,
    A.linearCombination_repr]

private theorem compose {ι κ I J M : Type*} [AddCommGroup M] [Module ℂ M]
    (A : Module.Basis ι ℂ M) (B : Module.Basis κ ℂ M) (e : ι ↪ I) (d : κ ↪ J)
    (v : I → J →₀ ℂ) (hv : ∀ i, v (e i) = Finsupp.embDomain d (B.repr (A i)))
    (k : κ) (j : J) :
    (∑ i ∈ (Finsupp.embDomain e (A.repr (B k))).support,
      (Finsupp.embDomain e (A.repr (B k))) i * v i j) = Finsupp.single (d k) (1 : ℂ) j := by
  let g := (Finsupp.lmapDomain ℂ ℂ d).comp B.repr.toLinearMap
  have hg : ∀ i, v (e i) = g (A i) := by
    intro i
    rw [hv, Finsupp.embDomain_eq_mapDomain]
    rfl
  have h := congrArg (fun c : J →₀ ℂ => c j) (mapped A e (B k) g v hg)
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, g, LinearMap.comp_apply, LinearEquiv.coe_coe,
    B.repr_self, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] using h

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V}

/-- The inverse rows followed by the transfer rows give the identity matrix. -/
private theorem inverse_transfer (D : DistributionBasis ζ V T) (γ γ' : D.Γ) :
    (∑ δ ∈ (D.inverse γ).support, D.inverse γ δ * D.transfer δ γ') =
      Finsupp.single γ (1 : ℂ) γ' :=
  compose (D.B γ.1) (D.A γ.1) (Function.Embedding.sigmaMk γ.1)
    (Function.Embedding.sigmaMk γ.1) D.transfer (fun _ => rfl) γ.2 γ'

end DistributionBasis

variable {F : Type u} [Field F] [NumberField F]

namespace OrbitalLevis

variable {A : CoefficientCase.{u,v,w,r} F} (L : OrbitalLevis A)

private theorem inverse_ind (I : LeviInduction A) (μ : I.M.D.Γ) (p : A.ζ.Part A.V) :
    I.indΓ μ p = ∑ ν ∈ (I.M.D.inverse μ).support, I.M.D.inverse μ ν • I.indΔ ν p := by
  have h : (∑ ν ∈ (I.M.D.inverse μ).support, I.M.D.inverse μ ν • I.M.D.transfer ν) =
      Finsupp.single μ (1 : ℂ) := by
    ext γ
    simpa only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] using
      I.M.D.inverse_transfer μ γ
  let t := Finsupp.linearCombination ℂ (fun γ => I.indΓ γ p)
  have he : ∀ ν, t (I.M.D.transfer ν) = I.indΔ ν p := by
    intro ν
    rw [LeviInduction.indΔ]
    rfl
  have hs := congrArg t h
  rw [map_sum] at hs
  simp only [map_smul, he] at hs
  rw [hs]
  simp only [t, Finsupp.linearCombination_single, one_smul]

private theorem ordinary_subset : L.Γ ⊆ L.ΓE := by
  rintro γ (h | ⟨i, μ, hm, hn⟩)
  · exact Or.inl ((coefficientRecursion A.C).2.2.2.2.2.1 h)
  · exact Or.inr ⟨i, μ, (coefficientRecursion (L.levi i).M.C).2.2.2.2.2.1 hm, hn⟩

private theorem ordinary_span_le (p : A.ζ.Part A.V) :
    Submodule.span ℂ (L.ordinaryGenerators p) ≤ Submodule.span ℂ (L.extendedGenerators p) := by
  apply Submodule.span_le.mpr
  rintro x (⟨γ, hγ, rfl⟩ | ⟨i, μ, hμ, rfl⟩)
  · have h := (A.D.B p).linearCombination_repr (A.D.A p γ)
    rw [← h, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Submodule.sum_mem
    intro δ hδ
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine Or.inl ⟨δ, Or.inl ⟨⟨p, γ⟩, hγ, ?_⟩, rfl⟩
    exact ne_of_eq_of_ne
      (Finsupp.embDomain_apply_self (Function.Embedding.sigmaMk p)
        ((A.D.B p).repr (A.D.A p γ)) δ) (Finsupp.mem_support_iff.mp hδ)
  · rw [inverse_ind (L.levi i) μ p]
    apply Submodule.sum_mem
    intro ν hν
    apply Submodule.smul_mem
    exact Submodule.subset_span (s := L.extendedGenerators p)
      (Or.inr ⟨i, ν, Or.inl ⟨μ, hμ, Finsupp.mem_support_iff.mp hν⟩, rfl⟩)

private theorem generator {U J : Type*} [AddCommGroup U] [Module ℂ U]
    (B : Module.Basis J ℂ U) (j : J) {S : Set U} {x : U}
    (hx : x ∈ Submodule.span ℂ S) (hn : B.repr x j ≠ 0) :
    ∃ y ∈ S, B.repr y j ≠ 0 := by
  by_contra! h
  have hs : Submodule.span ℂ S ≤ LinearMap.ker (B.coord j) :=
    Submodule.span_le.mpr (fun y hy => h y hy)
  exact hn (hs hx)

private theorem same_index {U J : Type*} [AddCommGroup U] [Module ℂ U]
    (B : Module.Basis J ℂ U) {i j : J} (hn : B.repr (B i) j ≠ 0) : i = j := by
  rw [Module.Basis.repr_self] at hn
  exact Classical.byContradiction fun h => hn (Finsupp.single_eq_of_ne (Ne.symm h))

private theorem ordinary_mem (hi : L.InvariantGenerated) (γ : A.D.Γ)
    (hn : A.C.a γ ≠ 0) : γ ∈ L.Γ := by
  obtain ⟨p, γ⟩ := γ
  have h : (A.D.A p).repr (A.C.invariantBlocks orbital p) γ ≠ 0 := by
    rw [CoefficientFamilies.invariantBlocks, LinearEquiv.apply_symm_apply]
    exact hn
  obtain ⟨x, hx, hne⟩ := generator (A.D.A p) γ (hi p) h
  rcases hx with ⟨j, hj, rfl⟩ | ⟨i, μ, hm, rfl⟩
  · cases same_index _ hne
    exact Or.inl hj
  · exact Or.inr ⟨i, μ, hm, hne⟩

private theorem delta_mem (p : A.ζ.Part A.V) (δ : A.D.delta p) {x : A.D.U p}
    (hx : x ∈ Submodule.span ℂ (L.extendedGenerators p))
    (hn : (A.D.B p).repr x δ ≠ 0) : (⟨p, δ⟩ : A.D.ΔE) ∈ L.ΔE := by
  obtain ⟨y, hy, hne⟩ := generator (A.D.B p) δ hx hn
  rcases hy with ⟨j, hj, rfl⟩ | ⟨i, ν, hν, rfl⟩
  · cases same_index _ hne
    exact Or.inl hj
  · exact Or.inr ⟨i, ν, hν, hne⟩

private theorem gamma_mem (p : A.ζ.Part A.V) (γ : A.D.gamma p) {x : A.D.U p}
    (hx : x ∈ Submodule.span ℂ (L.extendedGenerators p))
    (hn : (A.D.A p).repr x γ ≠ 0) : (⟨p, γ⟩ : A.D.Γ) ∈ L.ΓE := by
  obtain ⟨y, hy, hne⟩ := generator (A.D.A p) γ hx hn
  rcases hy with ⟨δ, hδ, rfl⟩ | ⟨i, ν, hν, rfl⟩
  · refine Or.inl ⟨⟨p, δ⟩, hδ, ?_⟩
    exact ne_of_eq_of_ne
      (Finsupp.embDomain_apply_self (Function.Embedding.sigmaMk p)
        ((A.D.A p).repr (A.D.B p δ)) γ) hne
  · right
    by_contra h
    apply hne
    simp only [LeviInduction.indΔ, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun μ hμ => mul_eq_zero_of_right _ ?_
    exact Classical.byContradiction fun hm =>
      h ⟨i, μ, ⟨ν, hν, Finsupp.mem_support_iff.mp hμ⟩, hm⟩

private theorem residual_mem (hi : L.InvariantGenerated) (hp : L.ProperGenerated) :
    L.ResidualGenerated :=
  fun p => Submodule.sub_mem _ (L.ordinary_span_le p (hi p)) (hp p)

private theorem covers (hi : L.InvariantGenerated) (hp : L.ProperGenerated) :
    A.C.Covers orbital L.ΓE L.ΔE := by
  refine ⟨fun γ hn => L.ordinary_subset (L.ordinary_mem hi γ hn), ?_, ?_⟩
  · rintro ⟨p, γ⟩ hn
    by_cases h : A.G.toMultipleGroup.IsQuasiSplit
    · have he := ((coefficientRecursion A.C).2.2.2.2.1 h orbital p).1
      change A.C.endoscopicCoordinates orbital p γ ≠ 0 at hn
      rw [he] at hn
      exact L.ordinary_subset (L.ordinary_mem hi ⟨p, γ⟩ hn)
    · apply L.gamma_mem p γ (hp p)
      simpa only [CoefficientFamilies.endoscopicCoordinates, CoefficientFibre.endoscopicCoeff,
        decide_eq_false h, Bool.false_eq_true, ite_false, add_zero] using hn
  · rintro _ ⟨p, δ⟩ hn
    exact L.delta_mem p δ (L.residual_mem hi hp p) hn

end OrbitalLevis

namespace AuxiliaryTransfer

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {V : Finset (Place F)} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (E : AuxiliaryTransfer D)

private theorem image_of_eq (p : ζ.Part V) (d : ↥E.basis.Δ) (j : D.delta p)
    (h : E.image d = some ⟨p, j⟩) : E.imageVector p d.val = D.B p j := by
  have he : ∃ k : D.delta p, E.image d = some ⟨p, k⟩ := ⟨j, h⟩
  have hk : he.choose = j := by
    have hj : (⟨p, he.choose⟩ : D.ΔE) = ⟨p, j⟩ := Option.some.inj (he.choose_spec.symm.trans h)
    exact eq_of_heq (Sigma.mk.inj hj).2
  rw [imageVector, dite_eq_left d.property, dite_eq_left he, hk]

private theorem image_of_ne (p : ζ.Part V) (d : E.basis.ΔE)
    (h : E.imageVector p d ≠ 0) : ∃ hs : d ∈ E.basis.Δ,
      ∃ j : D.delta p, E.image ⟨d, hs⟩ = some ⟨p, j⟩ := by
  unfold imageVector at h
  split at h
  · rename_i hs
    split at h
    · exact ⟨hs, by assumption⟩
    · exact (h rfl).elim
  · exact (h rfl).elim

private theorem project_basis (p : ζ.Part V) (q : E.character.Part V) (d : E.basis.delta q) :
    E.project p q (E.basis.B q d) = E.imageVector p ⟨q, d⟩ := by
  simp only [project, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
    Finsupp.linearCombination_single, one_smul]

end AuxiliaryTransfer

namespace OrbitalLevis

variable {A : CoefficientCase.{u,v,w,r} F} (L : OrbitalLevis A)

private theorem project_mem (e : A.C.proper.reps.Index)
    {B : CoefficientFamilies.{u,v,w,r} (A.C.proper.aux e).basis}
    (K : OrbitalLevis (A.auxiliary e B)) (hu : A.Uses e B)
    (hr : ∀ i, (K.levi i).RestrictionLaws) (ht : L.InductionTransfer e K)
    (p : A.ζ.Part A.V) (q : (A.C.proper.aux e).character.Part A.V) :
    Submodule.span ℂ (K.extendedGenerators q) ≤
      (Submodule.span ℂ (L.extendedGenerators p)).comap ((A.C.proper.aux e).project p q) := by
  let E := A.C.proper.aux e
  apply Submodule.span_le.mpr
  rintro x hx
  change E.project p q x ∈ Submodule.span ℂ (L.extendedGenerators p)
  rcases hx with ⟨d, hd, rfl⟩ | ⟨i, ν, hν, rfl⟩
  · erw [E.project_basis p q d]
    by_cases hz : E.imageVector p ⟨q, d⟩ = 0
    · rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨hs, j, hj⟩ := E.image_of_ne p ⟨q, d⟩ hz
    let y : ↥E.basis.Δ := ⟨⟨q, d⟩, hs⟩
    erw [E.image_of_eq p y j hj]
    apply Submodule.subset_span
    exact Or.inl ⟨j, Or.inr ⟨⟨e, y⟩, (hu y).1.mpr ⟨hd, hs⟩, hj⟩, rfl⟩
  · by_cases hs : ν ∈ (K.levi i).M.D.Δ
    · rcases ht i ν ⟨hν, hs⟩ p q with hz | ⟨j, η, hη, he⟩
      · rw [hz]
        exact Submodule.zero_mem _
      · rw [he]
        apply Submodule.subset_span
        refine Or.inr ⟨j, η, ?_, rfl⟩
        exact hη.elim (fun h => h.2.1) Or.inr
    · suffices E.project p q ((K.levi i).indΔ ν q) = 0 by
        rw [this]
        exact Submodule.zero_mem _
      erw [AuxiliaryTransfer.project, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Finsupp.linearCombination_apply, Finsupp.sum]
      apply Finset.sum_eq_zero
      intro d hd
      have hn : (⟨q, d⟩ : E.basis.ΔE) ∉ E.basis.Δ := fun h =>
        hs (((hr i).2.2 ⟨q, d⟩ ν (Finsupp.mem_support_iff.mp hd)).mp h)
      rw [AuxiliaryTransfer.imageVector, dite_eq_right hn, smul_zero]

end OrbitalLevis

namespace CoefficientCase

variable (A : CoefficientCase.{u,v,w,r} F)

private abbrev SourcePart := Σ e, (A.C.proper.aux e).character.Part A.V

private abbrev SourceIndex := Σ x : A.SourcePart, (A.C.proper.aux x.1).basis.delta x.2

private def sourceIndex (p : A.ζ.Part A.V) (x : A.C.proper.Fibre p) : A.SourceIndex :=
  ⟨⟨x.val.1.1, x.val.1.2.val.1⟩, x.val.1.2.val.2⟩

private theorem source_injective (p : A.ζ.Part A.V) :
    Function.Injective (A.sourceIndex p) := by
  rintro ⟨⟨⟨e, ⟨⟨q, d⟩, hs⟩⟩, j⟩, hj⟩ ⟨⟨⟨e', ⟨⟨q', d'⟩, hs'⟩⟩, j'⟩, hj'⟩ h
  change (⟨⟨e, q⟩, d⟩ : A.SourceIndex) = ⟨⟨e', q'⟩, d'⟩ at h
  cases h
  have he : (⟨p, j⟩ : A.D.ΔE) = ⟨p, j'⟩ := Option.some.inj (hj.symm.trans hj')
  cases he
  rfl

variable (B : ∀ e, CoefficientFamilies.{u,v,w,r} (A.C.proper.aux e).basis)

private def contribution (p : A.ζ.Part A.V) (x : A.SourceIndex) : A.D.U p :=
  let E := A.C.proper.aux x.1.1
  (B x.1.1).residualCoordinates orbital x.1.2 x.2 •
    ((E.weight : ℂ) • E.imageVector p ⟨x.1.2, x.2⟩)

private def active (t : A.SourcePart) := ((B t.1).residualCoordinates orbital t.2).support

private def blocks (p : A.ζ.Part A.V) : Finset A.SourcePart :=
  (A.C.lowerFibre orbital p).support.image (fun x => (A.sourceIndex p x).1)

private theorem proper_eq (hu : ∀ e, A.Uses e (B e)) (p : A.ζ.Part A.V) :
    A.C.properSum orbital p =
      ∑ t ∈ A.blocks p, ∑ d ∈ A.active B t, A.contribution B p ⟨t, d⟩ := by
  let s := (A.C.lowerFibre orbital p).support
  have coeff (x : A.C.proper.Fibre p) :
      A.C.lowerFibre orbital p x =
        (B x.val.1.1).residualCoordinates orbital x.val.1.2.val.1 x.val.1.2.val.2 :=
    (hu x.val.1.1 x.val.1.2).2.1
  have hs : s.image (A.sourceIndex p) ⊆ (A.blocks p).sigma (A.active B) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
    have h := Finsupp.mem_support_iff.mp hx
    rw [coeff] at h
    exact Finsupp.mem_support_iff.mpr h
  have hz : ∀ y ∈ (A.blocks p).sigma (A.active B),
      y ∉ s.image (A.sourceIndex p) → A.contribution B p y = 0 := by
    rintro ⟨⟨e, q⟩, d⟩ hy hn
    have hd : (B e).residualCoordinates orbital q d ≠ 0 :=
      Finsupp.mem_support_iff.mp (Finset.mem_sigma.mp hy).2
    have h0 : (A.C.proper.aux e).imageVector p ⟨q, d⟩ = 0 := by
      by_contra hne
      obtain ⟨hs', j, hj⟩ := (A.C.proper.aux e).image_of_ne p ⟨q, d⟩ hne
      let x : A.C.proper.Fibre p := ⟨(⟨e, ⟨⟨q, d⟩, hs'⟩⟩, j), hj⟩
      have hx : x ∈ s := Finsupp.mem_support_iff.mpr (ne_of_eq_of_ne (coeff x) hd)
      exact hn (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    simp only [contribution, h0, smul_zero]
  rw [← Finset.sum_sigma, ← Finset.sum_subset hs hz, Finset.sum_image (A.source_injective p).injOn]
  unfold CoefficientFamilies.properSum CoefficientFibre.proper
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [coeff]
  have he := (A.C.proper.aux x.val.1.1).image_of_eq p x.val.1.2 x.val.2 x.property
  dsimp only [contribution, sourceIndex]
  rw [he]
  rfl

private theorem contribution_eq (p : A.ζ.Part A.V) (t : A.SourcePart) :
    (∑ d ∈ A.active B t, A.contribution B p ⟨t, d⟩) =
      ((A.C.proper.aux t.1).weight : ℂ) • (A.C.proper.aux t.1).project p t.2
        (CoefficientFibre.residual ((A.C.proper.aux t.1).basis.A t.2)
          ((B t.1).invariant orbital t.2) ((B t.1).properSum orbital t.2)) := by
  simp only [AuxiliaryTransfer.project, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)

end CoefficientCase

private theorem OrbitalLevis.proper_generated {A : CoefficientCase.{u,v,w,r} F}
    (L : OrbitalLevis A) (B : ∀ e, CoefficientFamilies.{u,v,w,r} (A.C.proper.aux e).basis)
    (K : ∀ e, OrbitalLevis (A.auxiliary e (B e)))
    (hu : ∀ e, A.Uses e (B e)) (hr : ∀ e i, ((K e).levi i).RestrictionLaws)
    (ht : ∀ e, L.InductionTransfer e (K e))
    (ih : ∀ e, (K e).ResidualGenerated) : L.ProperGenerated := by
  intro p
  rw [A.proper_eq B hu]
  apply Submodule.sum_mem
  intro t _
  rw [A.contribution_eq B]
  apply Submodule.smul_mem
  exact L.project_mem t.1 (K t.1) (hu t.1) (hr t.1) (ht t.1) p t.2 (ih t.1 t.2)

theorem orbitalGeneration : OrbitalGenerationStatement.{u,v,w,r} := by
  intro F _ _ S b L hu hi hr ht j
  apply (measure fun i : ↥S.settings => i.val.G.inductionRank).wf.induction j
  intro i ih
  have hstep (e : (S.transfers i).reps.Index) : (L (S.next i e)).ResidualGenerated :=
    (ih (S.next i e) ((coefficientRecursion (S.families i (b i))).1 e)).2.1
  have hp := (L i).proper_generated
    (fun e => S.families (S.next i e) (b (S.next i e)))
    (fun e => L (S.next i e)) (hu i) (fun e => hr (S.next i e)) (ht i) hstep
  exact ⟨hp, (L i).residual_mem (hi i) hp, (L i).covers (hi i) hp⟩

end Langlands.Stabilization.Geometric
