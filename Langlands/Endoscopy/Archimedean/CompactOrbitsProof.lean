import Langlands.Endoscopy.Archimedean.CompactOrbits
import Langlands.Representation.KFiniteDual
import Langlands.Representation.RealReductive.BiKFiniteTrace

/-! # Compact support in the dual of the maximal compact subgroup -/

noncomputable section

open Representation
open scoped MonoidAlgebra Classical

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

open FiniteVectors CompactSplitting KFiniteDual

variable {K : Type*} [Group K] [TopologicalSpace K]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : Representation ℂ K W} {Ω : Set (KType K)}

theorem typeSum_le {P : Submodule ℂ V}
    (h : ∀ τ ∈ Ω, ∀ F : τ.rep.IntertwiningMap ρ, ∀ x, F x ∈ P) :
    typeSum ρ Ω ≤ P := by
  refine iSup₂_le fun τ hτ => iSup_le fun F => ?_
  rintro _ ⟨x, rfl⟩
  exact h τ hτ F x

theorem mem_typeSum {τ : KType K} (hτ : τ ∈ Ω) (F : τ.rep.IntertwiningMap ρ) (x) :
    F x ∈ typeSum ρ Ω :=
  Submodule.mem_iSup_of_mem τ (Submodule.mem_iSup_of_mem hτ
    (range_le_isotypicPart _ _ F ⟨x, rfl⟩))

theorem map_typeSum (F : ρ.IntertwiningMap σ) {x} (hx : x ∈ typeSum ρ Ω) :
    F x ∈ typeSum σ Ω := by
  have h : typeSum ρ Ω ≤ (typeSum σ Ω).comap F.toLinearMap :=
    typeSum_le fun _ hτ T y => mem_typeSum hτ (F.comp T) y
  exact h hx

theorem typeSum_mono {Ω' : Set (KType K)} (h : Ω ⊆ Ω') :
    typeSum ρ Ω ≤ typeSum ρ Ω' :=
  typeSum_le fun _ hτ F x => mem_typeSum (h hτ) F x

theorem finite_of_typeSum {f : V} (hf : f ∈ typeSum ρ Ω) : IsFiniteVector ρ f := by
  have h : typeSum ρ Ω ≤ (FiniteVectors.subrepresentation ρ).toSubmodule := by
    refine typeSum_le fun τ _ F x => IsFiniteVector.map F ?_
    unfold IsFiniteVector
    infer_instance
  exact h hf

private theorem semisimple_sum (ρ : Representation ℂ K V) (Ω : Set (KType K)) :
    ∃ U : Subrepresentation ρ, U.toSubmodule = typeSum ρ Ω ∧
      U.toRepresentation.IsSemisimpleRepresentation := by
  refine ⟨⨆ τ : Ω, ⨆ F : τ.val.rep.IntertwiningMap ρ, F.range, ?_, ?_⟩
  · simp only [Langlands.Subrepresentation.toSubmodule_iSup]
    rw [iSup_subtype]
    rfl
  · apply CompactCoefficientClass.isSemisimpleRepresentation_iSup
    intro τ
    apply CompactCoefficientClass.isSemisimpleRepresentation_iSup
    intro F
    apply CompactCoefficientClass.isSemisimpleRepresentation_range
    have := τ.val.irreducible
    rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    infer_instance

omit [TopologicalSpace K] in
private theorem split_inclusion (i : ρ.IntertwiningMap σ) (hi : Function.Injective i)
    (hs : σ.IsSemisimpleRepresentation) :
    ∃ P : σ.IntertwiningMap ρ, ∀ x, P (i x) = x := by
  have := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp hs
  let j := IntertwiningMap.equivLinearMapAsModule ρ σ i
  have hj : Function.Injective j := hi
  obtain ⟨q, hq⟩ := exists_isCompl (LinearMap.range j)
  exact ⟨(IntertwiningMap.equivLinearMapAsModule σ ρ).symm
    (LinearMap.linearProjOfIsCompl q j hj hq),
    fun x => LinearMap.linearProjOfIsCompl_apply_left q j hj hq x⟩

private theorem sum_generates (U : Subrepresentation ρ) (hU : U.toSubmodule = typeSum ρ Ω)
    (P : U.toRepresentation.IntertwiningMap σ) (x : U.toSubmodule) :
    P x ∈ typeSum σ Ω := by
  let L := U.toSubmodule.subtype
  let Q := (typeSum σ Ω).comap P.toLinearMap
  have h : typeSum ρ Ω ≤ Q.map L := by
    refine typeSum_le fun τ hτ F y => ?_
    let T : τ.rep.IntertwiningMap U.toRepresentation :=
      { toLinearMap := F.toLinearMap.codRestrict U.toSubmodule (fun z => by
          rw [hU]
          exact mem_typeSum hτ F z)
        isIntertwining' := fun g => LinearMap.ext fun z =>
          Subtype.ext (IntertwiningMap.isIntertwining _ _ F g z) }
    exact ⟨T y, mem_typeSum hτ (P.comp T) y, rfl⟩
  obtain ⟨y, hy, he⟩ := h (show x.val ∈ typeSum ρ Ω from hU ▸ x.property)
  exact (show y = x from Subtype.ext he) ▸ (show P y ∈ typeSum σ Ω from hy)

theorem mem_typeSum_iff (ρ : Representation ℂ K V) (Ω : Set (KType K)) (f : V) :
    f ∈ typeSum ρ Ω ↔ HasCyclicTypes ρ Ω f := by
  let S := orbitSubrepresentation ρ f
  constructor
  · intro hf
    obtain ⟨U, hU, hs⟩ := semisimple_sum ρ Ω
    have h : S.toSubmodule ≤ U.toSubmodule := orbitSpan_le ρ f U (by
      change f ∈ U.toSubmodule
      rwa [hU])
    let i : S.toRepresentation.IntertwiningMap U.toRepresentation :=
      { toLinearMap := Submodule.inclusion h
        isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }
    obtain ⟨P, hP⟩ := split_inclusion i (Submodule.inclusion_injective h) hs
    apply eq_top_iff.mpr
    intro x _
    exact hP x ▸ sum_generates U hU P (i x)
  · intro hf
    let i : S.toRepresentation.IntertwiningMap ρ :=
      { toLinearMap := S.toSubmodule.subtype
        isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }
    have h : (⟨f, self_mem_orbitSpan ρ f⟩ : S.toSubmodule) ∈ typeSum S.toRepresentation Ω :=
      (show typeSum S.toRepresentation Ω = ⊤ from hf).symm ▸ Submodule.mem_top
    exact map_typeSum i h

section Compact

private theorem simple_image {d : ℕ} (π : Representation ℂ K (Fin d → ℂ))
    (hc : ∀ x, Continuous fun k => π k x)
    (F : π.IntertwiningMap ρ) (M : Submodule ℂ[K] ρ.asModule)
    (hM : IsSimpleModule ℂ[K] M) (hf : Function.Injective F)
    (he : ∀ v : ρ.asModule, v ∈ M ↔ ∃ y, F y = ρ.asModuleEquiv v)
    (v : ρ.asModule) (hv : v ∈ M) : ρ.asModuleEquiv v ∈ typeSum ρ Set.univ := by
  let J : π.asModule →ₗ[ℂ[K]] M :=
    (IntertwiningMap.equivLinearMapAsModule _ _ F).codRestrict M
      (fun x => (he _).mpr ⟨x, rfl⟩)
  have hJ : Function.Bijective J := by
    refine ⟨fun _ _ h => hf (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨y, hy⟩ := (he _).mp x.property
    exact ⟨y, Subtype.ext hy⟩
  have hirr := (Representation.irreducible_iff_isSimpleModule_asModule π).mpr
    ((J.isSimpleModule_iff_of_bijective hJ).mpr hM)
  obtain ⟨x, hx⟩ := (he v).mp hv
  rw [← hx]
  exact mem_typeSum (τ := ⟨d, π, hc, hirr⟩) (Set.mem_univ _) F x

private theorem continuous_fixed {d : ℕ} (π : Representation ℂ K (Fin d → ℂ))
    (hc : Continuous (fun p : K × (Fin d → ℂ) => π p.1 p.2)) (x : Fin d → ℂ) :
    Continuous fun k => π k x :=
  hc.comp (continuous_id.prodMk (continuous_const (y := x)))

variable [FiniteDimensional ℂ V]

private theorem simple_in_typeSum
    (hc : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρ k v))
    (M : Submodule ℂ[K] ρ.asModule) (hM : IsSimpleModule ℂ[K] M)
    (v : ρ.asModule) (hv : v ∈ M) : ρ.asModuleEquiv v ∈ typeSum ρ Set.univ := by
  let S : Subrepresentation ρ := Subrepresentation.ofSubmodule' M
  let b := (Module.finBasis ℂ S.toSubmodule).equivFun
  let F : (coordRep S).IntertwiningMap ρ :=
    { toLinearMap := S.toSubmodule.subtype ∘ₗ b.symm.toLinearMap
      isIntertwining' := fun k => LinearMap.ext fun x =>
        congrArg Subtype.val (equivFun_symm_coordRep S k x) }
  refine simple_image (coordRep S) ?_ F M hM ?_ ?_ v hv
  · exact continuous_fixed (coordRep S) (continuous_coordRep hc S)
  · exact S.toSubmodule.subtype_injective.comp b.symm.injective
  · intro w
    change w ∈ S.toSubmodule ↔ ∃ y, (b.symm y).val = w
    constructor
    · intro hw
      exact ⟨b ⟨w, hw⟩, congrArg Subtype.val (b.symm_apply_apply _)⟩
    · rintro ⟨y, he⟩
      exact he ▸ (b.symm y).property

variable [IsTopologicalGroup K] [CompactSpace K]

private theorem finite_dimensional_types
    (hc : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρ k v)) (v : V) :
    v ∈ typeSum ρ Set.univ := by
  have := KFiniteDual.isSemisimpleModule (ρ := ρ)
    (fun _ => by unfold IsFiniteVector; infer_instance) hc
  have hv : ρ.asModuleEquiv.symm v ∈ (⊤ : Submodule ℂ[K] ρ.asModule) := Submodule.mem_top
  rw [← IsSemisimpleModule.sSup_simples_eq_top, sSup_eq_iSup'] at hv
  exact Submodule.iSup_induction _ (motive := fun x => ρ.asModuleEquiv x ∈ typeSum ρ Set.univ)
    hv (fun S => simple_in_typeSum hc S.val S.property) (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _)

theorem finite_type_bound {X : Type*} (π : Representation ℂ K (X → ℂ)) (f : X → ℂ)
    (hc : ∀ x, Continuous fun k => π k f x) (hf : IsFiniteVector π f) :
    ∃ Ω : Finset (KType K), f ∈ typeSum π ↑Ω := by
  let S := orbitSubrepresentation π f
  have : FiniteDimensional ℂ S.toSubmodule := hf
  have cont (g : X → ℂ) (hg : g ∈ S.toSubmodule) (x : X) :
      Continuous fun k => π k g x := by
    change g ∈ Submodule.span ℂ (Set.range fun k => π k f) at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨h, rfl⟩ := hg
      have h' : Continuous fun k => π (k * h) f x :=
        (hc x).comp (continuous_id.mul (continuous_const (y := h)))
      simpa only [map_mul, Module.End.mul_apply] using h'
    | zero =>
      simp only [map_zero, Pi.zero_apply]
      exact continuous_const
    | add g h _ _ h₁ h₂ =>
      simp only [map_add, Pi.add_apply]
      exact h₁.add h₂
    | smul a g _ h =>
      simp only [map_smul, Pi.smul_apply]
      exact h.const_smul a
  have coeff (g : S.toSubmodule) (ℓ : S.toSubmodule →ₗ[ℂ] ℂ) :
      Continuous fun k => ℓ (S.toRepresentation k g) := by
    have hℓ : ℓ ∈ Submodule.span ℂ (Set.range fun x : X =>
        (LinearMap.proj x ∘ₗ S.toSubmodule.subtype : Module.Dual ℂ S.toSubmodule)) := by
      rw [RealReductive.span_range_eval_eq_top]
      exact Submodule.mem_top
    induction hℓ using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨x, rfl⟩ := hl
      exact cont g g.property x
    | zero => exact continuous_const
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul a _ _ h => exact h.const_smul a
  let i : S.toRepresentation.IntertwiningMap π :=
    { toLinearMap := S.toSubmodule.subtype
      isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }
  have h : f ∈ typeSum π Set.univ :=
    map_typeSum i (finite_dimensional_types coeff ⟨f, self_mem_orbitSpan π f⟩)
  have h' : f ∈ ⨆ τ : KType K, isotypicPart τ.rep π :=
    (typeSum_le (Ω := Set.univ) (ρ := π) fun τ _ F x =>
      Submodule.mem_iSup_of_mem τ (range_le_isotypicPart _ _ F ⟨x, rfl⟩)) h
  exact Submodule.mem_iSup_iff_exists_finset.mp h'

end Compact

theorem finite_test_iff (A : Tests) (f : A.test) :
    (∃ Ω : Finset A.Types, A.HasTypes ↑Ω f) ↔
      IsFiniteVector A.left f.val ∧ IsFiniteVector A.right f.val := by
  constructor
  · rintro ⟨Ω, hl, hr⟩
    exact ⟨finite_of_typeSum (ρ := A.left) (Ω := ↑Ω) hl,
      finite_of_typeSum (ρ := A.right) (Ω := ↑Ω) hr⟩
  · rintro ⟨hl, hr⟩
    let : CompactSpace A.K := isCompact_iff_compactSpace.mp A.compact
    have h := A.continuous _ f.property
    obtain ⟨L, hL⟩ := finite_type_bound A.left f.val (fun x => h.comp
      (A.topological.continuous_left.comp (continuous_subtype_val.inv.prodMk
        (continuous_const (y := x))))) hl
    obtain ⟨R, hR⟩ := finite_type_bound A.right f.val (fun x => h.comp
      (A.topological.continuous_right.comp ((continuous_const (y := x)).prodMk
        continuous_subtype_val))) hr
    refine ⟨L ∪ R, typeSum_mono (ρ := A.left) (Ω := ↑L) (Ω' := ↑(L ∪ R : Finset _)) ?_ hL,
      typeSum_mono (ρ := A.right) (Ω := ↑R) (Ω' := ↑(L ∪ R : Finset _)) ?_ hR⟩
    · exact fun _ hx => Finset.mem_union.mpr (.inl hx)
    · exact fun _ hx => Finset.mem_union.mpr (.inr hx)

private theorem finite_of_hasTypes (A : Tests) (Ω : Set A.Types) (f : A.test)
    (h : A.HasTypes Ω f) :
    IsFiniteVector A.left f.val ∧ IsFiniteVector A.right f.val :=
  ⟨finite_of_typeSum (ρ := A.left) (Ω := Ω) (f := f.val) h.1,
    finite_of_typeSum (ρ := A.right) (Ω := Ω) (f := f.val) h.2⟩

private theorem hasTypes_mono (A : Tests) (Ω Ω' : Set A.Types) (h : Ω ⊆ Ω') (f : A.test)
    (hf : A.HasTypes Ω f) : A.HasTypes Ω' f :=
  ⟨typeSum_mono (ρ := A.left) h hf.1, typeSum_mono (ρ := A.right) h hf.2⟩

theorem compactOrbits : CompactOrbitsStatement := by
  refine ⟨mem_typeSum_iff, fun A Ω f => and_congr (mem_typeSum_iff A.left Ω f.val)
    (mem_typeSum_iff A.right Ω f.val), finite_test_iff, ?_⟩
  intro I _ A f
  constructor
  · rintro ⟨Ω, h⟩ i
    unfold HasTypes at h
    exact finite_of_hasTypes (A i) _ (f i) (h i)
  · intro h
    choose Ω hΩ using fun i => (finite_test_iff (A i) (f i)).mpr (h i)
    have fin : (⋃ i, Sigma.mk i '' (Ω i : Set (A i).Types) : Set (Types A)).Finite :=
      Set.finite_iUnion fun i => (Ω i).finite_toSet.image (Sigma.mk i)
    refine ⟨fin.toFinset, fun i => ?_⟩
    have sub : (Ω i : Set (A i).Types) ⊆ {τ | Sigma.mk i τ ∈ fin.toFinset} :=
      fun τ hτ => fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, τ, hτ, rfl⟩)
    exact hasTypes_mono (A i) _ _ sub (f i) (hΩ i)

end Langlands.Endoscopy.Archimedean.CompactTransfer
