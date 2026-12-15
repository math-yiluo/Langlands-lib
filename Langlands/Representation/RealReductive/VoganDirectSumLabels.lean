import Langlands.Representation.RealReductive.Vogan.RefinedStandard

/-! # Localization of multiplicity-one compact types in a finite direct sum -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean.HarishChandraPair

universe u v w w' i k

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {ι : Type i} [Fintype ι] {X : ModuleRep.{v,u,w} R.harishChandraPair}
  {Y : ι → ModuleRep.{v,u,w'} R.harishChandraPair}

namespace IsPairModuleDirectSum

/-- Restricting to the compact group, the intertwiner space into a direct sum
is the product of the intertwiner spaces into its summands. -/
def compactIntertwinerEquiv (h : IsPairModuleDirectSum X Y) (μ : VoganCompactType.{u,v,k} R) :
    μ.intertwiners X ≃ₗ[ℂ] ∀ a, μ.intertwiners (Y a) := by
  let j := h.choose
  have hj := h.choose_spec.1
  let e : (∀ a, (Y a).Space) ≃ₗ[ℂ] X.Space := LinearEquiv.ofBijective
    { toFun := fun x => ∑ a, j a (x a)
      map_add' := by intros; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
    h.choose_spec.2
  have he (g : R.maximalCompact) (x : ∀ a, (Y a).Space) :
      e (fun a => (Y a).groupAction g (x a)) = X.groupAction g (e x) := by
    change ∑ a, j a ((Y a).groupAction g (x a)) = X.groupAction g (∑ a, j a (x a))
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => (hj a).1 g (x a)
  have he' (g : R.maximalCompact) (x : X.Space) :
      e.symm (X.groupAction g x) = fun a => (Y a).groupAction g (e.symm x a) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  refine
    { toFun := fun f a =>
        ((LinearMap.proj a).comp (e.symm.toLinearMap.comp f.toLinearMap)).intertwiningMap_of_isIntertwiningMap
          _ _ (fun g x => ?_)
      invFun := fun f =>
        (e.toLinearMap.comp (LinearMap.pi fun a => (f a).toLinearMap)).intertwiningMap_of_isIntertwiningMap
          _ _ (fun g x => ?_)
      left_inv := fun f => Representation.IntertwiningMap.ext (LinearMap.ext fun x => e.apply_symm_apply (f x))
      right_inv := fun f => funext fun a => Representation.IntertwiningMap.ext
        (LinearMap.ext fun x => congrFun (e.symm_apply_apply (fun b => f b x)) a)
      map_add' := fun f g => funext fun a => Representation.IntertwiningMap.ext
        (LinearMap.ext fun x => congrFun (map_add e.symm (f x) (g x)) a)
      map_smul' := fun c f => funext fun a => Representation.IntertwiningMap.ext
        (LinearMap.ext fun x => congrFun (map_smul e.symm c (f x)) a) }
  · change e.symm (f (μ.module.groupAction g x)) a = (Y a).groupAction g (e.symm (f x) a)
    rw [f.isIntertwining, he']
  · change e (fun a => f a (μ.module.groupAction g x)) = X.groupAction g (e fun a => f a x)
    simp only [Representation.IntertwiningMap.isIntertwining, he]

/-- A compact type of multiplicity one in a direct sum occurs in exactly one
summand, where its multiplicity is again one. -/
theorem unique_piece (h : IsPairModuleDirectSum X Y) {μ : VoganCompactType.{u,v,k} R}
    (hm : μ.OccursOnceIn X) :
    ∃ a, μ.OccursOnceIn (Y a) ∧ ∀ b, μ.OccursIn (Y b) ↔ a = b := by
  classical
  unfold VoganCompactType.OccursOnceIn at hm
  rw [(h.compactIntertwinerEquiv μ).finrank_eq] at hm
  obtain ⟨f, hf, hspan⟩ := finrank_eq_one_iff'.mp hm
  obtain ⟨a, ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra! hz
    exact hf (funext hz)
  refine ⟨a, finrank_eq_one_iff'.mpr ⟨f a, ha, ?_⟩, fun b => ⟨?_, ?_⟩⟩
  · intro x
    obtain ⟨c, hc⟩ := hspan (Pi.single a x)
    exact ⟨c, (congrFun hc a).trans (Pi.single_eq_same _ _)⟩
  · rintro ⟨x, hx⟩
    by_contra hne
    obtain ⟨c, hc⟩ := hspan (Pi.single b x)
    have hz : c • f a = 0 := (congrFun hc a).trans (Pi.single_eq_of_ne hne _)
    have hc0 := (smul_eq_zero.mp hz).resolve_right ha
    rw [hc0, zero_smul] at hc
    apply hx
    simpa using congrFun hc.symm b
  · rintro rfl
    exact ⟨f a, ha⟩

end IsPairModuleDirectSum

omit [Fintype ι] in
private theorem index_of_surjective {Λ : Type*} (s : Λ → ι) (hs : Function.Surjective s) :
    ∃ index : Quotient (Setoid.ker s) ≃ ι, ∀ a, s a = index (Quotient.mk _ a) := by
  let f : Quotient (Setoid.ker s) → ι := Quotient.lift s (fun _ _ h => h)
  have hi : Function.Injective f := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => exact fun h => Quotient.sound (show (Setoid.ker s).r a b from h)
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨b, rfl⟩ := hs a
    exact ⟨Quotient.mk _ b, rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hf⟩, fun _ => rfl⟩

/-- A one-way transfer of occurrence from the inducing summands suffices
when each transferred label has multiplicity one in the whole module and
the occurrences of fine types cover both the labels and the summands. -/
theorem VoganCharacterData.refined_of_transfer (γ : VoganCharacterData R)
    {Λ : Type} [Finite Λ] {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
    {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
    {W : ModuleRep.{v,u,max u v w w'} Q.levi.group.harishChandraPair}
    {Z : ι → ModuleRep.{v,u,max u v w w'} Q.levi.group.harishChandraPair}
    (transfer : VoganCompactTransfer Q γ.cartan)
    (fine : Λ → VoganCompactType.{u,v,0} Q.levi.group) (labels : Λ → VoganCompactType.{u,v,0} R)
    (hi : γ.IsInducingPrincipalSeriesDecomposition Q P δ ν W Z)
    (hx : Q.IsStandardInduction W X) (hy : ∀ a, Q.IsStandardInduction (Z a) (Y a))
    (hs : IsPairModuleDirectSum X Y)
    (hl : ∀ a, γ.IsFineCompactLabel Q P δ ν (fine a) ∧ transfer.IsTransfer (fine a) (labels a))
    (hc : ∀ μ : VoganCompactType.{u,v,0} Q.levi.group,
      γ.IsFineCompactLabel Q P δ ν μ → ∃ a, (fine a).IsEquivalent μ)
    (hf : ∀ a b, (fine a).IsEquivalent (fine b) → a = b)
    (hu : ∀ a b, (labels a).IsEquivalent (labels b) → a = b)
    (hm : ∀ a, (labels a).OccursOnceIn X)
    (ha : ∀ a, ∃ s, (fine a).OccursIn (Z s)) (hz : ∀ s, ∃ a, (fine a).OccursIn (Z s))
    (ht : ∀ a s, (fine a).OccursIn (Z s) → (labels a).OccursIn (Y s)) :
    γ.IsRefinedStandardDecomposition X Y := by
  choose s hm' he using fun a => hs.unique_piece (hm a)
  have he' (a : Λ) (i : ι) : (fine a).OccursIn (Z i) ↔ s a = i := by
    refine ⟨fun h => (he a i).mp (ht a i h), fun h => ?_⟩
    obtain ⟨j, hj⟩ := ha a
    exact (((he a j).mp (ht a j hj)).symm.trans h) ▸ hj
  have hsurj : Function.Surjective s := by
    intro i
    obtain ⟨a, h⟩ := hz i
    exact ⟨a, (he' a i).mp h⟩
  obtain ⟨index, heq⟩ := index_of_surjective s hsurj
  refine ⟨Λ, labels, s, inferInstance, Q, P, δ, ν, W, Z, transfer, fine, Setoid.ker s, index,
    hi, hx, hy, hs, hl, hc, hf, hu, ?_, heq, he', hm, he, hm'⟩
  intro a b
  change s a = s b ↔ _
  simp only [he']
  exact ⟨fun h => ⟨s b, h, rfl⟩, fun ⟨_, h, h'⟩ => h.trans h'.symm⟩

end Langlands.RealReductive
