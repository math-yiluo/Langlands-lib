import Langlands.Endoscopy.Cover.DualPullback
import Mathlib.Topology.Algebra.Group.Units

/-! # Topological exactness and character fibers of the evaluation pullback -/

noncomputable section
namespace Langlands.Endoscopy.Cover

variable {A Z S : Type*} [CommGroup A] [CommGroup Z] [CommGroup S]
  [TopologicalSpace A] [TopologicalSpace Z] [TopologicalSpace S]
  (d : A →* Z) (L : d.ker →* (S →ₜ* Circle))

omit [TopologicalSpace Z] in
private theorem dualPullback_closed :
    IsClosed (dualPullback d L : Set (S × PontryaginDual A)) := by
  change IsClosed {x : S × PontryaginDual A | ∀ k : d.ker, x.2 k = L k x.1}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro k
  have h : Continuous (fun χ : PontryaginDual A => χ k) := by
    change Continuous (fun χ : A →ₜ* Circle => χ k)
    exact continuous_eval_const _
  exact isClosed_eq (h.comp continuous_snd) ((L k).continuous.comp continuous_fst)

private theorem character_descent {P K : Type*} [Group P] [Group K]
    [TopologicalSpace P] [TopologicalSpace K]
    (E : GroupExtension K P S) (h : TopologicalGroup.IsSES E.inl E.rightHom)
    (ψ ε : P →ₜ* ℂˣ) :
    (∀ κ, ψ (E.inl κ) = ε (E.inl κ)) ↔
    ∃! χ : S →ₜ* ℂˣ, ∀ x, ψ x = ε x * χ (E.rightHom x) := by
  constructor
  · intro hψ
    let f := ψ / ε
    have hk : E.rightHom.ker ≤ f.toMonoidHom.ker := by
      rw [← E.range_inl_eq_ker_rightHom]
      rintro _ ⟨κ, rfl⟩
      exact div_eq_one.mpr (hψ κ)
    let χ := E.rightHom.liftOfSurjective E.rightHom_surjective ⟨f.toMonoidHom, hk⟩
    have he (x : P) : χ (E.rightHom x) = f x :=
      E.rightHom.liftOfRightInverse_comp_apply _
        (Function.rightInverse_surjInv E.rightHom_surjective) ⟨f.toMonoidHom,hk⟩ x
    have hc : Continuous χ := by
      apply h.isOpenQuotientMap.isQuotientMap.continuous_iff.mpr
      rw [show χ ∘ E.rightHom = f from funext he]
      exact f.continuous
    refine ⟨⟨χ, hc⟩, ?_, ?_⟩
    · intro x
      change ψ x = ε x * χ (E.rightHom x)
      rw [he]
      change ψ x = ε x * (ψ x / ε x)
      rw [mul_comm, div_mul_cancel]
    · intro θ hθ
      apply DFunLike.ext
      intro s
      obtain ⟨x, rfl⟩ := E.rightHom_surjective s
      change θ (E.rightHom x) = χ (E.rightHom x)
      rw [he]
      change θ (E.rightHom x) = ψ x / ε x
      rw [hθ, mul_comm, mul_div_cancel_right]
  · rintro ⟨χ,hχ,_⟩ κ
    rw [hχ, E.rightHom_inl, map_one, mul_one]

/-- The evaluation pullback is locally compact and topologically exact, with
character fibers given by evaluation times characters of the base. -/
theorem dualPullbackExact : DualPullbackStatement := by
  intro A Z S _ _ _ _ _ _ _ _ _ _ _ d L hd
  let E := dualPullbackExtension d L hd
  have hc := dualPullback_closed d L
  have hproj : Continuous E.rightHom := continuous_fst.comp continuous_subtype_val
  have hclosed : IsClosedMap E.rightHom :=
    isClosedMap_fst_of_compactSpace.comp hc.isClosedMap_subtype_val
  have hi : Continuous E.inl := by
    have h := (PontryaginDual.map (⟨d, continuous_of_discreteTopology⟩ : A →ₜ* Z)).continuous
    exact (continuous_const.prodMk h).subtype_mk _
  have hses : TopologicalGroup.IsSES E.inl E.rightHom :=
    ⟨hi.isClosedEmbedding E.inl_injective, MonoidHom.isOpenQuotientMap_of_isQuotientMap
      (hclosed.isQuotientMap hproj E.rightHom_surjective),
      MonoidHom.mulExact_iff.mpr E.range_inl_eq_ker_rightHom.symm⟩
  refine ⟨hc.locallyCompactSpace, hses, ?_⟩
  intro a ψ
  let ι : Circle →ₜ* ℂˣ :=
    ⟨Circle.toUnits, Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val⟩
  exact character_descent E hses ψ (ι.comp (dualEvaluation d L a))

end Langlands.Endoscopy.Cover
