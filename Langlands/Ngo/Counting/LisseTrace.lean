import Langlands.Ngo.Counting.DenseTrace
import Langlands.Representation.SemisimpleIntertwining
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyPullback
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyExists
import Mathlib.Topology.Instances.Matrix

/-! # Common semisimplification for lisse sheaves from dense traces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry ProEtale Scheme.FiniteEtale LisseMonodromy

namespace Langlands.Ngo.Counting

universe u v w

section Continuity

variable {L : Type u} [Field L] [TopologicalSpace L] [IsTopologicalRing L]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] (A : FiniteRepresentation.{u,v,w} L Γ)

theorem continuousAction_iff_coefficients : ContinuousAction A ↔
    ∀ (φ : Module.Dual L A) (x : A), Continuous fun g => φ (A.representation g x) := by
  let : TopologicalSpace (Module.End L A) := moduleTopology L (Module.End L A)
  constructor
  · intro h φ x
    exact (IsModuleTopology.continuous_of_linearMap (φ.comp (LinearMap.applyₗ x))).comp h
  · intro h
    let b := Module.finBasis L A
    have hc : Continuous (fun g => LinearMap.toMatrix b b (A.representation g)) := by
      refine continuous_matrix fun i j => ?_
      simp only [LinearMap.toMatrix_apply]
      exact h (b.coord i) (b j)
    let n := Module.finrank L A
    have : IsModuleTopology L (Matrix (Fin n) (Fin n) L) :=
      inferInstanceAs (IsModuleTopology L (Fin n → Fin n → L))
    have : ContinuousAdd (Module.End L A) := IsModuleTopology.toContinuousAdd L _
    have he := IsModuleTopology.continuous_of_linearMap (LinearMap.toMatrix b b).symm.toLinearMap
    change Continuous A.representation
    simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using he.comp hc

end Continuity

variable {ℓ : ℕ} [Fact ℓ.Prime] {S : Scheme.{u}} {Ω : Type u} [Field Ω]
  (M : LisseMonodromy ℓ S Ω) (t : Spec (.of (AlgebraicClosure Ω)) ⟶ S)
  (A B C : LisseSheaf ℓ S)

/-- Finite dimensional arithmetic monodromy on the stalk at the chosen base point. -/
abbrev monodromyAction := FiniteRepresentation.of (M.rep t A)

/-- A lisse realization of the continuous semisimplification at the base point. -/
def LisseModel : Prop := SemisimpleModel (monodromyAction M t A) (monodromyAction M t B)

theorem monodromyAction_continuous (hM : M.IsEquivalenceAt t) :
    ContinuousAction (monodromyAction M t A) :=
  (continuousAction_iff_coefficients _).mpr (hM.continuous_rep A)

theorem LisseModel.unique (hM : M.IsEquivalenceAt t) (hB : LisseModel M t A B)
    (hC : LisseModel M t A C) : Nonempty (B ≅ C) := by
  obtain ⟨e⟩ := SemisimpleModel.unique _ _ _ hB hC
  obtain ⟨f, hf⟩ := hM.full (G := B) (H := C) e.toLinearEquiv.toLinearMap
    e.toIntertwiningMap.isIntertwining
  have : IsIso f := hM.isIso_of_bijective f (by rw [hf]; exact e.toLinearEquiv.bijective)
  exact ⟨asIso f⟩

/-- Under monodromy equivalence, dense agreement of traces gives a common
lisse realization, unique up to isomorphism. -/
theorem common_lisseModel_iff (hM : M.IsEquivalenceAt t) {ι : Type*} (f : ι → Aut (fiber t))
    (hd : Dense {g : Aut (fiber t) | ∃ i r, g = r * f i * r⁻¹}) :
    (∃ D : LisseSheaf ℓ S, LisseModel M t A D ∧ LisseModel M t B D) ↔
      ∀ i, (M.rep t A).character (f i) = (M.rep t B).character (f i) := by
  rw [← common_semisimpleModel_iff (monodromyAction M t A) (monodromyAction M t B) f hd
    (monodromyAction_continuous M t A hM) (monodromyAction_continuous M t B hM)]
  constructor
  · rintro ⟨D, ha, hb⟩
    exact ⟨monodromyAction M t D, ha, hb⟩
  · rintro ⟨V, ha, hb⟩
    obtain ⟨D, e, he⟩ := hM.essSurj V V.representation
      ((continuousAction_iff_coefficients V).mp ha.1)
    let E : (M.rep t D).Equiv V.representation :=
      Representation.Equiv.mk e fun g => LinearMap.ext (he g)
    have hs := Langlands.Representation.isSemisimpleRepresentation_of_equiv ha.2.1 E.symm
    have hp (g : Aut (fiber t)) : (M.rep t D g).charpoly = (V.representation g).charpoly := by
      rw [← Representation.Equiv.conj_apply_self g E, LinearEquiv.charpoly_conj]
    have hc := monodromyAction_continuous M t D hM
    exact ⟨D, ⟨hc, hs, fun g => (hp g).trans (ha.2.2 g)⟩,
      ⟨hc, hs, fun g => (hp g).trans (hb.2.2 g)⟩⟩

/-- A choice of monodromy on a regular connected Noetherian base. -/
def regularMonodromy (ℓ : ℕ) [Fact ℓ.Prime] (S : Scheme.{u}) (Ω : Type u) [Field Ω]
    [IsLocallyNoetherian S] [CompactSpace S] [ConnectedSpace S] [IsRegular S] :
    LisseMonodromy ℓ S Ω :=
  (exists_lisseMonodromy ℓ S Ω).choose

theorem regularMonodromy_equivalence [IsLocallyNoetherian S] [CompactSpace S]
    [ConnectedSpace S] [IsRegular S] : (regularMonodromy ℓ S Ω).IsEquivalenceAt t :=
  (exists_lisseMonodromy ℓ S Ω).choose_spec t

/-- Every lisse sheaf admits a model if monodromy is an equivalence. -/
theorem exists_lisseModel (hM : M.IsEquivalenceAt t) : ∃ D, LisseModel M t A D := by
  have hd : Dense {g : Aut (fiber t) | ∃ i r, g = r * id i * r⁻¹} := by
    apply dense_univ.mono
    exact fun g _ => ⟨g, 1, by simp⟩
  obtain ⟨D, ha, _⟩ := (common_lisseModel_iff M t A A hM id hd).mpr (fun _ => rfl)
  exact ⟨D, ha⟩

end Langlands.Ngo.Counting
