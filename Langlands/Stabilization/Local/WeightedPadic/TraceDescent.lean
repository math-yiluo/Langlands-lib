import Langlands.Stabilization.Local.WeightedPadic.TraceSeparation
import Langlands.BaseChange.TwistedCharacter.CharacterTwistDevissage

/-! # Descent of a cyclic insertion rule to semisimple traces -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.WeightedPadic
open HarmonicAnalysis BaseChange

universe g u v w

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {ι : Type u} {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (π : ∀ i, Representation ℂ G (V i)) (hπ : ∀ i, IsAdmissible (π i))
  (hn : ∀ i, IsNoetherian (MonoidAlgebra ℂ G) (π i).asModule)
  (hs : ∀ i, IsSemisimpleModule (MonoidAlgebra ℂ G) (π i).asModule)
  {Y : Type w} [AddCommGroup Y] [Module ℂ Y]

include hs hn in
/-- For semisimple representations, a linear insertion rule that is cyclic
through pairs of intertwiners depends only on the inserted trace distribution.
The rule need satisfy cyclicity only at the specified operators `A i`. -/
theorem extend_cyclic_insertion (A : ∀ i, Module.End ℂ (V i))
    (J : ∀ i, Module.End ℂ (V i) →ₗ[ℂ] Y)
    (hcyc : ∀ i j (f : (π j).IntertwiningMap (π i)) (t : (π i).IntertwiningMap (π j)),
      J i (f.toLinearMap ∘ₗ t.toLinearMap ∘ₗ A i) =
        J j (t.toLinearMap ∘ₗ A i ∘ₗ f.toLinearMap)) :
    ∃ w : Distribution G →ₗ[ℂ] Y, ∀ i, w (twistedDistribution μ (π i) (hπ i) (A i)) = J i (A i) := by
  let I := Σ i, {S : Subrepresentation (π i) // IsAtom S}
  let ρ (a : I) := a.2.val.toRepresentation
  let e (a : I) : (ρ a).IntertwiningMap (π a.1) :=
    ⟨a.2.val.toSubmodule.subtype, fun _ => rfl⟩
  have ha (a : I) : IsAdmissible (ρ a) :=
    isAdmissible_of_injective (e a) Subtype.val_injective (hπ a.1)
  have hi (a : I) : (ρ a).IsIrreducible :=
    FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom _ a.2.property
  have hr (a : I) : ∃ p : (π a.1).IntertwiningMap (ρ a), ∀ x, p (e a x) = x := by
    have := hs a.1
    let em := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (e a)
    have hem : Function.Injective em := Subtype.val_injective
    obtain ⟨q, hq⟩ := IsSemisimpleModule.extension_property em hem
      (LinearMap.id : (ρ a).asModule →ₗ[MonoidAlgebra ℂ G] (ρ a).asModule)
    exact ⟨(Representation.IntertwiningMap.equivLinearMapAsModule (π a.1) (ρ a)).symm q,
      fun x => LinearMap.congr_fun hq x⟩
  choose p hp using hr
  let R : Setoid I := {
    r := fun a b => Nonempty ((ρ a).Equiv (ρ b))
    iseqv := ⟨fun a => ⟨Representation.Equiv.refl _⟩, fun {_ _} h => ⟨h.some.symm⟩,
      fun {_ _ _} h h' => ⟨h.some.trans h'.some⟩⟩ }
  let r (c : Quotient R) := c.out
  have hne : Pairwise fun c d : Quotient R => ¬ Nonempty ((ρ (r c)).Equiv (ρ (r d))) := by
    intro c d hcd h
    exact hcd ((Quotient.out_eq c).symm.trans ((Quotient.sound (s := R) h).trans (Quotient.out_eq d)))
  let B (a : I) : Module.End ℂ a.2.val.toSubmodule →ₗ[ℂ] Y := {
    toFun := fun T => J a.1 ((e a).toLinearMap ∘ₗ T ∘ₗ (p a).toLinearMap)
    map_add' := by intro T T'; rw [LinearMap.add_comp, LinearMap.comp_add, map_add]
    map_smul' := by intro z T; rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul]; rfl }
  obtain ⟨w, hw⟩ := extend_traceInsertion μ (fun c => ρ (r c)) (fun c => ha (r c))
    (fun c => hi (r c)) hne (fun c => B (r c))
  refine ⟨w, fun i => ?_⟩
  have := hs i
  have := hn i
  obtain ⟨n, S, q, hS, hsum⟩ := exists_irreducible_diagonal_resolution (π i)
  let a (l : Fin n) : I := ⟨i, S l, hS l⟩
  let c (l : Fin n) := Quotient.mk R (a l)
  let b (l : Fin n) := r (c l)
  have he (l : Fin n) : Nonempty ((ρ (b l)).Equiv (ρ (a l))) :=
    Quotient.exact (Quotient.out_eq (c l))
  let E (l) := (he l).some
  let u (l) : (ρ (b l)).IntertwiningMap (π i) := (e (a l)).comp (E l).toIntertwiningMap
  let v (l) : (π i).IntertwiningMap (ρ (b l)) := (E l).symm.toIntertwiningMap.comp (q l)
  have huv : ∑ l, (u l).toLinearMap ∘ₗ (v l).toLinearMap = LinearMap.id := by
    refine Eq.trans (Finset.sum_congr rfl ?_) hsum
    intro l _
    apply LinearMap.ext
    intro x
    exact congrArg (e (a l)) ((E l).apply_symm_apply (q l x))
  rw [twistedDistribution_eq_sum_diagonal μ _ (hπ i) (fun l => ρ (b l))
    (fun l => ha (b l)) u v huv, map_sum]
  have hA : ∑ l, (u l).toLinearMap ∘ₗ (v l).toLinearMap ∘ₗ A i = A i := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun huv (A i x)
  refine Eq.trans ?_ ((map_sum (J i) _ _).symm.trans (congrArg (J i) hA))
  apply Finset.sum_congr rfl
  intro l _
  rw [hw (c l)]
  let f := (u l).comp (p (b l))
  let t := (e (b l)).comp (v l)
  refine (hcyc i (b l).1 f t).symm.trans (congrArg (J i) ?_)
  apply LinearMap.ext
  intro x
  exact congrArg (u l) (hp (b l) (v l (A i x)))

end Langlands.Stabilization.Local.WeightedPadic
