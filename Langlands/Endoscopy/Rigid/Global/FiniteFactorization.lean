import Langlands.Endoscopy.Rigid.Global.Band
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-! # Finite factorization of homomorphisms from the rigid band

The finite factorization used in Kaletha, *Global rigid inner forms*,
§3.6 follows from character extension at finite levels and compactness.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois LevelPoints

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i j : Index F}

omit [NumberField F] in
theorem Index.refl (i : Index F) : i ≤ i := ⟨⟨le_rfl, dvd_refl _⟩, Finset.Subset.refl _⟩

omit [NumberField F] in
theorem Index.common (i j : Index F) : ∃ k, i ≤ k ∧ j ≤ k := by
  classical
  refine ⟨⟨⟨i.level.subgroup ⊓ j.level.subgroup, i.level.order * j.level.order⟩,
    i.places ∪ j.places⟩, ⟨⟨?_, dvd_mul_right _ _⟩, Finset.subset_union_left⟩,
    ⟨⟨?_, dvd_mul_left _ _⟩, Finset.subset_union_right⟩⟩
  · exact fun _ hx => hx.1
  · exact fun _ hx => hx.2

instance : Nonempty (Index F) :=
  ⟨⟨⟨{ toOpenSubgroup := ⊤, isNormal' := by
         change (⊤ : Subgroup Gal(AlgebraicClosure F/F)).Normal
         infer_instance }, 1⟩, ∅⟩⟩

/-- A character on a subgroup of a finite abelian group extends over `F̄`. -/
private theorem extend_character {A B : Type*} [CommGroup A] [CommGroup B] [Finite B]
    (f : A →* B) (hf : Function.Injective f) (χ : A →* (AlgebraicClosure F)ˣ) :
    ∃ ψ : B →* (AlgebraicClosure F)ˣ, ∀ a, ψ (f a) = χ a := by
  have : NeZero (Monoid.exponent B) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let e := MonoidHom.ofInjective hf
  obtain ⟨ψ, hψ⟩ := MonoidHom.domRestrict_surjective (AlgebraicClosure F) f.range
    (χ.comp e.symm.toMonoidHom)
  refine ⟨ψ, fun a => ?_⟩
  have h := DFunLike.congr_fun hψ (e a)
  change ψ (f a) = χ (e.symm (e a)) at h
  rwa [e.symm_apply_apply] at h

theorem LevelPoints.transition_surjective (h : i ≤ j) :
    Function.Surjective (transition ι (AlgebraicClosure F) h) := by
  let f : Multiplicative (M ι i) →* Multiplicative (M ι j) :=
    { toFun := fun a => .ofAdd (inflate ι h a.toAdd)
      map_one' := congrArg Multiplicative.ofAdd (map_zero (inflate ι h))
      map_mul' := fun a b => congrArg Multiplicative.ofAdd (map_add (inflate ι h) a.toAdd b.toAdd) }
  have hf : Function.Injective f := fun a b hab =>
    congrArg Multiplicative.ofAdd (inflate_injective (ι := ι) h
      (congrArg Multiplicative.toAdd hab))
  intro x
  obtain ⟨ψ, hψ⟩ := extend_character f hf x
  exact ⟨ψ, LevelPoints.ext fun φ => hψ (.ofAdd φ)⟩

section Projection

variable (ι i)

/-- Each geometric point at a finite level lifts to the full band. -/
theorem proj_surjective : Function.Surjective (proj ι i (AlgebraicClosure F)) := by
  classical
  intro a
  let T (j : Index F) : Set (∀ k, LevelPoints ι k (AlgebraicClosure F)) :=
    {x | x i = a ∧ ∀ k (h : k ≤ j), transition ι _ h (x j) = x k}
  have closed (j) : IsClosed (T j) := by
    unfold T
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq (continuous_apply i) continuous_const).inter ?_
    exact isClosed_iInter fun k => isClosed_iInter fun h =>
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply j)) (continuous_apply k)
  have mono {j k : Index F} (h : j ≤ k) : T k ⊆ T j := by
    rintro x ⟨ha, hx⟩
    refine ⟨ha, fun l hl => ?_⟩
    rw [← hx j h, transition_trans hl h (Index.trans hl h), hx]
  have directed : Directed (· ⊇ ·) T := by
    intro j k
    obtain ⟨l, hj, hk⟩ := Index.common j k
    exact ⟨l, mono hj, mono hk⟩
  have nonempty (j : Index F) : (T j).Nonempty := by
    obtain ⟨k, hi, hj⟩ := Index.common i j
    obtain ⟨b, hb⟩ := transition_surjective hi a
    let x (l : Index F) := if h : l ≤ k then transition ι _ h b else 1
    refine ⟨x, ?_, fun l hl => ?_⟩
    · exact (dite_eq_left hi).trans hb
    · unfold x
      rw [dite_eq_left hj, dite_eq_left (Index.trans hl hj),
        transition_trans hl hj (Index.trans hl hj)]
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T directed nonempty (fun j => (closed j).isCompact) closed
  have hx' := Set.mem_iInter.mp hx
  exact ⟨⟨x, fun k j h => (hx' j).2 k h⟩, (hx' i).1⟩

end Projection

/-- A homomorphism to a discrete group factors through one finite level. -/
theorem exists_factor_of_locallyConstant {A : Type*} [Group A]
    (f : P ι (AlgebraicClosure F) →* A) (hf : IsLocallyConstant f) :
    ∃ (i : Index F) (g : LevelPoints ι i (AlgebraicClosure F) →* A),
      f = g.comp (proj ι i _).toMonoidHom := by
  let K (i : Index F) := {x : P ι (AlgebraicClosure F) | proj ι i _ x = 1}
  have closed (i) : IsClosed (K i) := isClosed_eq (proj ι i _).continuous continuous_const
  have mono {i j : Index F} (h : i ≤ j) : K j ⊆ K i := by
    intro x hx
    change proj ι j _ x = 1 at hx
    change proj ι i _ x = 1
    rw [← proj_transition h, hx, map_one]
  have directed : Directed (· ⊇ ·) K := by
    intro i j
    obtain ⟨k, hi, hj⟩ := Index.common i j
    exact ⟨k, mono hi, mono hj⟩
  have disj : Disjoint {x | f x = 1}ᶜ (⋂ i, K i) := by
    refine Set.disjoint_left.mpr fun x hx hx' => hx ?_
    have he : x = 1 := Subtype.ext (funext fun i => Set.mem_iInter.mp hx' i)
    exact he.symm ▸ map_one f
  obtain ⟨i, hi⟩ := (hf.isOpen_fiber 1).isClosed_compl.isCompact.elim_directed_family_closed
    K closed disj directed
  have hk : (proj ι i _).toMonoidHom.ker ≤ f.ker := by
    intro x hx
    exact Classical.byContradiction fun hn => Set.disjoint_left.mp hi hn hx
  obtain ⟨s, hs⟩ := (proj_surjective ι i).hasRightInverse
  exact ⟨i, (proj ι i _).toMonoidHom.liftOfRightInverseAux s hs f hk,
    MonoidHom.ext fun x => ((proj ι i _).toMonoidHom.liftOfRightInverseAux_comp_apply
      s hs f hk x).symm⟩

end Langlands.Endoscopy.Rigid.Global
