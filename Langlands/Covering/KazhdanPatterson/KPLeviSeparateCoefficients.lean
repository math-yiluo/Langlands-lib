import Langlands.Covering.KazhdanPatterson.KPLeviCyclicCoefficients

/-! # A common vector from separate cyclic coefficient bounds -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Submodule
open scoped InnerProductSpace

variable {G M E : Type} [Group G] [Group M] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Every ambient element is the product of an element commuting with the
image and an element of the image. -/
def IsCentralizerFactor (j : G →* M) : Prop :=
  ∀ m : M, ∃ c : M, (∀ g, Commute c (j g)) ∧ ∃ g : G, m = c * j g

namespace HasFiniteCyclicCoefficients

/-- The orbit under bounded intertwiners is already a linear subspace. -/
def commutantOrbit (π : Representation ℂ G E) (v : E) : Submodule ℂ E where
  carrier := {x | ∃ A : E →L[ℂ] E, (∀ g y, A (π g y) = π g (A y)) ∧ A v = x}
  zero_mem' := ⟨0,by simp,rfl⟩
  add_mem' := by
    rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
    exact ⟨A+B,by simp [hA,hB],rfl⟩
  smul_mem' := by
    rintro c _ ⟨A,hA,rfl⟩
    exact ⟨c • A,by simp [hA],rfl⟩

variable [CompleteSpace E] {π : Representation ℂ G E} {v x : E}

/-- Finite coefficient dimension persists on the closure of the commutant orbit. -/
theorem of_mem_commutantOrbit (h : HasFiniteCyclicCoefficients π v)
    (hn : ∀ g y, ‖π g y‖ = ‖y‖) (hx : x ∈ (commutantOrbit π v).topologicalClosure) :
    HasFiniteCyclicCoefficients π x := by
  obtain ⟨W,hW,h⟩ := h
  refine ⟨W,hW,fun A hA => ?_⟩
  let F := fun y : E => fun g => ⟪π g y, A y⟫_ℂ
  have hF : Continuous F := continuous_pi fun g =>
    (boundedAction π hn g).continuous.inner A.continuous
  refine closure_minimal (s := (commutantOrbit π v : Set E)) (t := F ⁻¹' W) ?_
    (W.closed_of_finiteDimensional.preimage hF) hx
  rintro _ ⟨T,hT,rfl⟩
  have ht (g : G) (y : E) : T.adjoint (π g y) = π g (T.adjoint y) := by
    apply ext_inner_left ℂ
    intro z
    obtain ⟨z,rfl⟩ := (show Function.Surjective (π g) from fun z => ⟨π g⁻¹ z, map_map_inv π g z⟩) z
    rw [ContinuousLinearMap.adjoint_inner_right, hT, inner_map_map_of_norm hn,
      inner_map_map_of_norm hn, ContinuousLinearMap.adjoint_inner_right]
  have hw := h (T.adjoint ∘L A ∘L T) (by simp [hT,hA,ht])
  change F (T v) ∈ W
  simpa only [F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hT] using hw

variable {ρ : Representation ℂ M E} {j : G →* M}

omit [CompleteSpace E] in
private theorem invariant (hn : ∀ g y, ‖ρ g y‖ = ‖y‖) (v : E)
    (m : M) (hm : ∀ g, Commute m (j g)) :
    ∀ y ∈ (commutantOrbit (ρ.comp j) v).topologicalClosure,
      ρ m y ∈ (commutantOrbit (ρ.comp j) v).topologicalClosure := by
  let W := commutantOrbit (ρ.comp j) v
  have h : Set.MapsTo (boundedAction ρ hn m) (W : Set E) (W : Set E) := by
      rintro _ ⟨T,hT,rfl⟩
      refine ⟨boundedAction ρ hn m ∘L T,?_,rfl⟩
      intro g z
      change ρ m (T ((ρ.comp j) g z)) = (ρ.comp j) g (ρ m (T z))
      rw [hT, MonoidHom.comp_apply]
      rw [← Module.End.mul_apply, ← map_mul, (hm g).eq, map_mul, Module.End.mul_apply]
  exact fun _ hy => h.closure (boundedAction ρ hn m).continuous hy

/-- Given a nonzero vector, one can move it by the subgroup so that it
projects nontrivially onto the closed commutant orbit of any nonzero vector. -/
theorem exists_projection (hn : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hi : ∀ T : Submodule ℂ E, IsClosed (T : Set E) → (∀ m, ∀ y ∈ T, ρ m y ∈ T) →
      T = ⊥ ∨ T = ⊤) (hj : IsCentralizerFactor j) (hv : v ≠ 0) (hx : x ≠ 0) :
    let W := (commutantOrbit (ρ.comp j) v).topologicalClosure
    ∃ g, W.starProjection (ρ (j g) x) ≠ 0 := by
  let W := (commutantOrbit (ρ.comp j) v).topologicalClosure
  let T : Submodule ℂ E := ⨅ g, (W.starProjection ∘L boundedAction ρ hn (j g)).ker
  have ht (y : E) : y ∈ T ↔ ∀ g, W.starProjection (ρ (j g) y) = 0 := mem_iInf _
  have hc : IsClosed (T : Set E) := by
    rw [show (T : Set E) = {y | ∀ g, W.starProjection (ρ (j g) y) = 0} from Set.ext ht]
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq
      (W.starProjection.continuous.comp (boundedAction ρ hn (j g)).continuous) continuous_const
  have hb : T = ⊥ := by
    refine (hi T hc ?_).resolve_right ?_
    · intro m y hy
      obtain ⟨c,hc,t,rfl⟩ := hj m
      let H := Subgroup.centralizer (Set.range j)
      have h' (b : H) := invariant hn v b.val (j := j) (fun g =>
        (Subgroup.mem_centralizer_iff.mp b.property _ ⟨g,rfl⟩).symm)
      let b : H := ⟨c,Subgroup.mem_centralizer_iff.mpr (by rintro _ ⟨g,rfl⟩; exact (hc g).symm)⟩
      apply (ht _).mpr
      intro g
      rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, (hc g).eq.symm, mul_assoc,
        ← map_mul, map_mul ρ, Module.End.mul_apply]
      refine (starProjection_map_comm (ρ.comp H.subtype) (fun _ y => hn _ y) h' b _).trans ?_
      change ρ c (W.starProjection (ρ (j (g * t)) y)) = 0
      rw [(ht _).mp hy (g * t),map_zero]
    · intro htop
      have h := (ht v).mp (htop ▸ (show v ∈ (⊤ : Submodule ℂ E) from mem_top)) 1
      have hW : v ∈ W := le_topologicalClosure _ ⟨ContinuousLinearMap.id ℂ E,fun _ _ => rfl,rfl⟩
      exact hv (by simpa [starProjection_eq_self_iff.mpr hW] using h)
  change ∃ g, W.starProjection (ρ (j g) x) ≠ 0
  by_contra! h
  have he := (ht x).mpr h
  rw [hb] at he
  exact hx he

/-- Separate nonzero vectors suffice for finitely many commuting factors in
an irreducible unitary representation. -/
theorem exists_simultaneous [Nontrivial E] {ι : Type} [Finite ι] {D : ι → Type}
    [∀ i, Group (D i)] (a : ∀ i, D i →* M) (hn : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hi : ∀ T : Submodule ℂ E, IsClosed (T : Set E) → (∀ m, ∀ y ∈ T, ρ m y ∈ T) →
      T = ⊥ ∨ T = ⊤) (hj : ∀ i, IsCentralizerFactor (a i))
    (hc : ∀ i k, i ≠ k → ∀ g h, Commute (a i g) (a k h))
    (hf : ∀ i, ∃ w, w ≠ 0 ∧ HasFiniteCyclicCoefficients (ρ.comp (a i)) w) :
    ∃ w, w ≠ 0 ∧ ∀ i, HasFiniteCyclicCoefficients (ρ.comp (a i)) w := by
  classical
  have h (s : Finset ι) : ∃ w, w ≠ 0 ∧ ∀ i ∈ s, HasFiniteCyclicCoefficients (ρ.comp (a i)) w := by
    induction s using Finset.induction_on with
    | empty => simpa using exists_ne (0 : E)
    | @insert i s his ih =>
      obtain ⟨x,hx,hs⟩ := ih
      obtain ⟨v,hv,hf⟩ := hf i
      let W := (commutantOrbit (ρ.comp (a i)) v).topologicalClosure
      obtain ⟨g,hg⟩ := exists_projection hn hi (hj i) hv hx
      refine ⟨_,hg,fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact hf.of_mem_commutantOrbit (fun _ y => hn _ y) (W.starProjection_apply_mem _)
      have hki : k ≠ i := by rintro rfl; exact his hks
      have hW (b) := invariant hn v (a k b) (hc k i hki b)
      let T := W.starProjection ∘L boundedAction ρ hn (a i g)
      refine (hs k hks).map (fun _ y => hn _ y) (fun _ y => hn _ y) T ?_
      intro b y
      change W.starProjection (ρ (a i g) (ρ (a k b) y)) = (ρ.comp (a k)) b (W.starProjection _)
      rw [← Module.End.mul_apply, ← map_mul,(hc i k hki.symm g b).eq,map_mul,Module.End.mul_apply]
      exact starProjection_map_comm (ρ.comp (a k)) (fun _ y => hn _ y) hW b _
  let := Fintype.ofFinite ι
  simpa using h Finset.univ

end HasFiniteCyclicCoefficients
end Langlands.KazhdanPatterson
