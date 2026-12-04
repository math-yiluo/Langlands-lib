import Langlands.Representation.Aubert.General.ParabolicSupportGradeSurvivor
import Langlands.Representation.Geometric.OpenSupportOrbitQuotient
import Langlands.Representation.Jacquet.RelationsRestriction
import Langlands.Representation.Aubert.General.CorrectedSupportOpenness

/-! # Central differences across two adjacent support grades

Let `r_{Q₁} i_P τ` carry the support filtration `F_•` of an ordered orbit cover of `P \ G` by
`(P, Q₁)`-double cosets, and let `O` be a `(P, Q)`-orbit, for a second parabolic `Q = L ⋉ V`,
that lies in the support of `F_{j+2}` and misses the support of `F_j`. If an element `z` of
`L ∩ P` (also lying in the Levi of `Q₁`) satisfies `(z - c) F_{j+2} ⊆ F_j`, then `z` acts on the
normalized `V`-coinvariants of the orbit piece of `O` by a scalar modulo the relations of
`U ∩ L`, where `U` is the radical of `P` (`exists_not_mem_step_of_not_relation`, in
contrapositive form). The proof cuts an open orbit pair for `O` out of the `Q`-interior of the
support of `F_{j+2}`, restricts the vanishing central difference to it by left exactness of
coinvariants, and maps the result to the coinvariants of the orbit piece. -/

noncomputable section

open CategoryTheory

namespace Langlands.Aubert.General

universe uG uV

section Generic

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
  {P M U Q L V : Subgroup G}
  (dP : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  (dQ : IsSemidirectDecomposition Q L V) (hV : IsClosed (V : Set G))

omit [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- A subgroup `U ≤ Q` containing the radical `V` of `Q = L ⋉ V` decomposes as
`U = (U ∩ L) V`. -/
theorem exists_mul_of_semidirect (dQ : IsSemidirectDecomposition Q L V) (hUQ : U ≤ Q)
    (hVU : V ≤ U) (u : G) (hu : u ∈ U) :
    ∃ l : L, (l : G) ∈ U ∧ ∃ v : Q, v ∈ V.subgroupOf Q ∧ u = (l : G) * (v : G) := by
  let p : Q := ⟨u, hUQ hu⟩
  let l := dQ.projection p
  have hv : ((l : G))⁻¹ * u ∈ V := dQ.projection_inv_mul_mem p
  have hlU : (l : G) ∈ U := by
    have h1 : u * ((l : G)⁻¹ * u)⁻¹ ∈ U := U.mul_mem hu (U.inv_mem (hVU hv))
    simpa [mul_assoc] using h1
  refine ⟨l, hlU, ⟨(l : G)⁻¹ * u, Q.mul_mem (Q.inv_mem (dQ.levi_le l.2)) (hUQ hu)⟩, hv, ?_⟩
  simp

/-- The inverse half modulus of a radical `V` is trivial on a subgroup of the Levi that is a
limit of compact subgroups. -/
theorem parabolicInverseHalfCharacter_eq_one (hUL : Jacquet.Localization.IsLimitOfCompactSubgroups
      (U.subgroupOf L)) (l : L) (hl : (l : G) ∈ U) :
    (parabolicInverseHalfCharacter dQ hV).toMonoidHom l = 1 := by
  change Jacquet.inverseHalfCharacter
    (HaarModulus.closedRestrictCharacter V hV L dQ.levi_le_normalizer) l = 1
  apply (Jacquet.inverseHalfCharacter_eq_one _ _).mpr
  exact positiveCharacter_eq_one_of_isLimitOfCompactSubgroups hUL
    ((HaarModulus.closedRestrictCharacter V hV L dQ.levi_le_normalizer).comp (U.subgroupOf L).subtype)
    ((HaarModulus.isOpen_ker_closedRestrictCharacter V hV L dQ.levi_le_normalizer).preimage
      continuous_subtype_val) ⟨l, hl⟩

/-- Functions in a normalized induced representation supported in a subset of `P \ G`, on the
carrier of smooth induction of the inducing covariance. -/
def inductionSupport (τ : SmoothRep.{0, uG, uV} ℂ M) (S : Set (Induction.LeftQuotient P)) :
    Submodule ℂ (Induction.SmoothFunctions P ((parabolicInducingFunctor dP hU).obj τ).ρ) where
  carrier := {f | ∀ x : G, Induction.eval P ((parabolicInducingFunctor dP hU).obj τ).ρ f x ≠ 0 →
    Induction.quotientMap P x ∈ S}
  zero_mem' := by
    intro x hx
    exact False.elim (hx rfl)
  add_mem' := by
    intro f g hf hg x hx
    by_cases hfx : Induction.eval P ((parabolicInducingFunctor dP hU).obj τ).ρ f x = 0
    · apply hg x
      intro hgx
      apply hx
      change Induction.eval P ((parabolicInducingFunctor dP hU).obj τ).ρ f x +
        Induction.eval P ((parabolicInducingFunctor dP hU).obj τ).ρ g x = 0
      rw [hfx, hgx, add_zero]
    · exact hf x hfx
  smul_mem' := by
    intro a f hf x hx
    apply hf x
    intro hfx
    apply hx
    change a • Induction.eval P ((parabolicInducingFunctor dP hU).obj τ).ρ f x = 0
    rw [hfx, smul_zero]

theorem inductionSupport_inf (τ : SmoothRep.{0, uG, uV} ℂ M)
    (S T : Set (Induction.LeftQuotient P)) :
    inductionSupport dP hU τ S ⊓ inductionSupport dP hU τ T =
      inductionSupport dP hU τ (S ∩ T) := by
  ext f
  constructor
  · rintro ⟨hS, hT⟩ x hx
    exact ⟨hS x hx, hT x hx⟩
  · intro h
    exact ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩

theorem inductionSupport_mono (τ : SmoothRep.{0, uG, uV} ℂ M)
    {S T : Set (Induction.LeftQuotient P)} (hST : S ⊆ T) :
    inductionSupport dP hU τ S ≤ inductionSupport dP hU τ T :=
  fun _ hf x hx => hST (hf x hx)

/-- Right translation by `g` preserves the functions supported in a right-`g⁻¹`-stable set. -/
theorem smoothInduced_mem_inductionSupport (τ : SmoothRep.{0, uG, uV} ℂ M)
    (S : Set (Induction.LeftQuotient P)) (g : G)
    (hS : ∀ x ∈ S, Induction.quotientRight P g⁻¹ x ∈ S)
    {f : Induction.SmoothFunctions P ((parabolicInducingFunctor dP hU).obj τ).ρ}
    (hf : f ∈ inductionSupport dP hU τ S) :
    Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ g f ∈
      inductionSupport dP hU τ S := by
  intro x hx
  have h := hS _ (hf (x * g) hx)
  simpa [Induction.quotientRight, Induction.quotientMap, mul_assoc] using h

theorem jacquetSupportFiltration_step_toSubmodule {m : ℕ}
    (s : Geometric.OrderedDoubleCosets P Q m) (k : Fin (m + 1)) (τ : SmoothRep.{0, uG, uV} ℂ M) :
    (((jacquetSupportFiltration.{uG, uV} dP hU dQ hV s).step k).obj τ).toSubmodule =
      (inductionSupport dP hU τ (s.initialOrbits k)).map
        (Jacquet.Localization.mk
          (Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ) V 1) :=
  rfl

theorem jacquetSupportFiltration_obj_apply_mk (τ : SmoothRep.{0, uG, uV} ℂ M) (l : L)
    (f : Induction.SmoothFunctions P ((parabolicInducingFunctor dP hU).obj τ).ρ) :
    ((normalizedInductionFunctor.{uG, uV} dP hU ⋙ jacquetFunctor dQ hV ⋙ SmoothRep.toRep).obj
        τ).ρ l (Jacquet.Localization.mk
          (Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ) V 1 f) =
      ((HaarModulus.closedInverseHalfCharacter V hV L dQ.levi_le_normalizer l : ℂˣ) : ℂ) •
        Jacquet.Localization.mk
          (Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ) V 1
          (Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ (l : G) f) :=
  rfl

/-- **Restriction of a vanishing central difference.** Let `ρ` be the smooth induced action of
`G`, `z ∈ G` with `P`-stable supports, and suppose that every function supported in the
`(j+2)`-nd initial union satisfies `a • ρ z f - c • f ∈ W_{U_j} + R_V(W)`. For a `P`-stable set `S`
inside that union whose intersection with the `j`-th initial union lies in `S'`, every function
supported in `S` satisfies `a • ρ z f - c • f ∈ W_{S'} + R_U(W_S)`. -/
theorem sub_mem_support_sup_relations
    (hUc : Jacquet.Localization.IsLimitOfCompactSubgroups (U.subgroupOf P)) (hVU : V ≤ U)
    (hUP : U ≤ P) (hPQ : P ≤ Q) {m : ℕ} (s : Geometric.OrderedDoubleCosets P Q m) (j : ℕ)
    (hj : j + 2 ≤ m) (S S' : Set (Induction.LeftQuotient P))
    (hS : S ⊆ s.initialOrbits ⟨j + 2, by omega⟩)
    (hSS' : S ∩ s.initialOrbits ⟨j, by omega⟩ ⊆ S')
    (τ : SmoothRep.{0, uG, uV} ℂ M) (z : G) (hzP : z ∈ P) (a c : ℂ)
    (hN : ∀ f ∈ inductionSupport dP hU τ (s.initialOrbits ⟨j + 2, by omega⟩),
      ∃ g ∈ inductionSupport dP hU τ (s.initialOrbits ⟨j, by omega⟩),
        a • Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ z f - c • f - g ∈
          Jacquet.Localization.relations
            (Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ) V 1)
    (hA : ∀ p : P, inductionSupport dP hU τ S ≤ (inductionSupport dP hU τ S).comap
      (((Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ).comp P.subtype) p))
    (f : Induction.SmoothFunctions P ((parabolicInducingFunctor dP hU).obj τ).ρ)
    (hf : f ∈ inductionSupport dP hU τ S) :
    a • Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ z f - c • f ∈
      inductionSupport dP hU τ S' ⊔
        (Jacquet.Localization.relations (Representation.subrepresentation
          ((Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ).comp P.subtype)
            (inductionSupport dP hU τ S) hA) (U.subgroupOf P) 1).map
          (inductionSupport dP hU τ S).subtype := by
  have hC : ∀ p : P, inductionSupport dP hU τ (s.initialOrbits ⟨j, by omega⟩) ≤
      (inductionSupport dP hU τ (s.initialOrbits ⟨j, by omega⟩)).comap
        (((Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ).comp
          P.subtype) p) := by
    intro p g hg
    exact smoothInduced_mem_inductionSupport dP hU τ _ (p : G)
      (fun x hx => s.initialOrbits_right_invariant _ ⟨_, hPQ (inv_mem p.2)⟩ hx) hg
  obtain ⟨g, hg, hrel⟩ := hN f (inductionSupport_mono dP hU τ hS hf)
  have hzf : Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ z f ∈
      inductionSupport dP hU τ S := hA ⟨z, hzP⟩ hf
  have hyA : a • Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ z f -
      c • f ∈ inductionSupport dP hU τ S :=
    sub_mem (Submodule.smul_mem _ a hzf) (Submodule.smul_mem _ c hf)
  have hVrel : Jacquet.Localization.relations
      (Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ) V 1 ≤
      Jacquet.Localization.relations
        ((Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ).comp P.subtype)
          (U.subgroupOf P) 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v, w⟩, rfl⟩
    have hvP : (v : G) ∈ P := hUP (hVU v.2)
    have hvU : (⟨v, hvP⟩ : P) ∈ U.subgroupOf P := hVU v.2
    exact Jacquet.Localization.sub_mem_relations _ (U.subgroupOf P) 1 ⟨⟨v, hvP⟩, hvU⟩ w
  have hy : a • Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ z f -
      c • f ∈ inductionSupport dP hU τ (s.initialOrbits ⟨j, by omega⟩) ⊔
        Jacquet.Localization.relations
          ((Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ).comp P.subtype)
            (U.subgroupOf P) 1 := by
    have heq : a • Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ z f -
        c • f = g + (a • Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ z f -
          c • f - g) := by abel
    rw [heq]
    exact Submodule.add_mem_sup hg (hVrel hrel)
  have hsm : IsSmooth ((Induction.smoothInduced P
      ((parabolicInducingFunctor dP hU).obj τ).ρ).comp P.subtype) :=
    isSmooth_comp P.subtype continuous_subtype_val (Induction.smoothInduced_smooth P _)
  have key := Jacquet.Localization.mem_inf_sup_relations (U.subgroupOf P) hUc _ hsm _ _ hA hC hyA hy
  have hle : inductionSupport dP hU τ S ⊓
      inductionSupport dP hU τ (s.initialOrbits ⟨j, by omega⟩) ≤
      inductionSupport dP hU τ S' := by
    rw [inductionSupport_inf]
    exact inductionSupport_mono dP hU τ hSS'
  exact sup_le_sup_right hle _ key

set_option maxHeartbeats 1000000 in
/-- The hypothesis of `sub_mem_support_sup_relations` from the inclusion `(z - c) F_{j+2} ⊆ F_j`
of support steps of `r_Q i_P τ`. -/
theorem exists_sub_mem_relations_of_step {m : ℕ} (s : Geometric.OrderedDoubleCosets P Q m)
    (j : ℕ) (hj : j + 2 ≤ m) (τ : SmoothRep.{0, uG, uV} ℂ M) (z : L) (c : ℂ)
    (hle : ∀ x ∈ (((jacquetSupportFiltration.{uG, uV} dP hU dQ hV s).step
        ⟨j + 2, by omega⟩).obj τ).toSubmodule,
      ((normalizedInductionFunctor.{uG, uV} dP hU ⋙ jacquetFunctor dQ hV ⋙ SmoothRep.toRep).obj
          τ).ρ z x - c • x ∈
        (((jacquetSupportFiltration.{uG, uV} dP hU dQ hV s).step ⟨j, by omega⟩).obj τ).toSubmodule)
    (f : Induction.SmoothFunctions P ((parabolicInducingFunctor dP hU).obj τ).ρ)
    (hf : f ∈ inductionSupport dP hU τ (s.initialOrbits ⟨j + 2, by omega⟩)) :
    ∃ g ∈ inductionSupport dP hU τ (s.initialOrbits ⟨j, by omega⟩),
      (((HaarModulus.closedInverseHalfCharacter V hV L dQ.levi_le_normalizer z : ℂˣ) : ℂ)) •
          Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ (z : G) f -
        c • f - g ∈ Jacquet.Localization.relations
          (Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ) V 1 := by
  have hmk := hle (Jacquet.Localization.mk
    (Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ) V 1 f)
    (by rw [jacquetSupportFiltration_step_toSubmodule]; exact ⟨f, hf, rfl⟩)
  rw [jacquetSupportFiltration_obj_apply_mk, jacquetSupportFiltration_step_toSubmodule] at hmk
  obtain ⟨g, hg, hgeq⟩ := hmk
  refine ⟨g, hg, ?_⟩
  rw [← Jacquet.Localization.mk_eq_zero, map_sub, map_sub, hgeq, map_smul, map_smul]
  exact sub_self _

end Generic

section Interior

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- The points of an open right-`B`-stable subset of `B \ G` whose whole right `Q`-orbit stays in
it form an open set, when `B \ G` is compact and `B ≤ Q` is closed. -/
theorem isOpen_rightInterior (B Q : Subgroup G) [CompactSpace (Induction.LeftQuotient B)]
    (hBQ : B ≤ Q) (hQ : IsClosed (Q : Set G)) (S : Set (Induction.LeftQuotient B))
    (hS : IsOpen S)
    (hSB : ∀ (b : B) (x : Induction.LeftQuotient B), x ∈ S →
      Induction.quotientRight B (b : G) x ∈ S) :
    IsOpen {x | ∀ q : Q, Induction.quotientRight B (q : G) x ∈ S} := by
  obtain ⟨L', hL'Q, hL'c, hL'⟩ :=
    CorrectedFiltration.exists_compact_right_representatives_of_compact_quotient B Q hBQ hQ
  set T : Set G := Induction.quotientMap B ⁻¹' S with hT
  have hTopen : IsOpen T :=
    hS.preimage (QuotientIntegration.leftQuotient_isOpenQuotientMap B).continuous
  have hTinv : Support.IsTwoSidedInvariant B B T := by
    intro g hg a ha b hb
    change Induction.quotientMap B (a * g * b) ∈ S
    have h1 : Induction.quotientMap B (a * g * b) = Induction.quotientRight B b
        (Induction.quotientMap B g) := by
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      have h2 : g * b * (a * g * b)⁻¹ = a⁻¹ := by group
      change g * b * (a * g * b)⁻¹ ∈ B
      rw [h2]
      exact inv_mem ha
    rw [h1]
    exact hSB ⟨b, hb⟩ _ hg
  have hcore := Support.isOpen_twoSidedCore_of_compact_representatives B B Q {1} L'
    (by simp) hL'Q (fun p hp => ⟨p, hp, 1, rfl, (mul_one p).symm⟩) hL' T hTinv
    isCompact_singleton hL'c hTopen
  have heq : {x | ∀ q : Q, Induction.quotientRight B (q : G) x ∈ S} =
      Induction.quotientMap B '' Support.twoSidedCore B Q T := by
    ext x
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
    constructor
    · intro hx
      refine ⟨g, ?_, rfl⟩
      rw [Support.mem_twoSidedCore_iff]
      intro a ha q hq
      have h := hTinv (g * q) (hx ⟨q, hq⟩) a ha 1 (one_mem _)
      show Induction.quotientMap B (a * g * q) ∈ S
      have h3 : a * (g * q) * 1 = a * g * q := by group
      rw [← h3]
      exact h
    · rintro ⟨g', hg', hgg'⟩ q
      rw [Support.mem_twoSidedCore_iff] at hg'
      have h := QuotientGroup.rightRel_apply.mp (Quotient.exact hgg')
      have := hg' _ h (q : G) q.2
      change Induction.quotientMap B ((g * g'⁻¹) * g' * (q : G)) ∈ S at this
      simpa [Induction.quotientRight, Induction.quotientMap, mul_assoc] using this
  rw [heq]
  exact (QuotientIntegration.leftQuotient_isOpenQuotientMap B).isOpenMap _ hcore

/-- The orbit pair cut out of an ordered orbit cover by an open invariant set containing the
orbit. -/
def orbitPairOfInterior {B Q : Subgroup G} {m : ℕ} (t : Geometric.OrderedDoubleCosets B Q m)
    (i : Fin m) (S₀ : Set (Induction.LeftQuotient B)) (hS₀ : IsOpen S₀)
    (hS₀inv : ∀ (q : Q) (x : Induction.LeftQuotient B), x ∈ S₀ →
      Induction.quotientRight B (q : G) x ∈ S₀)
    (horb : Geometric.cosetOrbit B Q (t.representative i) ⊆ S₀) :
    Geometric.OpenOrbitSupportPair B Q (t.representative i) where
  lower := S₀ ∩ t.initialOrbits i.castSucc
  upper := S₀ ∩ t.initialOrbits i.succ
  lower_invariant q x hx := ⟨hS₀inv q x hx.1, t.initialOrbits_right_invariant _ q hx.2⟩
  upper_invariant q x hx := ⟨hS₀inv q x hx.1, t.initialOrbits_right_invariant _ q hx.2⟩
  lower_open := hS₀.inter (t.initial_open _)
  upper_open := hS₀.inter (t.initial_open _)
  lower_subset_upper x hx := ⟨hx.1, t.initialOrbits_monotone (Nat.le_succ _) hx.2⟩
  difference := by
    rw [← t.initialOrbits_succ_diff i]
    ext x
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨h1, fun h => h2 ⟨‹x ∈ S₀›, h⟩⟩
    · rintro ⟨h1, h2⟩
      have hx : x ∈ S₀ := horb ((t.initialOrbits_succ_diff i) ▸ ⟨h1, h2⟩)
      exact ⟨⟨hx, h1⟩, fun h => h2 h.2⟩

end Interior

section Orbit

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] [SigmaCompactSpace G]
  {P M U Q L V : Subgroup G}
  (dP : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  (hp : Continuous dP.projection) [CompactSpace (Induction.LeftQuotient P)]
  (dQ : IsSemidirectDecomposition Q L V) (hV : IsClosed (V : Set G))
  (hP : IsClosed (P : Set G)) (hQ : IsClosed (Q : Set G))
  {w : G} (pair : Geometric.OpenOrbitSupportPair P Q w)

/-- A smooth induced function supported in the upper support of an orbit pair, as a compactly
induced section supported there. -/
def compactSupportSection (τ : SmoothRep.{0, uG, uV} ℂ M)
    (f : inductionSupport dP hU τ pair.upper) :
    (Geometric.supportSubfunctor.{0, uG, uV} (R := ℂ) P Q pair.upper pair.upper_invariant).toFunctor.obj
      ((smoothParabolicInducingFunctor dP hU hp).obj τ) :=
  ⟨SmoothRep.hom ((Induction.compactSmoothIso.{0, uG, uV} (R := ℂ) P).inv.app
      ((parabolicInducingFunctor dP hU).obj τ)) f.val, by
    intro x hx
    apply f.property x
    have h := Induction.compactSmoothIso_inv_apply_val (R := ℂ) P
      ((parabolicInducingFunctor dP hU).obj τ) f.val
    rw [← h]
    exact hx⟩

omit [T2Space G] [SigmaCompactSpace G] in
theorem compactSupportSection_val_val (τ : SmoothRep.{0, uG, uV} ℂ M)
    (f : inductionSupport dP hU τ pair.upper) :
    ((compactSupportSection dP hU hp pair τ f).val.val :
      Induction.SmoothFunctions P ((parabolicInducingFunctor dP hU).obj τ).ρ) = f.val :=
  Induction.compactSmoothIso_inv_apply_val (R := ℂ) P ((parabolicInducingFunctor dP hU).obj τ)
    f.val

omit [T2Space G] [SigmaCompactSpace G] in
theorem compactSupportSection_add (τ : SmoothRep.{0, uG, uV} ℂ M)
    (f g : inductionSupport dP hU τ pair.upper) :
    compactSupportSection dP hU hp pair τ (f + g) =
      compactSupportSection dP hU hp pair τ f + compactSupportSection dP hU hp pair τ g := by
  apply Subtype.ext
  exact map_add _ _ _

omit [T2Space G] [SigmaCompactSpace G] in
theorem compactSupportSection_smul (τ : SmoothRep.{0, uG, uV} ℂ M) (a : ℂ)
    (f : inductionSupport dP hU τ pair.upper) :
    compactSupportSection dP hU hp pair τ (a • f) = a • compactSupportSection dP hU hp pair τ f := by
  apply Subtype.ext
  exact map_smul _ _ _

omit [T2Space G] [SigmaCompactSpace G] in
theorem compactSupportSection_surjective (τ : SmoothRep.{0, uG, uV} ℂ M) :
    Function.Surjective (compactSupportSection dP hU hp pair τ) := by
  intro g
  refine ⟨⟨g.val.val, g.property⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact Induction.compactSmoothIso_inv_apply_val (R := ℂ) P
    ((parabolicInducingFunctor dP hU).obj τ) g.val.val

omit [T2Space G] [SigmaCompactSpace G] in
theorem compactSupportSection_apply (τ : SmoothRep.{0, uG, uV} ℂ M) (q : Q)
    (f : inductionSupport dP hU τ pair.upper)
    (hf : Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ (q : G) f.val ∈
      inductionSupport dP hU τ pair.upper) :
    compactSupportSection dP hU hp pair τ ⟨_, hf⟩ =
      ((Geometric.supportSubfunctor.{0, uG, uV} (R := ℂ) P Q pair.upper
        pair.upper_invariant).toFunctor.obj ((smoothParabolicInducingFunctor dP hU hp).obj τ)).ρ q
        (compactSupportSection dP hU hp pair τ f) := by
  apply Subtype.ext
  apply Subtype.ext
  change ((compactSupportSection dP hU hp pair τ ⟨_, hf⟩).val.val :
      Induction.SmoothFunctions P ((parabolicInducingFunctor dP hU).obj τ).ρ) =
    Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ (q : G)
      ((compactSupportSection dP hU hp pair τ f).val.val)
  rw [compactSupportSection_val_val, compactSupportSection_val_val]

omit [T2Space G] in
include hP hQ in
theorem restriction_compactSupportSection_eq_zero (τ : SmoothRep.{0, uG, uV} ℂ M)
    (f : inductionSupport dP hU τ pair.upper)
    (hf : f.val ∈ inductionSupport dP hU τ pair.lower) :
    ((pair.restriction (R := ℂ) hP hQ).app ((smoothParabolicInducingFunctor dP hU hp).obj τ)).hom
      (compactSupportSection dP hU hp pair τ f) = 0 := by
  apply (pair.restriction_kernel hP hQ _ _).mp
  intro x hx
  apply hf x
  have h := compactSupportSection_val_val dP hU hp pair τ f
  rw [← h]
  exact hx

omit [T2Space G] [SigmaCompactSpace G] in
theorem parabolicCoinvariantsFunctor_obj_apply_mk (Y : Rep.{max uG uV} ℂ Q) (l : L) (y : Y) :
    ((parabolicCoinvariantsFunctor dQ hV).obj Y).ρ l
        (Jacquet.Localization.mk Y.ρ (V.subgroupOf Q) 1 y) =
      (((parabolicInverseHalfCharacter dQ hV).toMonoidHom l : ℂˣ) : ℂ) •
        Jacquet.Localization.mk Y.ρ (V.subgroupOf Q) 1 (Y.ρ ⟨l, dQ.levi_le l.2⟩ y) :=
  rfl

omit [T2Space G] [SigmaCompactSpace G] in
/-- `compactSupportSection` as a linear map. -/
def compactSupportSectionLinear (τ : SmoothRep.{0, uG, uV} ℂ M) :
    inductionSupport dP hU τ pair.upper →ₗ[ℂ]
      (Geometric.supportSubfunctor.{0, uG, uV} (R := ℂ) P Q pair.upper
        pair.upper_invariant).toFunctor.obj ((smoothParabolicInducingFunctor dP hU hp).obj τ) where
  toFun := compactSupportSection dP hU hp pair τ
  map_add' := compactSupportSection_add dP hU hp pair τ
  map_smul' := compactSupportSection_smul dP hU hp pair τ

/-- The map from functions supported in the upper support of an orbit pair to the normalized
`V`-coinvariants of the orbit piece: restriction to the orbit followed by the coinvariant class. -/
def orbitPairCoinvariantMap (τ : SmoothRep.{0, uG, uV} ℂ M) :
    inductionSupport dP hU τ pair.upper →ₗ[ℂ]
      ((parabolicCoinvariantsFunctor dQ hV).obj
        ((Geometric.orbitPiece.{0, uG, uV} P Q w).obj
          ((smoothParabolicInducingFunctor dP hU hp).obj τ))) :=
  (Jacquet.Localization.mk _ (V.subgroupOf Q) 1).comp
    ((((pair.restriction (R := ℂ) hP hQ).app
      ((smoothParabolicInducingFunctor dP hU hp).obj τ)).hom.toLinearMap).comp
        (compactSupportSectionLinear dP hU hp pair τ))

theorem orbitPairCoinvariantMap_surjective (τ : SmoothRep.{0, uG, uV} ℂ M) :
    Function.Surjective (orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ) := by
  intro x
  obtain ⟨y, rfl⟩ := Jacquet.Localization.mk_surjective _ (V.subgroupOf Q) 1 x
  obtain ⟨g, rfl⟩ := pair.restriction_surjective hP hQ _ y
  obtain ⟨f, rfl⟩ := compactSupportSection_surjective dP hU hp pair τ g
  exact ⟨f, rfl⟩

omit [T2Space G] in
theorem orbitPairCoinvariantMap_eq_zero (τ : SmoothRep.{0, uG, uV} ℂ M)
    (f : inductionSupport dP hU τ pair.upper)
    (hf : f.val ∈ inductionSupport dP hU τ pair.lower) :
    orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ f = 0 := by
  change Jacquet.Localization.mk _ (V.subgroupOf Q) 1
    (((pair.restriction (R := ℂ) hP hQ).app _).hom (compactSupportSection dP hU hp pair τ f)) = 0
  rw [restriction_compactSupportSection_eq_zero dP hU hp hP hQ pair τ f hf, map_zero]

omit [T2Space G] in
theorem orbitPairCoinvariantMap_apply (τ : SmoothRep.{0, uG, uV} ℂ M) (q : Q)
    (f : inductionSupport dP hU τ pair.upper)
    (hf : Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ (q : G) f.val ∈
      inductionSupport dP hU τ pair.upper) :
    orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ ⟨_, hf⟩ =
      Jacquet.Localization.mk _ (V.subgroupOf Q) 1
        (((Geometric.orbitPiece.{0, uG, uV} P Q w).obj
          ((smoothParabolicInducingFunctor dP hU hp).obj τ)).ρ q
          (((pair.restriction (R := ℂ) hP hQ).app
            ((smoothParabolicInducingFunctor dP hU hp).obj τ)).hom
            (compactSupportSection dP hU hp pair τ f))) := by
  change Jacquet.Localization.mk _ (V.subgroupOf Q) 1
    (((pair.restriction (R := ℂ) hP hQ).app _).hom (compactSupportSection dP hU hp pair τ ⟨_, hf⟩))
      = _
  rw [compactSupportSection_apply dP hU hp pair τ q f hf, Rep.hom_comm_apply]

omit [T2Space G] in
theorem orbitPairCoinvariantMap_apply_levi (τ : SmoothRep.{0, uG, uV} ℂ M) (l : L)
    (f : inductionSupport dP hU τ pair.upper)
    (hf : Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ (l : G) f.val ∈
      inductionSupport dP hU τ pair.upper) :
    ((parabolicCoinvariantsFunctor dQ hV).obj ((Geometric.orbitPiece.{0, uG, uV} P Q w).obj
        ((smoothParabolicInducingFunctor dP hU hp).obj τ))).ρ l
        (orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ f) =
      (((parabolicInverseHalfCharacter dQ hV).toMonoidHom l : ℂˣ) : ℂ) •
        orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ ⟨_, hf⟩ := by
  rw [orbitPairCoinvariantMap_apply dP hU hp dQ hV hP hQ pair τ ⟨l, dQ.levi_le l.2⟩ f hf]
  exact parabolicCoinvariantsFunctor_obj_apply_mk dQ hV _ l _

omit [T2Space G] in
theorem orbitPairCoinvariantMap_apply_radical (τ : SmoothRep.{0, uG, uV} ℂ M) (v : Q)
    (hv : v ∈ V.subgroupOf Q) (f : inductionSupport dP hU τ pair.upper)
    (hf : Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ (v : G) f.val ∈
      inductionSupport dP hU τ pair.upper) :
    orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ ⟨_, hf⟩ =
      orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ f := by
  rw [orbitPairCoinvariantMap_apply dP hU hp dQ hV hP hQ pair τ v f hf]
  have h := Jacquet.Localization.mk_apply_subgroup (((Geometric.orbitPiece.{0, uG, uV} P Q w).obj
    ((smoothParabolicInducingFunctor dP hU hp).obj τ)).ρ) (V.subgroupOf Q) 1 ⟨v, hv⟩
    (((pair.restriction (R := ℂ) hP hQ).app
      ((smoothParabolicInducingFunctor dP hU hp).obj τ)).hom
      (compactSupportSection dP hU hp pair τ f))
  rw [MonoidHom.one_apply, Units.val_one, one_smul] at h
  exact h

set_option maxHeartbeats 1000000 in
omit [T2Space G] in
/-- The orbit-pair coinvariant map sends `U`-relations of the upper support functions to
`U ∩ L`-relations of the coinvariants, when `U` decomposes along `L ⋉ V` and the modulus of `V`
is trivial on `U ∩ L`. -/
theorem orbitPairCoinvariantMap_relations
    (hdecomp : ∀ u : G, u ∈ U → ∃ l : L, (l : G) ∈ U ∧ ∃ v : Q, v ∈ V.subgroupOf Q ∧
      u = (l : G) * (v : G))
    (hδ : ∀ l : L, (l : G) ∈ U → (parabolicInverseHalfCharacter dQ hV).toMonoidHom l = 1)
    (τ : SmoothRep.{0, uG, uV} ℂ M)
    (hA : ∀ p : P, inductionSupport dP hU τ pair.upper ≤ (inductionSupport dP hU τ pair.upper).comap
      (((Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ).comp P.subtype) p)) :
    (Jacquet.Localization.relations (Representation.subrepresentation
        ((Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ).comp P.subtype)
        (inductionSupport dP hU τ pair.upper) hA) (U.subgroupOf P) 1).map
      (orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ) ≤
    Jacquet.Localization.relations ((parabolicCoinvariantsFunctor dQ hV).obj
      ((Geometric.orbitPiece.{0, uG, uV} P Q w).obj
        ((smoothParabolicInducingFunctor dP hU hp).obj τ))).ρ (U.subgroupOf L) 1 := by
  rw [Submodule.map_le_iff_le_comap]
  unfold Jacquet.Localization.relations
  rw [Submodule.span_le]
  rintro _ ⟨⟨u, b⟩, rfl⟩
  obtain ⟨l, hlU, v, hv, huv⟩ := hdecomp ((u : P) : G) u.2
  have hinv : ∀ (g : G), g ∈ Q → ∀ b' : inductionSupport dP hU τ pair.upper,
      Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ g b'.val ∈
        inductionSupport dP hU τ pair.upper := by
    intro g hg b'
    exact smoothInduced_mem_inductionSupport dP hU τ pair.upper g
      (fun x hx => pair.upper_invariant ⟨g⁻¹, inv_mem hg⟩ x hx) b'.property
  let bv : inductionSupport dP hU τ pair.upper := ⟨_, hinv (v : G) v.2 b⟩
  have hb1 : orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ bv =
      orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ b :=
    orbitPairCoinvariantMap_apply_radical dP hU hp dQ hV hP hQ pair τ v hv b _
  have hb2 := orbitPairCoinvariantMap_apply_levi dP hU hp dQ hV hP hQ pair τ l bv
    (hinv (l : G) (dQ.levi_le l.2) bv)
  rw [hδ l hlU, Units.val_one, one_smul, hb1] at hb2
  have hub : (Representation.subrepresentation
      ((Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ).comp P.subtype)
      (inductionSupport dP hU τ pair.upper) hA) (u : P) b =
      ⟨_, hinv (l : G) (dQ.levi_le l.2) bv⟩ := by
    apply Subtype.ext
    change Induction.smoothInduced P _ ((u : P) : G) b.val =
      Induction.smoothInduced P _ (l : G) (Induction.smoothInduced P _ (v : G) b.val)
    rw [huv, map_mul, Module.End.mul_apply]
  rw [SetLike.mem_coe, Submodule.mem_comap]
  dsimp only
  rw [MonoidHom.one_apply, Units.val_one, one_smul, map_sub, hub, ← hb2]
  refine Submodule.subset_span ⟨(⟨l, hlU⟩, orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ b),
    ?_⟩
  dsimp only
  rw [MonoidHom.one_apply, Units.val_one, one_smul]

set_option maxHeartbeats 1000000 in
include hP hQ in
/-- **A vanishing central difference across an orbit pair.** Let `s` be an ordered `(P, Q₁)`-orbit
cover of `P \ G` and let an orbit pair for `(P, Q)` have upper support inside the `(j+2)`-nd
initial union and meet the `j`-th initial union only inside its lower support. Let `a ≠ 0`. If
`z ∈ L ∩ P` satisfies `a • z f - c • f ∈ W_{U_j} + R_{V₁}(W)` for every function supported in the
`(j+2)`-nd initial union, then `z` acts on the normalized `V`-coinvariants of the orbit piece by
the scalar `δ_V(z) c / a` modulo `U ∩ L`-relations, where `δ_V` is the inverse half modulus of
`V`. -/
theorem exists_relation_of_vanishing_central_difference
    (hUc : Jacquet.Localization.IsLimitOfCompactSubgroups (U.subgroupOf P)) (hUP : U ≤ P)
    (hPQ : P ≤ Q) {Q₁ V₁ : Subgroup G} (hV₁U : V₁ ≤ U) (hPQ₁ : P ≤ Q₁) {m : ℕ}
    (s : Geometric.OrderedDoubleCosets P Q₁ m) (j : ℕ) (hj : j + 2 ≤ m)
    (hup : pair.upper ⊆ s.initialOrbits ⟨j + 2, by omega⟩)
    (hlow : pair.upper ∩ s.initialOrbits ⟨j, by omega⟩ ⊆ pair.lower)
    (hdecomp : ∀ u : G, u ∈ U → ∃ l : L, (l : G) ∈ U ∧ ∃ v : Q, v ∈ V.subgroupOf Q ∧
      u = (l : G) * (v : G))
    (hδ : ∀ l : L, (l : G) ∈ U → (parabolicInverseHalfCharacter dQ hV).toMonoidHom l = 1)
    (τ : SmoothRep.{0, uG, uV} ℂ M) (z : L) (hzP : (z : G) ∈ P) (a c : ℂ) (ha : a ≠ 0)
    (hN : ∀ f ∈ inductionSupport dP hU τ (s.initialOrbits ⟨j + 2, by omega⟩),
      ∃ g ∈ inductionSupport dP hU τ (s.initialOrbits ⟨j, by omega⟩),
        a • Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ (z : G) f -
          c • f - g ∈ Jacquet.Localization.relations
            (Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ) V₁ 1) :
    ∃ κ : ℂ, ∀ x : (parabolicCoinvariantsFunctor dQ hV).obj
        ((Geometric.orbitPiece.{0, uG, uV} P Q w).obj
          ((smoothParabolicInducingFunctor dP hU hp).obj τ)),
      ((parabolicCoinvariantsFunctor dQ hV).obj ((Geometric.orbitPiece.{0, uG, uV} P Q w).obj
          ((smoothParabolicInducingFunctor dP hU hp).obj τ))).ρ z x - κ • x ∈
        Jacquet.Localization.relations ((parabolicCoinvariantsFunctor dQ hV).obj
          ((Geometric.orbitPiece.{0, uG, uV} P Q w).obj
            ((smoothParabolicInducingFunctor dP hU hp).obj τ))).ρ (U.subgroupOf L) 1 := by
  set δz : ℂ := (((parabolicInverseHalfCharacter dQ hV).toMonoidHom z : ℂˣ) : ℂ) with hδz
  refine ⟨δz * c / a, fun x => ?_⟩
  obtain ⟨f, rfl⟩ := orbitPairCoinvariantMap_surjective dP hU hp dQ hV hP hQ pair τ x
  have hA : ∀ p : P, inductionSupport dP hU τ pair.upper ≤
      (inductionSupport dP hU τ pair.upper).comap
        (((Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ).comp
          P.subtype) p) := by
    intro p g hg
    exact smoothInduced_mem_inductionSupport dP hU τ pair.upper (p : G)
      (fun y hy => pair.upper_invariant ⟨_, hPQ (inv_mem p.2)⟩ y hy) hg
  have hzf : Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ (z : G) f.val ∈
      inductionSupport dP hU τ pair.upper := hA ⟨z, hzP⟩ f.property
  have hK1 := sub_mem_support_sup_relations dP hU hUc hV₁U hUP hPQ₁ s j hj pair.upper pair.lower
    hup hlow τ (z : G) hzP a c hN hA f.val f.property
  obtain ⟨d, hd, r, hr, hdr⟩ := Submodule.mem_sup.mp hK1
  obtain ⟨r', hr', rfl⟩ := hr
  -- the element `a • z f - c • f` of the upper support
  set y : inductionSupport dP hU τ pair.upper := a • ⟨_, hzf⟩ - c • f with hy
  have hdlow : (y - r').val ∈ inductionSupport dP hU τ pair.lower := by
    have hyval : (y : Induction.SmoothFunctions P ((parabolicInducingFunctor dP hU).obj τ).ρ) =
        a • Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ (z : G) f.val -
          c • f.val := by
      rw [hy]
      rfl
    have : (y - r').val = d := by
      rw [Submodule.coe_sub, hyval, ← hdr, Submodule.subtype_apply, add_sub_cancel_right]
    rw [this]
    exact hd
  have hΘy : orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ y ∈
      Jacquet.Localization.relations ((parabolicCoinvariantsFunctor dQ hV).obj
        ((Geometric.orbitPiece.{0, uG, uV} P Q w).obj
          ((smoothParabolicInducingFunctor dP hU hp).obj τ))).ρ (U.subgroupOf L) 1 := by
    have hsplit : y = (y - r') + r' := by abel
    rw [hsplit, map_add, orbitPairCoinvariantMap_eq_zero dP hU hp dQ hV hP hQ pair τ _ hdlow,
      zero_add]
    exact orbitPairCoinvariantMap_relations dP hU hp dQ hV hP hQ pair hdecomp hδ τ hA
      ⟨r', hr', rfl⟩
  have hlevi := orbitPairCoinvariantMap_apply_levi dP hU hp dQ hV hP hQ pair τ z f hzf
  rw [hlevi]
  have heq : δz • orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ ⟨_, hzf⟩ -
      (δz * c / a) • orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ f =
      (δz / a) • orbitPairCoinvariantMap dP hU hp dQ hV hP hQ pair τ y := by
    rw [hy, map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul]
    congr 1
    · rw [div_mul_cancel₀ _ ha]
    · congr 1
      field_simp
  rw [heq]
  exact Submodule.smul_mem _ _ hΘy

set_option maxHeartbeats 1000000 in
include hP hQ in
/-- **A vanishing central difference across an adjacent orbit.** If a `(P, Q)`-orbit `O` of an
ordered orbit cover `t` lies in the `(j+2)`-nd initial union of the `(P, Q₁)`-cover `s` and misses
its `j`-th initial union, then the hypothesis of
`exists_relation_of_vanishing_central_difference`, with a nonzero coefficient `a`, makes `z` act
by a scalar on the normalized `V`-coinvariants of the orbit piece of `O`, modulo
`U ∩ L`-relations. -/
theorem exists_relation_of_vanishing_central_difference_of_orbit
    (hUc : Jacquet.Localization.IsLimitOfCompactSubgroups (U.subgroupOf P)) (hUP : U ≤ P)
    (hPQ : P ≤ Q) {Q₁ V₁ : Subgroup G} (hV₁U : V₁ ≤ U) (hPQ₁ : P ≤ Q₁) {m m₂ : ℕ}
    (s : Geometric.OrderedDoubleCosets P Q₁ m) (j : ℕ) (hj : j + 2 ≤ m)
    (t : Geometric.OrderedDoubleCosets P Q m₂) (i : Fin m₂)
    (horb_up : Geometric.cosetOrbit P Q (t.representative i) ⊆ s.initialOrbits ⟨j + 2, by omega⟩)
    (horb_low : ∀ x ∈ Geometric.cosetOrbit P Q (t.representative i),
      x ∉ s.initialOrbits ⟨j, by omega⟩)
    (hdecomp : ∀ u : G, u ∈ U → ∃ l : L, (l : G) ∈ U ∧ ∃ v : Q, v ∈ V.subgroupOf Q ∧
      u = (l : G) * (v : G))
    (hδ : ∀ l : L, (l : G) ∈ U → (parabolicInverseHalfCharacter dQ hV).toMonoidHom l = 1)
    (τ : SmoothRep.{0, uG, uV} ℂ M) (z : L) (hzP : (z : G) ∈ P) (a c : ℂ) (ha : a ≠ 0)
    (hN : ∀ f ∈ inductionSupport dP hU τ (s.initialOrbits ⟨j + 2, by omega⟩),
      ∃ g ∈ inductionSupport dP hU τ (s.initialOrbits ⟨j, by omega⟩),
        a • Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ (z : G) f -
          c • f - g ∈ Jacquet.Localization.relations
            (Induction.smoothInduced P ((parabolicInducingFunctor dP hU).obj τ).ρ) V₁ 1) :
    ∃ κ : ℂ, ∀ x : (parabolicCoinvariantsFunctor dQ hV).obj
        ((Geometric.orbitPiece.{0, uG, uV} P Q (t.representative i)).obj
          ((smoothParabolicInducingFunctor dP hU hp).obj τ)),
      ((parabolicCoinvariantsFunctor dQ hV).obj
          ((Geometric.orbitPiece.{0, uG, uV} P Q (t.representative i)).obj
            ((smoothParabolicInducingFunctor dP hU hp).obj τ))).ρ z x - κ • x ∈
        Jacquet.Localization.relations ((parabolicCoinvariantsFunctor dQ hV).obj
          ((Geometric.orbitPiece.{0, uG, uV} P Q (t.representative i)).obj
            ((smoothParabolicInducingFunctor dP hU hp).obj τ))).ρ (U.subgroupOf L) 1 := by
  have hcomp : ∀ (g₁ g₂ : G) (x : Induction.LeftQuotient P),
      Induction.quotientRight P g₂ (Induction.quotientRight P g₁ x) =
        Induction.quotientRight P (g₁ * g₂) x := by
    intro g₁ g₂ x
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
    change Induction.quotientMap P (g * g₁ * g₂) = Induction.quotientMap P (g * (g₁ * g₂))
    rw [mul_assoc]
  set S₀ : Set (Induction.LeftQuotient P) :=
    {x | ∀ q : Q, Induction.quotientRight P (q : G) x ∈ s.initialOrbits ⟨j + 2, by omega⟩}
    with hS₀
  have hS₀open : IsOpen S₀ :=
    isOpen_rightInterior P Q hPQ hQ _ (s.initial_open _)
      (fun b x hx => s.initialOrbits_right_invariant _ ⟨_, hPQ₁ b.2⟩ hx)
  have hS₀inv : ∀ (q : Q) (x : Induction.LeftQuotient P), x ∈ S₀ →
      Induction.quotientRight P (q : G) x ∈ S₀ := by
    intro q x hx q'
    rw [hcomp]
    exact hx (q * q')
  have horbS₀ : Geometric.cosetOrbit P Q (t.representative i) ⊆ S₀ := by
    intro x hx q
    exact horb_up (Geometric.cosetOrbit_right_invariant P Q _ q hx)
  let pair := orbitPairOfInterior t i S₀ hS₀open hS₀inv horbS₀
  have hup : pair.upper ⊆ s.initialOrbits ⟨j + 2, by omega⟩ := by
    intro x hx
    have := hx.1 1
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
    change Induction.quotientMap P (g * 1) ∈ _ at this
    rwa [mul_one] at this
  have hlow : pair.upper ∩ s.initialOrbits ⟨j, by omega⟩ ⊆ pair.lower := by
    rintro x ⟨⟨hx₀, hx₁⟩, hxj⟩
    refine ⟨hx₀, ?_⟩
    by_contra hx₂
    have hxo : x ∈ Geometric.cosetOrbit P Q (t.representative i) := by
      rw [← t.initialOrbits_succ_diff i]
      exact ⟨hx₁, hx₂⟩
    exact horb_low x hxo hxj
  exact exists_relation_of_vanishing_central_difference dP hU hp dQ hV hP hQ pair hUc hUP hPQ
    hV₁U hPQ₁ s j hj hup hlow hdecomp hδ τ z hzP a c ha hN

set_option maxHeartbeats 1000000 in
include hP hQ in
/-- **Adjacent support grades are linked.** Let `s` be an ordered `(P, Q₁)`-orbit cover with Levi
`L₁ ⋉ V₁` of `Q₁`, and let a `(P, Q)`-orbit `O` of `t` lie in the `(j+2)`-nd initial union of `s`
and miss its `j`-th initial union. If `z ∈ L₁ ∩ L ∩ P` does not act by a scalar on the normalized
`V`-coinvariants of the orbit piece of `O` modulo `U ∩ L`-relations, then for every scalar `c`
the central difference `z - c` does not map the support step `F_{j+2}` of `r_{Q₁} i_P τ` into
`F_j`. -/
theorem exists_not_mem_step_of_not_relation
    (hUc : Jacquet.Localization.IsLimitOfCompactSubgroups (U.subgroupOf P)) (hUP : U ≤ P)
    (hPQ : P ≤ Q) {Q₁ L₁ V₁ : Subgroup G} (dQ₁ : IsSemidirectDecomposition Q₁ L₁ V₁)
    (hV₁ : IsClosed (V₁ : Set G)) (hV₁U : V₁ ≤ U) (hPQ₁ : P ≤ Q₁) {m m₂ : ℕ}
    (s : Geometric.OrderedDoubleCosets P Q₁ m) (j : ℕ) (hj : j + 2 ≤ m)
    (t : Geometric.OrderedDoubleCosets P Q m₂) (i : Fin m₂)
    (horb_up : Geometric.cosetOrbit P Q (t.representative i) ⊆ s.initialOrbits ⟨j + 2, by omega⟩)
    (horb_low : ∀ x ∈ Geometric.cosetOrbit P Q (t.representative i),
      x ∉ s.initialOrbits ⟨j, by omega⟩)
    (hdecomp : ∀ u : G, u ∈ U → ∃ l : L, (l : G) ∈ U ∧ ∃ v : Q, v ∈ V.subgroupOf Q ∧
      u = (l : G) * (v : G))
    (hδ : ∀ l : L, (l : G) ∈ U → (parabolicInverseHalfCharacter dQ hV).toMonoidHom l = 1)
    (τ : SmoothRep.{0, uG, uV} ℂ M) (z₁ : L₁) (z : L) (hz : (z₁ : G) = (z : G))
    (hzP : (z : G) ∈ P)
    (hrank : ¬ ∃ κ : ℂ, ∀ x : (parabolicCoinvariantsFunctor dQ hV).obj
        ((Geometric.orbitPiece.{0, uG, uV} P Q (t.representative i)).obj
          ((smoothParabolicInducingFunctor dP hU hp).obj τ)),
      ((parabolicCoinvariantsFunctor dQ hV).obj
          ((Geometric.orbitPiece.{0, uG, uV} P Q (t.representative i)).obj
            ((smoothParabolicInducingFunctor dP hU hp).obj τ))).ρ z x - κ • x ∈
        Jacquet.Localization.relations ((parabolicCoinvariantsFunctor dQ hV).obj
          ((Geometric.orbitPiece.{0, uG, uV} P Q (t.representative i)).obj
            ((smoothParabolicInducingFunctor dP hU hp).obj τ))).ρ (U.subgroupOf L) 1)
    (c : ℂ) :
    ∃ x ∈ (((jacquetSupportFiltration.{uG, uV} dP hU dQ₁ hV₁ s).step
        ⟨j + 2, by omega⟩).obj τ).toSubmodule,
      ((normalizedInductionFunctor.{uG, uV} dP hU ⋙ jacquetFunctor dQ₁ hV₁ ⋙
          SmoothRep.toRep).obj τ).ρ z₁ x - c • x ∉
        (((jacquetSupportFiltration.{uG, uV} dP hU dQ₁ hV₁ s).step ⟨j, by omega⟩).obj
          τ).toSubmodule := by
  by_contra hcon
  push Not at hcon
  apply hrank
  have hN := exists_sub_mem_relations_of_step dP hU dQ₁ hV₁ s j hj τ z₁ c hcon
  rw [hz] at hN
  exact exists_relation_of_vanishing_central_difference_of_orbit dP hU hp dQ hV hP hQ hUc hUP
    hPQ hV₁U hPQ₁ s j hj t i horb_up horb_low hdecomp hδ τ z hzP _ c
    (Units.ne_zero _) hN

end Orbit

end Langlands.Aubert.General
