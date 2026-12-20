import Langlands.Representation.Aubert.General.Naturality
import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Aubert.Twisted.DiagramTwist

/-! Semilinear maps of the normalized induction--Jacquet complex over an
automorphism permuting the standard parabolic subgroups. -/

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Aubert.Twisted

open CategoryTheory Langlands.Aubert.General

universe uI uG uV

variable {ι : Type uI}
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]

/-- A continuous automorphism `θ` of `G` together with a bijection `a` of the
removed roots, such that `θ` carries the parabolic, Levi and radical indexed by
`s` onto those indexed by `a s`. -/
structure FamilyTwist (P M U : Finset ι → Subgroup G) where
  /-- The automorphism of the group. -/
  θ : G ≃ₜ* G
  /-- The induced bijection of the removed roots. -/
  a : Equiv.Perm ι
  parabolic : ∀ s g, g ∈ P s ↔ θ g ∈ P (s.map a.toEmbedding)
  levi : ∀ s g, g ∈ M s ↔ θ g ∈ M (s.map a.toEmbedding)
  radical : ∀ s g, g ∈ U s ↔ θ g ∈ U (s.map a.toEmbedding)

namespace FamilyTwist

variable {P M U : Finset ι → Subgroup G} (F : FamilyTwist P M U)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem parabolic_of_eq {s t : Finset ι} (hst : s.map F.a.toEmbedding = t) (g : G) :
    g ∈ P s ↔ F.θ g ∈ P t := hst ▸ F.parabolic s g

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem levi_of_eq {s t : Finset ι} (hst : s.map F.a.toEmbedding = t) (g : G) :
    g ∈ M s ↔ F.θ g ∈ M t := hst ▸ F.levi s g

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem radical_of_eq {s t : Finset ι} (hst : s.map F.a.toEmbedding = t) (g : G) :
    g ∈ U s ↔ F.θ g ∈ U t := hst ▸ F.radical s g

end FamilyTwist

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem smoothFunctions_ext {V : Type*} [AddCommGroup V] [Module ℂ V] {Q : Subgroup G}
    {σ : Representation ℂ Q V} {f f' : Induction.SmoothFunctions Q σ}
    (hff' : ∀ x, Induction.eval Q σ f x = Induction.eval Q σ f' x) : f = f' :=
  Subtype.ext (Subtype.ext (funext hff'))

variable {P M U : Finset ι → Subgroup G}
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hclosed : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
variable (hP : Antitone P) (hU : Monotone U)
variable (F : FamilyTwist P M U)
variable (A B : SmoothRep.{0, uG, max uG uV} ℂ G) (T : A →ₗ[ℂ] B)
  (hT : ∀ (g : G) (v : A), T (A.representation g v) = B.representation (F.θ g) (T v))

/-- The map `[v] ↦ [T v]` of unnormalized Jacquet coinvariants. -/
def valueMap {s t : Finset ι} (hst : s.map F.a.toEmbedding = t) :
    Jacquet.Localization.Coinvariants A.representation (U s) 1 →ₗ[ℂ]
      Jacquet.Localization.Coinvariants B.representation (U t) 1 :=
  Jacquet.Localization.lift A.representation (U s) 1
    (Jacquet.Localization.mk B.representation (U t) 1 ∘ₗ T) (fun u v => by
      change Jacquet.Localization.mk B.representation (U t) 1 (T (A.representation u v)) =
        (((1 : U s →* ℂˣ) u : ℂˣ) : ℂ) • Jacquet.Localization.mk B.representation (U t) 1 (T v)
      rw [hT]
      have hm := Jacquet.Localization.mk_apply_subgroup B.representation (U t) 1
        ⟨F.θ u, (F.radical_of_eq hst u).mp u.property⟩ (T v)
      simpa using hm)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
@[simp]
theorem valueMap_mk {s t : Finset ι} (hst : s.map F.a.toEmbedding = t) (v : A) :
    valueMap F A B T hT hst (Jacquet.Localization.mk A.representation (U s) 1 v) =
      Jacquet.Localization.mk B.representation (U t) 1 (T v) := rfl

theorem coefficientRepresentation_mk (s : Finset ι) (p : P s) (v : A) :
    Complex.coefficientRepresentation P M U h hclosed A s p
        (Jacquet.Localization.mk A.representation (U s) 1 v) =
      ((HaarModulus.closedHalfCharacter (U s) (hclosed s) (P s) (h s).le_normalizer p : ℂˣ) :
        ℂ) •
        (((HaarModulus.closedInverseHalfCharacter (U s) (hclosed s) (M s)
          (h s).levi_le_normalizer ((h s).projection p) : ℂˣ) : ℂ) •
          Jacquet.Localization.mk A.representation (U s) 1
            (A.representation (((h s).projection p : M s) : G) v)) := rfl

/-- The coinvariant map intertwines the normalized Levi actions, inflated to the
parabolics, along `θ`. -/
theorem valueMap_coefficient {s t : Finset ι} (hst : s.map F.a.toEmbedding = t) (p : P s)
    (x : Jacquet.Localization.Coinvariants A.representation (U s) 1) :
    valueMap F A B T hT hst (Complex.coefficientRepresentation P M U h hclosed A s p x) =
      Complex.coefficientRepresentation P M U h hclosed B t
        (GroupTransport.subgroupEquiv F.θ (F.parabolic_of_eq hst) p)
        (valueMap F A B T hT hst x) := by
  obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective A.representation (U s) 1 x
  rw [coefficientRepresentation_mk, valueMap_mk, coefficientRepresentation_mk, map_smul,
    map_smul, valueMap_mk, hT]
  have hproj := GroupTransport.projection_transport (h t) (h s) F.θ
    (F.parabolic_of_eq hst) (F.levi_of_eq hst) (F.radical_of_eq hst) p
  have hproj' : F.θ (((h s).projection p : M s) : G) =
      (((h t).projection (GroupTransport.subgroupEquiv F.θ (F.parabolic_of_eq hst) p) :
        M t) : G) := congrArg Subtype.val hproj
  rw [GroupTransport.closedHalfCharacter_transport F.θ (F.radical_of_eq hst)
      (F.parabolic_of_eq hst) (hclosed t) (hclosed s) (h t).le_normalizer (h s).le_normalizer p,
    GroupTransport.closedInverseHalfCharacter_transport F.θ (F.radical_of_eq hst)
      (F.levi_of_eq hst) (hclosed t) (hclosed s) (h t).levi_le_normalizer
      (h s).levi_le_normalizer ((h s).projection p), hproj, hproj']

/-- The coinvariant map as an intertwining map into the pulled-back action. -/
def valueIntertwining {s t : Finset ι} (hst : s.map F.a.toEmbedding = t) :
    (Complex.coefficientRepresentation P M U h hclosed A s).IntertwiningMap
      ((Complex.coefficientRepresentation P M U h hclosed B t).comp
        (GroupTransport.subgroupEquiv F.θ (F.parabolic_of_eq hst)).toMonoidHom) where
  toLinearMap := valueMap F A B T hT hst
  isIntertwining' p := LinearMap.ext fun x => valueMap_coefficient h hclosed F A B T hT hst p x

/-- The semilinear map of normalized induction--Jacquet terms:
`f ↦ (x ↦ [T] (f (θ⁻¹ x)))`. -/
def termTransport {s t : Finset ι} (hst : s.map F.a.toEmbedding = t) :
    Complex.Term P M U h hclosed A s →ₗ[ℂ] Complex.Term P M U h hclosed B t :=
  (Induction.precomposeSmoothInducedGroupEquiv F.θ
      (GroupTransport.subgroupEquiv F.θ (F.parabolic_of_eq hst)).toMulEquiv
      (fun _ => rfl) (fun _ => rfl)).symm.toLinearMap ∘ₗ
    (Induction.smoothInducedMap (P s) (valueIntertwining h hclosed F A B T hT hst)).toLinearMap

theorem termTransport_eval {s t : Finset ι} (hst : s.map F.a.toEmbedding = t)
    (f : Complex.Term P M U h hclosed A s) (x : G) :
    Induction.eval (P t) (Complex.coefficientRepresentation P M U h hclosed B t)
        (termTransport h hclosed F A B T hT hst f) x =
      valueMap F A B T hT hst
        (Induction.eval (P s) (Complex.coefficientRepresentation P M U h hclosed A s) f
          (F.θ.symm x)) := rfl

/-- The term map is semilinear for the right-translation actions along `θ`. -/
theorem termTransport_representation {s t : Finset ι} (hst : s.map F.a.toEmbedding = t)
    (g : G) (f : Complex.Term P M U h hclosed A s) :
    termTransport h hclosed F A B T hT hst (Complex.termRepresentation P M U h hclosed A s g f) =
      Complex.termRepresentation P M U h hclosed B t (F.θ g)
        (termTransport h hclosed F A B T hT hst f) := by
  apply smoothFunctions_ext
  intro x
  change valueMap F A B T hT hst
      (Induction.eval (P s) (Complex.coefficientRepresentation P M U h hclosed A s) f
        (F.θ.symm x * g)) =
    valueMap F A B T hT hst
      (Induction.eval (P s) (Complex.coefficientRepresentation P M U h hclosed A s) f
        (F.θ.symm (x * F.θ g)))
  rw [map_mul, F.θ.symm_apply_apply]

/-- The term maps commute with the canonical transitions. -/
theorem termTransport_transition {s s' t t' : Finset ι} (hs : s.map F.a.toEmbedding = t)
    (hs' : s'.map F.a.toEmbedding = t') (hss' : s ⊆ s') (htt' : t ⊆ t')
    (f : Complex.Term P M U h hclosed A s) :
    termTransport h hclosed F A B T hT hs'
        (Complex.transition P M U h hclosed hδ hP hU A hss' f) =
      Complex.transition P M U h hclosed hδ hP hU B htt'
        (termTransport h hclosed F A B T hT hs f) := by
  apply smoothFunctions_ext
  intro x
  change valueMap F A B T hT hs'
      (Jacquet.Localization.transitionLinear (U s) (U s') (hU hss') 1 1 (fun _ => rfl)
        A.representation
        (Induction.eval (P s) (Complex.coefficientRepresentation P M U h hclosed A s) f
          (F.θ.symm x))) =
    Jacquet.Localization.transitionLinear (U t) (U t') (hU htt') 1 1 (fun _ => rfl)
      B.representation
      (valueMap F A B T hT hs
        (Induction.eval (P s) (Complex.coefficientRepresentation P M U h hclosed A s) f
          (F.θ.symm x)))
  obtain ⟨v, hv⟩ := Jacquet.Localization.mk_surjective A.representation (U s) 1
    (Induction.eval (P s) (Complex.coefficientRepresentation P M U h hclosed A s) f
      (F.θ.symm x))
  rw [← hv]
  rfl

variable [LinearOrder ι]

/-- The term maps form a twist of the normalized cut diagrams over `a`. -/
def diagramTwist :
    DiagramTwist (Complex.diagram P M U h hclosed hδ hP hU A)
      (Complex.diagram P M U h hclosed hδ hP hU B) F.a where
  obj s := termTransport h hclosed F A B T hT (rfl : s.map F.a.toEmbedding = _)
  natural hst v := termTransport_transition h hclosed hδ hP hU F A B T hT rfl rfl hst
    (Finset.map_subset_map.mpr hst) v

theorem diagramTwist_app {s t : Finset ι} (hst : s.map F.a.toEmbedding = t)
    (f : Complex.Term P M U h hclosed A s) :
    (diagramTwist h hclosed hδ hP hU F A B T hT).app hst f =
      termTransport h hclosed F A B T hT hst f := by
  subst hst
  exact (diagramTwist h hclosed hδ hP hU F A B T hT).app_rfl _ f

omit [LinearOrder ι] in
/-- Normalized functor maps act on values by `[v] ↦ [φ v]`. -/
theorem termMap_eval [Fintype ι] {A B : SmoothRep.{0, uG, max uG uV} ℂ G} (φ : A ⟶ B)
    (s : Finset ι) (f : Complex.Term P M U h hclosed A s) (x : G) (v : A)
    (hv : Induction.eval (P s) (Complex.coefficientRepresentation P M U h hclosed A s) f x =
      Jacquet.Localization.mk A.representation (U s) 1 v) :
    Induction.eval (P s) (Complex.coefficientRepresentation P M U h hclosed B s)
        (Complex.termMap P M U h hclosed φ s f) x =
      Jacquet.Localization.mk B.representation (U s) 1 (SmoothRep.hom φ v) := by
  change Jacquet.Localization.mapLinear (U s) 1 (SmoothRep.hom φ)
    (Induction.eval (P s) (Complex.coefficientRepresentation P M U h hclosed A s) f x) = _
  rw [hv]
  rfl

section Degree

variable [Fintype ι]

/-- The signed semilinear map on the homogeneous degree `k`: the component at
`t` is the orientation sign of `a` on `a⁻¹ t` times the term map from `a⁻¹ t`. -/
def degreeTwist (k : ℕ) :
    Complex.Degree P M U h hclosed A k →ₗ[ℂ] Complex.Degree P M U h hclosed B k :=
  (diagramTwist h hclosed hδ hP hU F A B T hT).degree k

omit [Fintype ι] in
theorem degreeTwist_apply (k : ℕ) (x : Complex.Degree P M U h hclosed A k)
    (t : {t : Finset ι // t.card = k}) :
    degreeTwist h hclosed hδ hP hU F A B T hT k x t =
      orientationSign F.a (t.1.map F.a.symm.toEmbedding) •
        termTransport h hclosed F A B T hT (map_symm_map F.a t.1)
          (x ⟨t.1.map F.a.symm.toEmbedding,
            (DiagramTwist.card_map_symm (a := F.a) t.1).trans t.2⟩) := by
  have hdeg := (diagramTwist h hclosed hδ hP hU F A B T hT).degree_apply k x t
  rw [diagramTwist_app] at hdeg
  exact hdeg

omit [Fintype ι] in
/-- The degree map is semilinear for the ambient actions along `θ`. -/
theorem degreeTwist_representation (k : ℕ) (g : G) (x : Complex.Degree P M U h hclosed A k) :
    degreeTwist h hclosed hδ hP hU F A B T hT k
        (Complex.degreeRepresentation P M U h hclosed A k g x) =
      Complex.degreeRepresentation P M U h hclosed B k (F.θ g)
        (degreeTwist h hclosed hδ hP hU F A B T hT k x) := by
  funext t
  rw [degreeTwist_apply]
  change _ = Complex.termRepresentation P M U h hclosed B t.1 (F.θ g)
    (degreeTwist h hclosed hδ hP hU F A B T hT k x t)
  rw [degreeTwist_apply, map_smul]
  change _ • termTransport h hclosed F A B T hT (map_symm_map F.a t.1)
    (Complex.termRepresentation P M U h hclosed A _ g _) = _
  rw [termTransport_representation]

/-- The degree maps commute with the signed differentials. -/
theorem degreeTwist_differential (k : ℕ) (x : Complex.Degree P M U h hclosed A k) :
    degreeTwist h hclosed hδ hP hU F A B T hT (k + 1)
        (Complex.differential P M U h hclosed hδ hP hU A k x) =
      Complex.differential P M U h hclosed hδ hP hU B k
        (degreeTwist h hclosed hδ hP hU F A B T hT k x) :=
  (diagramTwist h hclosed hδ hP hU F A B T hT).degree_differential k x

theorem degreeTwist_boundary (k : ℕ) (x : Complex.Degree P M U h hclosed A k)
    (hx : x ∈ Complex.boundary P M U h hclosed hδ hP hU A k) :
    degreeTwist h hclosed hδ hP hU F A B T hT k x ∈
      Complex.boundary P M U h hclosed hδ hP hU B k := by
  cases k with
  | zero =>
    have hx0 : x = 0 := (Submodule.mem_bot ℂ).mp hx
    rw [hx0, map_zero]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨y, rfl⟩ := hx
    exact ⟨degreeTwist h hclosed hδ hP hU F A B T hT k y,
      (degreeTwist_differential h hclosed hδ hP hU F A B T hT k y).symm⟩

/-- The induced semilinear map of terminal cokernels. -/
def terminalTwist (k : ℕ) :
    Complex.Terminal P M U h hclosed hδ hP hU A k →ₗ[ℂ]
      Complex.Terminal P M U h hclosed hδ hP hU B k :=
  Submodule.mapQ (Complex.boundary P M U h hclosed hδ hP hU A k)
    (Complex.boundary P M U h hclosed hδ hP hU B k)
    (degreeTwist h hclosed hδ hP hU F A B T hT k)
    (fun x hx => degreeTwist_boundary h hclosed hδ hP hU F A B T hT k x hx)

theorem terminalTwist_projection (k : ℕ) (x : Complex.Degree P M U h hclosed A k) :
    terminalTwist h hclosed hδ hP hU F A B T hT k
        (Complex.terminalProjection P M U h hclosed hδ hP hU A k x) =
      Complex.terminalProjection P M U h hclosed hδ hP hU B k
        (degreeTwist h hclosed hδ hP hU F A B T hT k x) := rfl

theorem terminalTwist_representation (k : ℕ) (g : G)
    (y : Complex.Terminal P M U h hclosed hδ hP hU A k) :
    terminalTwist h hclosed hδ hP hU F A B T hT k
        (Complex.terminalRepresentation P M U h hclosed hδ hP hU A k g y) =
      Complex.terminalRepresentation P M U h hclosed hδ hP hU B k (F.θ g)
        (terminalTwist h hclosed hδ hP hU F A B T hT k y) := by
  obtain ⟨x, rfl⟩ := Complex.terminalProjection_surjective P M U h hclosed hδ hP hU A k y
  change Complex.terminalProjection P M U h hclosed hδ hP hU B k
      (degreeTwist h hclosed hδ hP hU F A B T hT k
        (Complex.degreeRepresentation P M U h hclosed A k g x)) =
    Complex.terminalProjection P M U h hclosed hδ hP hU B k
      (Complex.degreeRepresentation P M U h hclosed B k (F.θ g)
        (degreeTwist h hclosed hδ hP hU F A B T hT k x))
  rw [degreeTwist_representation]

end Degree

section Naturality

variable [Fintype ι]
variable {A' B' : SmoothRep.{0, uG, max uG uV} ℂ G} (T' : A' →ₗ[ℂ] B')
  (hT' : ∀ (g : G) (v : A'), T' (A'.representation g v) = B'.representation (F.θ g) (T' v))

/-- Morphisms commuting with the value maps commute with the degree maps. -/
theorem degreeMap_degreeTwist (φ : A ⟶ A') (ψ : B ⟶ B')
    (hφψ : ∀ v : A, SmoothRep.hom ψ (T v) = T' (SmoothRep.hom φ v))
    (k : ℕ) (x : Complex.Degree P M U h hclosed A k) :
    Complex.degreeMap P M U h hclosed hδ hP hU ψ k
        (degreeTwist h hclosed hδ hP hU F A B T hT k x) =
      degreeTwist h hclosed hδ hP hU F A' B' T' hT' k
        (Complex.degreeMap P M U h hclosed hδ hP hU φ k x) := by
  refine DiagramTwist.degree_mapDegree (diagramTwist h hclosed hδ hP hU F A B T hT)
    (diagramTwist h hclosed hδ hP hU F A' B' T' hT')
    (fun s => (Complex.termMap P M U h hclosed φ s).toLinearMap)
    (fun s => (Complex.termMap P M U h hclosed ψ s).toLinearMap)
    (fun hst v => LinearMap.congr_fun
      (Complex.termMap_natural P M U h hclosed hδ hP hU ψ hst) v) ?_ k x
  intro s f
  apply smoothFunctions_ext
  intro x
  obtain ⟨v, hv⟩ := Jacquet.Localization.mk_surjective A.representation (U s) 1
    (Induction.eval (P s) (Complex.coefficientRepresentation P M U h hclosed A s) f
      (F.θ.symm x))
  change Induction.eval _ (Complex.coefficientRepresentation P M U h hclosed B' _)
      (Complex.termMap P M U h hclosed ψ _ (termTransport h hclosed F A B T hT rfl f)) x =
    valueMap F A' B' T' hT' rfl
      (Induction.eval (P s) (Complex.coefficientRepresentation P M U h hclosed A' s)
        (Complex.termMap P M U h hclosed φ s f) (F.θ.symm x))
  rw [termMap_eval h hclosed φ s f (F.θ.symm x) v hv.symm, valueMap_mk,
    termMap_eval h hclosed ψ _ (termTransport h hclosed F A B T hT rfl f) x (T v)
      (by rw [termTransport_eval, ← hv, valueMap_mk]), hφψ]

/-- Morphisms commuting with the value maps commute with the terminal maps. -/
theorem terminalMap_terminalTwist (φ : A ⟶ A') (ψ : B ⟶ B')
    (hφψ : ∀ v : A, SmoothRep.hom ψ (T v) = T' (SmoothRep.hom φ v))
    (k : ℕ) (y : Complex.Terminal P M U h hclosed hδ hP hU A k) :
    Complex.terminalMap P M U h hclosed hδ hP hU ψ k
        (terminalTwist h hclosed hδ hP hU F A B T hT k y) =
      terminalTwist h hclosed hδ hP hU F A' B' T' hT' k
        (Complex.terminalMap P M U h hclosed hδ hP hU φ k y) := by
  obtain ⟨x, rfl⟩ := Complex.terminalProjection_surjective P M U h hclosed hδ hP hU A k y
  change Complex.terminalProjection P M U h hclosed hδ hP hU B' k
      (Complex.degreeMap P M U h hclosed hδ hP hU ψ k
        (degreeTwist h hclosed hδ hP hU F A B T hT k x)) =
    Complex.terminalProjection P M U h hclosed hδ hP hU B' k
      (degreeTwist h hclosed hδ hP hU F A' B' T' hT' k
        (Complex.degreeMap P M U h hclosed hδ hP hU φ k x))
  rw [degreeMap_degreeTwist h hclosed hδ hP hU F A B T hT T' hT' φ ψ hφψ]

end Naturality

section Involution

/-- If `θ` and `a` are involutions and `S ∘ T = id`, the signed degree maps are
mutually inverse. -/
theorem degreeTwist_degreeTwist (S : B →ₗ[ℂ] A)
    (hS : ∀ (g : G) (v : B), S (B.representation g v) = A.representation (F.θ g) (S v))
    (hθ : ∀ g, F.θ (F.θ g) = g) (ha : Function.Involutive F.a)
    (hST : ∀ v, S (T v) = v) (k : ℕ) (x : Complex.Degree P M U h hclosed A k) :
    degreeTwist h hclosed hδ hP hU F B A S hS k
        (degreeTwist h hclosed hδ hP hU F A B T hT k x) = x := by
  refine DiagramTwist.degree_degree (diagramTwist h hclosed hδ hP hU F A B T hT)
    (diagramTwist h hclosed hδ hP hU F B A S hS) ha ?_ k x
  intro s t hst hts f
  rw [diagramTwist_app, diagramTwist_app]
  apply smoothFunctions_ext
  intro x
  rw [termTransport_eval, termTransport_eval]
  obtain ⟨v, hv⟩ := Jacquet.Localization.mk_surjective A.representation (U s) 1
    (Induction.eval (P s) (Complex.coefficientRepresentation P M U h hclosed A s) f
      (F.θ.symm (F.θ.symm x)))
  have hθs : F.θ.symm (F.θ.symm x) = x := by
    apply F.θ.injective
    rw [F.θ.apply_symm_apply]
    apply F.θ.injective
    rw [F.θ.apply_symm_apply, hθ]
  rw [← hv, valueMap_mk, valueMap_mk, hST, hv, hθs]

end Involution

end Langlands.Aubert.Twisted
