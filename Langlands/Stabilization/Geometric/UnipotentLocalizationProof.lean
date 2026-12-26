import Langlands.Stabilization.Geometric.UnipotentLocalization
import Langlands.Stabilization.Geometric.WeylGeometryProof
import Langlands.Stabilization.Geometric.WeylConstancyProof
import Langlands.Stabilization.Geometric.TranslateFinitenessProof
import Langlands.Stabilization.Geometric.UnipotentOrbitProof
import Langlands.Stabilization.Geometric.RationalTorusFibreProof
import Langlands.Stabilization.Geometric.Descent.UnipotentBlocks
import Langlands.Stabilization.Geometric.Descent.SemisimpleBlocks
import Langlands.Stabilization.Geometric.Descent.RationalOrbit
import Langlands.Stabilization.Geometric.StableCentralSeparationProof

/-! # Projection to one central translate at a finite place: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

namespace UnipotentLocalization

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

/-! ### The Weyl cutoffs and the fibre kernels -/

/-- The transported coefficients of the generalized Weyl polynomial of a tagged local point. -/
def localCoeffs (G : GlobalKGroup F) (v : Place F)
    (x : (G.localGroup v).toMultipleGroup.points) : ℕ → placeCompletion F v :=
  ((weylPolynomial ((G.localGroup v).component x.1).reductive x.2).map
    (AtPlace.equiv F v).toRingHom).coeff

theorem localCoeffs_eq (hconst : WeylConstancyStatement.{u}) {v : Place F}
    (x y : (G.localGroup v).toMultipleGroup.points) (t : Z.LocalPoints v)
    (h : (G.localGroup v).toMultipleGroup.GeometricallyConjugate (i := x.1) (j := y.1)
      x.2 (rationalPoints.map ((Z.localTorus v).embed y.1) t * y.2)) :
    localCoeffs G v x = localCoeffs G v y := by
  have he := (hconst.1 _ _ _ _ _ _ h).trans
    (weylPolynomial_mul_central _ ((Z.localTorus v).central y.1 _ t) y.2)
  unfold localCoeffs
  rw [he]

theorem weylCutoffs_of_stableCutoffs (hgeom : WeylGeometryStatement.{u})
    (hconst : WeylConstancyStatement.{u}) (w : S) (ht : T.StableCutoffs w) :
    T.WeylCutoffs w := by
  intro U hu f
  have hc : Z.StableClopen w.val (localCoeffs G w.val ⁻¹' U) := by
    constructor
    · intro i
      let C := (G.localGroup w.val).component i
      let := C.pointTopology
      apply hu.preimage (f := fun x : C.points => localCoeffs G w.val ⟨i, x⟩)
      apply continuous_pi
      intro n
      simp only [localCoeffs, Polynomial.coeff_map]
      exact (AtPlace.continuous_equiv w.val).comp ((hgeom.1 _ C).2 n)
    · intro x y t h
      rw [Set.mem_preimage, Set.mem_preimage, localCoeffs_eq hconst x y t h]
  exact ht _ hc f

theorem stableFibreKernels_of_stableOrbitalKernels (hconst : WeylConstancyStatement.{u}) (w : S)
    (hd : D.StableOrbitalKernels w) : D.StableFibreKernels w := by
  obtain ⟨B, hB, hk⟩ := hd
  refine ⟨B, ?_, hk⟩
  intro L hL
  obtain ⟨A, hA, hvan⟩ := hB L hL
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, fun f _ => hvan f (by simp)⟩
  refine ⟨G.weylCoefficients S w x, fun f hf => hvan f (hf.mono_right ?_)⟩
  intro y hy
  obtain ⟨t, ht⟩ := hA y hy x hx
  exact localCoeffs_eq hconst (G.taggedPoint S w y) (G.taggedPoint S w x) t ht

/-! ### Cutting tests by local sets -/

/-- The set of points of the height domain whose local point at `w` lies in `U`. -/
def cutSet (Z : GlobalCentralTorus G) (S : Finset (Place F)) (w : S)
    (U : Set (G.localGroup w.val).toMultipleGroup.points) : Set (Z.Domain S) :=
  (G.taggedPoint S w ∘ GeometricTests.forgetHeight Z S) ⁻¹' U

theorem isClopen_cutSet (w : S) {U : Set (G.localGroup w.val).toMultipleGroup.points}
    (hU : ∀ i : (G.localGroup w.val).Index,
      letI := ((G.localGroup w.val).component i).pointTopology
      IsClopen {x : ((G.localGroup w.val).component i).points | ⟨i, x⟩ ∈ U}) :
    letI := GeometricTests.domainTopology Z S
    IsClopen (cutSet Z S w U) := by
  let : ∀ (v : S) (i : (G.localGroup v.val).Index),
      TopologicalSpace ((G.localGroup v.val).component i).points :=
    fun v i => ((G.localGroup v.val).component i).pointTopology
  let : ∀ j, TopologicalSpace (G.ComponentPoints S j) :=
    fun j => inferInstanceAs (TopologicalSpace
      (∀ v : S, ((G.localGroup v.val).component (j v)).points))
  have hc : ∀ j : G.Indices S, Continuous (fun y : Z.domain S j => y.val w) :=
    fun j => (continuous_apply w).comp continuous_subtype_val
  have hfib : ∀ j : G.Indices S, Sigma.mk j ⁻¹' cutSet Z S w U =
      (fun y : Z.domain S j => y.val w) ⁻¹' {x | ⟨j w, x⟩ ∈ U} := fun j => rfl
  constructor
  · change IsClosed (cutSet Z S w U)
    rw [isClosed_sigma_iff]
    intro j
    rw [hfib]
    exact (hU (j w)).isClosed.preimage (hc j)
  · change IsOpen (cutSet Z S w U)
    rw [isOpen_sigma_iff]
    intro j
    rw [hfib]
    exact (hU (j w)).isOpen.preimage (hc j)

theorem support_indicator_subset {f g : T.space} {A : Set (Z.Domain S)}
    (hA : letI := GeometricTests.domainTopology Z S; IsClosed A)
    (hg : g.val = A.indicator f.val) :
    T.support g ⊆ T.support f ∩ GeometricTests.forgetHeight Z S '' A := by
  let := GeometricTests.domainTopology Z S
  unfold GeometricTests.support
  rw [hg, Set.support_indicator]
  refine Set.subset_inter (Set.image_mono (closure_mono Set.inter_subset_right)) ?_
  exact Set.image_mono (closure_minimal Set.inter_subset_left hA)

/-! ### Supports of translates -/

theorem support_translate (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z S T.space)
    (z : Q.boundedOutside S) (h : T.space) {p : G.Points S}
    (hp : p ∈ T.support (Q.translateTest T hT z h)) :
    Q.translatePoint S z.val p ∈ T.support h := by
  let := GeometricTests.domainTopology Z S
  obtain ⟨q, hq, rfl⟩ := hp
  have hcont := GeometricTests.continuous_translateDomain (Z := Z) S Q z
  refine ⟨Q.translateDomain Z S z q, ?_, rfl⟩
  have hsub : Function.support (Q.translateTest T hT z h).val =
      Q.translateDomain Z S z ⁻¹' Function.support h.val := rfl
  rw [hsub] at hq
  exact hcont.closure_preimage_subset _ hq

/-! ### The unipotent forms are supported on central translates of unipotent points -/

/-- Points whose components are central translates of unipotent points. -/
def unipotentTranslates (Z : GlobalCentralTorus G) (S : Finset (Place F)) : Set (G.Points S) :=
  {p | ∃ (t : Z.Points S) (u : G.ComponentPoints S p.1),
    (∀ v : S, ((G.localGroup v.val).component (p.1 v)).Unipotent (u v)) ∧
    p.2 = Z.embedAt S p.1 t * u}

/-- A linear form vanishing on tests supported away from `unipotentTranslates`. -/
def UnipotentSupported (T : GeometricTests ζ S) (L : T.space →ₗ[ℂ] ℂ) : Prop :=
  ∀ h : T.space, Disjoint (T.support h) (unipotentTranslates Z S) → L h = 0

theorem invariant_unipotentSupported {α : D.Γ} (hα : α ∈ D.Γunip) :
    UnipotentSupported T (D.invariant α) := by
  intro h hh
  obtain ⟨C, -, hC, hvan⟩ := D.supported α
  apply hvan h
  refine hh.mono_right (Set.sUnion_subset fun c hc => ?_)
  obtain ⟨j, x, s, rfl, hs, hxs⟩ := hC c hc
  have hmem : (⟨j, s.val⟩ : G.Points S) ∈ (D.semisimple α).val := by
    rw [hs]
    exact ⟨1, 1, by simp⟩
  obtain ⟨t0, ht0⟩ := (GlobalCentralTorus.isIdentityClass_iff_mem_range hmem).mp hα
  change Z.embedAt S j t0 = s.val at ht0
  choose hss u hu hcomm hx using hxs
  rintro p ⟨z, g, rfl⟩
  have hxu : (x : G.ComponentPoints S j) = Z.embedAt S j t0 * u := by
    funext v
    rw [hx v, Pi.mul_apply, ← ht0]
  refine ⟨z * t0, MulAut.conj (g : G.ComponentPoints S j) u, fun v => ?_, ?_⟩
  · exact (hu v).conj _
  · change Z.embedAt S j z * MulAut.conj (g : G.ComponentPoints S j) x = _
    rw [hxu, map_mul, GlobalCentralTorus.conj_embedAt, map_mul, mul_assoc]

theorem unipotentSupported_of_mem_span {p : ζ.Part S} (hp : ζ.IsUnipotentPart S p)
    (d : D.U p) : UnipotentSupported T d.val := by
  have hd := (D.A p).mem_span d
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact invariant_unipotentSupported (α := ⟨p, i⟩) ((D.mem_Γunip_iff_part ⟨p, i⟩).mpr hp)
  | zero => intro h _; rfl
  | add x y _ _ hx hy =>
    intro h hh
    change x.val h + y.val h = 0
    rw [hx h hh, hy h hh, add_zero]
  | smul a x _ hx =>
    intro h hh
    change a • x.val h = 0
    rw [hx h hh, smul_zero]

theorem endoscopic_unipotentSupported {β : D.ΔE} (hβ : β ∈ D.ΔEunip) :
    UnipotentSupported T (D.endoscopic β) :=
  unipotentSupported_of_mem_span hβ _

/-! ### Central points lying in the torus at one component -/

section Frames

variable {K : Type u} [Field K] [CharZero K] {M : MultipleGroup K}

theorem geometricallyConjugate_onPoints (C : Centre M) (i k : M.Index)
    (c : rationalPoints C.Z.toGrp) :
    M.GeometricallyConjugate (i := i) (j := k) (C.onPoints i c) (C.onPoints k c) := by
  unfold MultipleGroup.GeometricallyConjugate
  intro a f hf
  have ht : (f.ψ i k).toFun (𝟙 (barSpec K)) (a ≫ C.onPoints k c) = a ≫ C.onPoints i c := by
    simp only [Centre.onPoints, rationalPoints.map_apply, ← Category.assoc]
    exact C.compatible f hf i k _ _
  rw [ht]

theorem onPoints_eq_embed (C : Centre M) (T : CentralTorus M) {i : M.Index} (k : M.Index)
    {c : rationalPoints C.Z.toGrp} {t : rationalPoints T.Z.toGrp}
    (h : C.onPoints i c = rationalPoints.map (T.embed i) t) :
    C.onPoints k c = rationalPoints.map (T.embed k) t :=
  ((geometricallyConjugate_onPoints C i k c).eq_embed_iff T t).mp h

theorem embed_mul_comm (T : CentralTorus M) (k : M.Index) (t : rationalPoints T.Z.toGrp)
    (x : (M.component k).points) :
    rationalPoints.map (T.embed k) t * x = x * rationalPoints.map (T.embed k) t :=
  (commute_of_mem_center (T.central k _ t) x).eq

end Frames

theorem mem_torusKernel_of_eq (Q : GlobalCentre G) {z : Q.boundedOutside S} {j : G.Indices S}
    {t : Z.Points S} (h : Q.atIndices S j z.val = Z.embedAt S j t) :
    z ∈ Q.torusKernel Z S := by
  intro j'
  refine ⟨t, funext fun v => ?_⟩
  have hv : (Q.localCentre v.val).onPoints (j v) (Q.rationalAt v.val z.val) =
      rationalPoints.map ((Z.localTorus v.val).embed (j v)) (t v) := congrFun h v
  exact onPoints_eq_embed (Q.localCentre v.val) (Z.localTorus v.val) (j' v) hv

/-! ### Finitely many translates meet a fixed support -/

/-- The classes whose representatives agree with `w` at the components `j`, up to the torus. -/
def agreeingClasses (Q : GlobalCentre G) (Z : GlobalCentralTorus G) (S : Finset (Place F))
    (j : G.Indices S) (w : rationalPoints Q.Z.toGrp) : Set (Q.BoundedQuotient Z S) :=
  {y | ∃ t : Z.Points S,
    Q.atIndices S j (Quotient.out y).val = Z.embedAt S j t * Q.atIndices S j w}

theorem agreeingClasses_subsingleton (Q : GlobalCentre G) (j : G.Indices S)
    (w : rationalPoints Q.Z.toGrp) : (agreeingClasses Q Z S j w).Subsingleton := by
  rintro y₁ ⟨t₁, h₁⟩ y₂ ⟨t₂, h₂⟩
  rw [← QuotientGroup.out_eq' y₁, ← QuotientGroup.out_eq' y₂]
  apply QuotientGroup.eq.mpr
  apply mem_torusKernel_of_eq Q (j := j) (t := t₁⁻¹ * t₂)
  rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, h₁, h₂, map_mul, map_inv,
    ← (Q.commute_atIndices S j w (Z.embedAt S j t₁)).eq,
    ← (Q.commute_atIndices S j w (Z.embedAt S j t₂)).eq]
  group

theorem exists_finset_disjoint (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z S T.space)
    (hcompact : T.CompactModTorus)
    (hfin : ∀ (j : G.Indices S) (K : Set (G.ComponentPoints S j)),
      TranslateFinitenessStatement F G Q Z S j K)
    (f : T.space) :
    ∃ s : Finset (Q.BoundedQuotient Z S), ∀ g : T.space, T.support g ⊆ T.support f →
      ∀ y ∉ s, Disjoint (T.support (Q.classTranslate T hT y g)) (unipotentTranslates Z S) := by
  let := GeometricTests.domainTopology Z S
  let : ∀ (v : S) (i : (G.localGroup v.val).Index),
      TopologicalSpace ((G.localGroup v.val).component i).points :=
    fun v i => ((G.localGroup v.val).component i).pointTopology
  let : ∀ j, TopologicalSpace (G.ComponentPoints S j) :=
    fun j => inferInstanceAs (TopologicalSpace
      (∀ v : S, ((G.localGroup v.val).component (j v)).points))
  obtain ⟨Kd, hKd, hcov⟩ := hcompact f
  obtain ⟨J, t, hJ, ht, rfl⟩ := IsCompact.sigma_exists_finite_sigma_eq Kd hKd
  have hK : ∀ j, IsCompact (Subtype.val '' t j : Set (G.ComponentPoints S j)) :=
    fun j => (ht j).image continuous_subtype_val
  choose s hs using fun j => hfin j _ (hK j)
  have hP : (⋃ j ∈ J, ⋃ w ∈ (s j : Set (rationalPoints Q.Z.toGrp)),
      agreeingClasses Q Z S j w).Finite :=
    hJ.biUnion fun j _ => (s j).finite_toSet.biUnion fun w _ =>
      (agreeingClasses_subsingleton Q j w).finite
  refine ⟨hP.toFinset, fun g hg y hy => ?_⟩
  rw [Set.Finite.mem_toFinset] at hy
  rw [Set.disjoint_left]
  rintro ⟨j, x⟩ hp ⟨t₀, u, hu, hx⟩
  change x = Z.embedAt S j t₀ * u at hx
  have hq := hg (support_translate Q hT _ g hp)
  obtain ⟨⟨k₁, k₂⟩, hk, t₁, hk'⟩ := hcov _ hq
  obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp hk'
  have he := eq_of_heq he
  set z := (Quotient.out y : Q.boundedOutside S) with hz
  have hmem : Z.embedAt S j (t₁⁻¹ * t₀) * Q.atIndices S j z.val * u ∈
      (Subtype.val '' t j : Set (G.ComponentPoints S j)) := by
    refine ⟨k₂, hk.2, ?_⟩
    calc k₂.val = (Z.embedAt S j t₁)⁻¹ * (Q.atIndices S j z.val * x) := by
          rw [he, inv_mul_cancel_left]
      _ = _ := by
          rw [hx, map_mul, map_inv, ← mul_assoc (Q.atIndices S j z.val),
            (Q.commute_atIndices S j z.val (Z.embedAt S j t₀)).eq]
          simp only [mul_assoc]
  obtain ⟨w, hw, t₂, ht₂⟩ := hs j z.val z.2 ⟨_, u, hu, hmem⟩
  exact hy (Set.mem_biUnion hk.1 (Set.mem_biUnion hw ⟨t₂, ht₂⟩))

/-! ### Membership in the torus at one place is global -/

theorem exists_global_of_atComponent (Q : GlobalCentre G) {v : Place F}
    {k : (G.localGroup v).Index} {c : rationalPoints Q.Z.toGrp} {t : Z.LocalPoints v}
    (h : Q.atComponent v k c = rationalPoints.map ((Z.localTorus v).embed k) t)
    (i : G.Index) :
    ∃ z₀ : rationalPoints Z.Z.toGrp, Q.onPoints i c = rationalPoints.map (Z.embed i) z₀ := by
  change (Q.localCentre v).onPoints k (Q.rationalAt v c) = _ at h
  have hv := onPoints_eq_embed (Q.localCentre v) (Z.localTorus v) ((G.localization v).index i) h
  let t' : Z.Points {v} := fun u =>
    cast (congrArg (fun w => Z.LocalPoints w) (Finset.mem_singleton.mp u.2).symm) t
  have hmem : G.rationalAt {v} i (Q.onPoints i c) ∈ (Z.embedAt {v} (G.indices {v} i)).range := by
    refine ⟨t', ?_⟩
    rw [← Q.atIndices_indices]
    funext u
    obtain ⟨u, hu⟩ := u
    obtain rfl := Finset.mem_singleton.mp hu
    exact hv.symm
  obtain ⟨z₀, hz₀⟩ := (Z.rationalAt_mem_range_iff (Finset.singleton_nonempty v) i _).mp hmem
  exact ⟨z₀, hz₀.symm⟩

theorem mem_torusKernel_of_atComponent (Q : GlobalCentre G) {v : Place F}
    {k : (G.localGroup v).Index} {c : Q.boundedOutside S} {t : Z.LocalPoints v}
    (h : Q.atComponent v k c.val = rationalPoints.map ((Z.localTorus v).embed k) t) :
    c ∈ Q.torusKernel Z S := by
  intro j
  obtain ⟨i, hi⟩ := G.onto S j
  change G.indices S i = j at hi
  subst hi
  obtain ⟨z₀, hz₀⟩ := exists_global_of_atComponent Q h i
  refine ⟨Z.rationalAt S z₀, ?_⟩
  rw [Q.atIndices_indices, hz₀, Z.embedAt_rationalAt]

/-! ### Separating values at a finite place -/

theorem exists_isClopen_separating (v : FinitePlace F) {a b : AtPlace F (Sum.inr v)}
    (h : a ≠ b) : ∃ B : Set (AtPlace F (Sum.inr v)), IsClopen B ∧ a ∈ B ∧ b ∉ B := by
  have : TotallySeparatedSpace (FiniteCompletion F v) := inferInstance
  obtain ⟨B, hB, ha, hb⟩ := exists_isClopen_of_totally_separated (α := FiniteCompletion F v) h
  exact ⟨B, hB, ha, hb⟩

section Separation

variable {K : Type u} [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
  {M : MultipleGroup K}

/-- A separating class function and a clopen set of values give a stable clopen set of
tagged points containing every central translate of the unipotent set by `c` and none by
`d`. -/
theorem exists_stable_separating (C : Centre M) (T : CentralTorus M) {i : M.Index}
    {c d : rationalPoints C.Z.toGrp}
    (hcd : ∀ t : rationalPoints T.Z.toGrp,
      C.onPoints i d ≠ rationalPoints.map (T.embed i) t * C.onPoints i c)
    (hsep : StableCentralSeparationStatement K M C T i c d hcd)
    (htot : ∀ a b : K, a ≠ b → ∃ B : Set K, IsClopen B ∧ a ∈ B ∧ b ∉ B) :
    ∃ U : Set M.points,
      (∀ k : M.Index, letI := (M.component k).pointTopology;
        IsClopen {x : (M.component k).points | ⟨k, x⟩ ∈ U}) ∧
      (∀ (x y : M.points) (t : rationalPoints T.Z.toGrp),
        M.GeometricallyConjugate (i := x.1) (j := y.1) x.2
          (rationalPoints.map (T.embed y.1) t * y.2) → (x ∈ U ↔ y ∈ U)) ∧
      (∀ (k : M.Index) (t : rationalPoints T.Z.toGrp) (u : (M.component k).points),
        (M.component k).Unipotent u →
          (⟨k, C.onPoints k c * (rationalPoints.map (T.embed k) t * u)⟩ : M.points) ∈ U) ∧
      (∀ (k : M.Index) (t : rationalPoints T.Z.toGrp) (u : (M.component k).points),
        (M.component k).Unipotent u →
          (⟨k, C.onPoints k d * (rationalPoints.map (T.embed k) t * u)⟩ : M.points) ∉ U) := by
  obtain ⟨φ, hne, hstab, hunip, hcont⟩ := hsep
  obtain ⟨B, hB, hzB, hyB⟩ := htot _ _ hne
  have hval : ∀ (e : rationalPoints C.Z.toGrp) (k : M.Index) (t : rationalPoints T.Z.toGrp)
      (u : (M.component k).points), (M.component k).Unipotent u →
      φ ⟨k, C.onPoints k e * (rationalPoints.map (T.embed k) t * u)⟩ =
        φ ⟨i, C.onPoints i e⟩ := by
    intro e k t u hu
    have h1 : φ ⟨k, C.onPoints k e * (rationalPoints.map (T.embed k) t * u)⟩ =
        φ ⟨k, C.onPoints k e * u⟩ := by
      apply hstab ⟨k, _⟩ ⟨k, _⟩ t
      have heq : C.onPoints k e * (rationalPoints.map (T.embed k) t * u) =
          rationalPoints.map (T.embed k) t * (C.onPoints k e * u) := by
        rw [← mul_assoc, ← mul_assoc]
        exact congrArg (· * u)
          (commute_of_mem_center (T.central k _ t) (C.onPoints k e)).eq.symm
      change M.GeometricallyConjugate (C.onPoints k e * (rationalPoints.map (T.embed k) t * u))
        (rationalPoints.map (T.embed k) t * (C.onPoints k e * u))
      rw [heq]
      exact MultipleGroup.GeometricallyConjugate.refl _
    have h2 : φ ⟨k, C.onPoints k e⟩ = φ ⟨i, C.onPoints i e⟩ := by
      apply hstab ⟨k, _⟩ ⟨i, _⟩ 1
      change M.GeometricallyConjugate (C.onPoints k e)
        (rationalPoints.map (T.embed i) 1 * C.onPoints i e)
      rw [map_one, one_mul]
      exact geometricallyConjugate_onPoints C k i e
    rw [h1, hunip e k u hu, h2]
  refine ⟨{x | φ x ∈ B}, fun k => ?_, fun x y t h => ?_, fun k t u hu => ?_,
    fun k t u hu => ?_⟩
  · let := (M.component k).pointTopology
    exact hB.preimage (hcont k)
  · simp only [Set.mem_ofPred_eq, hstab x y t h]
  · simp only [Set.mem_ofPred_eq, hval c k t u hu]
    exact hzB
  · simp only [Set.mem_ofPred_eq, hval d k t u hu]
    exact hyB

end Separation

/-! ### Isolating one class by a stable cutoff -/

/-- The separation statement at the finite place `v` for all pairs of local central points. -/
def SeparationAt (Q : GlobalCentre G) (Z : GlobalCentralTorus G) (v : FinitePlace F) : Prop :=
  ∀ (i : (G.localGroup (Sum.inr v)).Index)
    (c d : rationalPoints (Q.localCentre (Sum.inr v)).Z.toGrp)
    (hcd : ∀ t : Z.LocalPoints (Sum.inr v),
      (Q.localCentre (Sum.inr v)).onPoints i d ≠
        rationalPoints.map ((Z.localTorus (Sum.inr v)).embed i) t *
          (Q.localCentre (Sum.inr v)).onPoints i c),
    StableCentralSeparationStatement (AtPlace F (Sum.inr v))
      (G.localGroup (Sum.inr v)).toMultipleGroup (Q.localCentre (Sum.inr v))
      (Z.localTorus (Sum.inr v)) i c d hcd

/-- Tagged local points at `v` that are translates of unipotent points by the image of `c`
times the common central torus. -/
def centralUnipotent (Q : GlobalCentre G) (Z : GlobalCentralTorus G) (v : Place F)
    (c : rationalPoints Q.Z.toGrp) : Set (G.localGroup v).toMultipleGroup.points :=
  {x | ∃ (t : Z.LocalPoints v) (u : ((G.localGroup v).component x.1).points),
    ((G.localGroup v).component x.1).Unipotent u ∧
      x.2 = Q.atComponent v x.1 c * (rationalPoints.map ((Z.localTorus v).embed x.1) t * u)}

theorem tagged_translate_mem (Q : GlobalCentre G) (w : S) {p : G.Points S}
    (hp : p ∈ unipotentTranslates Z S) (c : rationalPoints Q.Z.toGrp) :
    G.taggedPoint S w (Q.translatePoint S c p) ∈ centralUnipotent Q Z w.val c := by
  obtain ⟨j, x⟩ := p
  obtain ⟨t, u, hu, hx⟩ := hp
  change x = Z.embedAt S j t * u at hx
  refine ⟨t w, u w, hu w, ?_⟩
  change (Q.atIndices S j c * x) w = Q.atComponent w.val (j w) c *
    (rationalPoints.map ((Z.localTorus w.val).embed (j w)) (t w) * u w)
  rw [hx, Pi.mul_apply, Pi.mul_apply]
  rfl

theorem stableClopen_univ (w : Place F) : Z.StableClopen w Set.univ :=
  ⟨fun k => by let := ((G.localGroup w).component k).pointTopology; exact isClopen_univ,
    fun _ _ _ _ => Iff.rfl⟩

theorem stableClopen_empty (w : Place F) : Z.StableClopen w ∅ :=
  ⟨fun k => by let := ((G.localGroup w).component k).pointTopology; exact isClopen_empty,
    fun _ _ _ _ => Iff.rfl⟩

theorem stableClopen_biInter {w : Place F} {I : Type*} (s : Finset I)
    {U : I → Set (G.localGroup w).toMultipleGroup.points}
    (h : ∀ y ∈ s, Z.StableClopen w (U y)) : Z.StableClopen w (⋂ y ∈ s, U y) := by
  refine ⟨fun k => ?_, fun x x' t hxx => ?_⟩
  · let := ((G.localGroup w).component k).pointTopology
    have he : {x : ((G.localGroup w).component k).points | ⟨k, x⟩ ∈ ⋂ y ∈ s, U y} =
        ⋂ y ∈ s, {x | ⟨k, x⟩ ∈ U y} := by
      ext x
      simp
    rw [he]
    exact isClopen_biInter_finset fun y hy => (h y hy).1 k
  · simp only [Set.mem_iInter]
    exact forall₂_congr fun y hy => (h y hy).2 x x' t hxx

/-- A stable clopen set at `v` containing the central unipotent translates by `z` and, when
`y ≠ z`, none of those by `y`. -/
theorem exists_stableClopen_pair (Q : GlobalCentre G) (v : FinitePlace F)
    (hsep : SeparationAt Q Z v) (z y : Q.BoundedQuotient Z S) :
    ∃ U, Z.StableClopen (Sum.inr v) U ∧
      centralUnipotent Q Z (Sum.inr v) (Quotient.out z).val ⊆ U ∧
      (y ≠ z → Disjoint (centralUnipotent Q Z (Sum.inr v) (Quotient.out y).val) U) := by
  by_cases hyz : y = z
  · exact ⟨Set.univ, stableClopen_univ _, Set.subset_univ _, fun h => (h hyz).elim⟩
  rcases isEmpty_or_nonempty (G.localGroup (Sum.inr v)).Index with hI | ⟨⟨i⟩⟩
  · exact ⟨∅, stableClopen_empty _, fun x _ => isEmptyElim x.1, fun _ => Set.disjoint_empty _⟩
  have hcd : ∀ t : Z.LocalPoints (Sum.inr v),
      (Q.localCentre (Sum.inr v)).onPoints i (Q.rationalAt _ (Quotient.out y).val) ≠
        rationalPoints.map ((Z.localTorus (Sum.inr v)).embed i) t *
          (Q.localCentre (Sum.inr v)).onPoints i (Q.rationalAt _ (Quotient.out z).val) := by
    intro t ht
    apply hyz
    rw [← QuotientGroup.out_eq' y, ← QuotientGroup.out_eq' z]
    refine (QuotientGroup.eq.mpr ?_).symm
    apply mem_torusKernel_of_atComponent Q (v := Sum.inr v) (k := i) (t := t)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    change ((Q.localCentre (Sum.inr v)).onPoints i (Q.rationalAt _ (Quotient.out z).val))⁻¹ *
      (Q.localCentre (Sum.inr v)).onPoints i (Q.rationalAt _ (Quotient.out y).val) = _
    rw [ht, embed_mul_comm, inv_mul_cancel_left]
  obtain ⟨U, hU, hst, hin, hout⟩ := exists_stable_separating (Q.localCentre (Sum.inr v))
    (Z.localTorus (Sum.inr v)) hcd (hsep i _ _ hcd) (fun a b h => exists_isClopen_separating v h)
  refine ⟨U, ⟨hU, hst⟩, ?_, fun _ => ?_⟩
  · rintro ⟨k, x⟩ ⟨t, u, hu, hx⟩
    change x = _ at hx
    rw [hx]
    exact hin k t u hu
  · rw [Set.disjoint_left]
    rintro ⟨k, x⟩ ⟨t, u, hu, hx⟩ hxU
    change x = _ at hx
    rw [hx] at hxU
    exact hout k t u hu hxU

/-- Given finitely many classes `s` outside which the unipotent forms vanish on translates,
one stable cutoff at `v` isolates the class `z`. -/
theorem exists_cutoff (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z S T.space)
    (v : FinitePlace F) (hv : Sum.inr v ∈ S) (hcut : T.StableCutoffs ⟨Sum.inr v, hv⟩)
    (hsep : SeparationAt Q Z v) (f : T.space) (s : Finset (Q.BoundedQuotient Z S))
    (hs : ∀ g : T.space, T.support g ⊆ T.support f → ∀ y ∉ s,
      (∀ α ∈ D.Γunip, D.invariant α (Q.classTranslate T hT y g) = 0) ∧
      (∀ β ∈ D.ΔEunip, D.endoscopic β (Q.classTranslate T hT y g) = 0))
    (z : Q.BoundedQuotient Z S) :
    ∃ U, Z.StableClopen (Sum.inr v) U ∧ ∃ g : T.space,
      g.val = ((G.taggedPoint S ⟨Sum.inr v, hv⟩ ∘ GeometricTests.forgetHeight Z S) ⁻¹'
        U).indicator f.val ∧
      T.support g ⊆ T.support f ∧
      (D.StableOrbitalKernels ⟨Sum.inr v, hv⟩ → f ∈ D.stablyNull → g ∈ D.stablyNull) ∧
      ∀ y : Q.BoundedQuotient Z S,
        (∀ α ∈ D.Γunip, D.invariant α (Q.classTranslate T hT y g) =
          if y = z then D.invariant α (Q.classTranslate T hT y f) else 0) ∧
        (∀ β ∈ D.ΔEunip, D.endoscopic β (Q.classTranslate T hT y g) =
          if y = z then D.endoscopic β (Q.classTranslate T hT y f) else 0) := by
  let w : S := ⟨Sum.inr v, hv⟩
  let := GeometricTests.domainTopology Z S
  choose U hU hin hout using fun y => exists_stableClopen_pair (S := S) Q v hsep z y
  let U₀ := ⋂ y ∈ s, U y
  have hU₀ : Z.StableClopen (Sum.inr v) U₀ := stableClopen_biInter s fun y _ => hU y
  have hin₀ : centralUnipotent Q Z (Sum.inr v) (Quotient.out z).val ⊆ U₀ :=
    fun x hx => Set.mem_iInter₂.mpr fun y _ => hin y hx
  have hout₀ : ∀ y ∈ s, y ≠ z →
      Disjoint (centralUnipotent Q Z (Sum.inr v) (Quotient.out y).val) U₀ :=
    fun y hy hyz => (hout y hyz).mono_right (Set.biInter_subset_of_mem hy)
  let g : T.space := ⟨_, hcut U₀ hU₀ f⟩
  let h : T.space := f - g
  have hcl : IsClopen (cutSet Z S w U₀) := isClopen_cutSet w hU₀.1
  have hgsub := support_indicator_subset (g := g) hcl.isClosed rfl
  have hhval : h.val = (cutSet Z S w U₀)ᶜ.indicator f.val := by
    rw [Set.indicator_compl]
    rfl
  have hhsub := support_indicator_subset (g := h) hcl.isOpen.isClosed_compl hhval
  have hgU : ∀ p ∈ T.support g, G.taggedPoint S w p ∈ U₀ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := (hgsub hp).2
    exact hq
  have hhU : ∀ p ∈ T.support h, G.taggedPoint S w p ∉ U₀ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := (hhsub hp).2
    exact hq
  have hfgh : f = g + h := (add_sub_cancel g f).symm
  have key : ∀ L : T.space →ₗ[ℂ] ℂ, UnipotentSupported T L →
      (∀ g' : T.space, T.support g' ⊆ T.support f → ∀ y ∉ s,
        L (Q.classTranslate T hT y g') = 0) →
      ∀ y, L (Q.classTranslate T hT y g) =
        if y = z then L (Q.classTranslate T hT y f) else 0 := by
    intro L hL hLs y
    by_cases hy : y ∈ s
    · split_ifs with hyz
      · subst hyz
        have h0 : L (Q.classTranslate T hT y h) = 0 := by
          apply hL
          rw [Set.disjoint_left]
          intro p hp hpu
          exact hhU _ (support_translate Q hT (Quotient.out y) h hp)
            (hin₀ (tagged_translate_mem Q w hpu _))
        conv_rhs => rw [hfgh]
        rw [map_add, map_add, h0, add_zero]
      · apply hL
        rw [Set.disjoint_left]
        intro p hp hpu
        exact Set.disjoint_left.mp (hout₀ y hy hyz) (tagged_translate_mem Q w hpu _)
          (hgU _ (support_translate Q hT (Quotient.out y) g hp))
    · rw [hLs g (fun p hp => (hgsub hp).1) y hy]
      split_ifs
      · exact (hLs f subset_rfl y hy).symm
      · rfl
  have hnull : D.StableOrbitalKernels w → f ∈ D.stablyNull → g ∈ D.stablyNull := by
    rintro ⟨B, hB, hk⟩ hf
    rw [hk] at hf ⊢
    intro L hL
    obtain ⟨A, hA, hvan⟩ := hB L hL
    by_cases hc : ∃ x ∈ A, G.taggedPoint S w x ∈ U₀
    · obtain ⟨x, hx, hxU⟩ := hc
      have hAU : ∀ a ∈ A, G.taggedPoint S w a ∈ U₀ := by
        intro a ha
        obtain ⟨t, ht⟩ := hA a ha x hx
        exact (hU₀.2 (G.taggedPoint S w a) (G.taggedPoint S w x) t ht).mpr hxU
      have h0 : L h = 0 :=
        hvan h (Set.disjoint_left.mpr fun p hp hpA => hhU p hp (hAU p hpA))
      have hfL := hf L hL
      rw [hfgh, map_add, h0, add_zero] at hfL
      exact hfL
    · simp only [not_exists, not_and] at hc
      exact hvan g (Set.disjoint_left.mpr fun p hp hpA => hc p hpA (hgU p hp))
  refine ⟨U₀, hU₀, g, rfl, fun p hp => (hgsub hp).1, hnull,
    fun y => ⟨fun α hα => ?_, fun β hβ => ?_⟩⟩
  · exact key _ (invariant_unipotentSupported hα)
      (fun g' hg' y' hy' => (hs g' hg' y' hy').1 α hα) y
  · exact key _ (endoscopic_unipotentSupported hβ)
      (fun g' hg' y' hy' => (hs g' hg' y' hy').2 β hβ) y

/-- Combine the Weyl properties, finiteness of translates and separation at `v`. -/
theorem unipotentLocalization_of (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z S T.space) (v : FinitePlace F) (hv : Sum.inr v ∈ S)
    (hcompact : T.CompactModTorus) (hcut : T.StableCutoffs ⟨Sum.inr v, hv⟩)
    (hfin : ∀ (j : G.Indices S) (K : Set (G.ComponentPoints S j)),
      TranslateFinitenessStatement F G Q Z S j K)
    (hsep : SeparationAt Q Z v) (hgeom : WeylGeometryStatement.{u})
    (hconst : WeylConstancyStatement.{u}) :
    UnipotentLocalizationStatement F G Z ζ S T D Q hT v hv hcompact hcut := by
  refine ⟨weylCutoffs_of_stableCutoffs hgeom hconst _ hcut,
    stableFibreKernels_of_stableOrbitalKernels hconst _,
    fun f => ?_⟩
  obtain ⟨s, hs⟩ := exists_finset_disjoint Q hT hcompact hfin f
  have hs' : ∀ g : T.space, T.support g ⊆ T.support f → ∀ y ∉ s,
      (∀ α ∈ D.Γunip, D.invariant α (Q.classTranslate T hT y g) = 0) ∧
      (∀ β ∈ D.ΔEunip, D.endoscopic β (Q.classTranslate T hT y g) = 0) :=
    fun g hg y hy => ⟨fun α hα => invariant_unipotentSupported hα _ (hs g hg y hy),
      fun β hβ => endoscopic_unipotentSupported hβ _ (hs g hg y hy)⟩
  exact ⟨s, hs', fun z => exists_cutoff Q hT v hv hcut hsep f s hs' z⟩

end UnipotentLocalization

/-- A single stable clopen cutoff isolates a central class simultaneously for all
invariant and endoscopic unipotent evaluations. -/
theorem unipotentLocalization
    (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F))
    (T : GeometricTests ζ S) (D : DistributionBasis ζ S T) (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z S T.space)
    (v : FinitePlace F) (hv : Sum.inr v ∈ S)
    (hcompact : T.CompactModTorus) (hcut : T.StableCutoffs ⟨Sum.inr v, hv⟩) :
    UnipotentLocalizationStatement F G Z ζ S T D Q hT v hv hcompact hcut :=
  UnipotentLocalization.unipotentLocalization_of Q hT v hv hcompact hcut
    (translateFiniteness F G Q Z S)
    (stableCentralSeparation (AtPlace F (Sum.inr v))
      (G.localGroup (Sum.inr v)).toMultipleGroup (Q.localCentre (Sum.inr v))
      (Z.localTorus (Sum.inr v)))
    weylGeometry weylConstancy

end Langlands.Stabilization.Geometric
