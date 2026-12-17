import Langlands.AlgebraicGeometry.EtaleInertiaTestKernel
import Langlands.AlgebraicGeometry.ComponentMonodromyFundamentalGroup
import Langlands.AlgebraicGeometry.FiniteLocallyFreeEquivalenceRelationQuotientProof
import Langlands.AlgebraicGeometry.FiniteInvariantFactorization
import Langlands.AbelianScheme.FiniteEtaleQuotientPropertyDescent
import Langlands.AlgebraicGeometry.GeometricallyReducedOfAlgClosedProof
import Langlands.AlgebraicGeometry.CurveFinitePullbackDegree
import Langlands.AlgebraicGeometry.TraitModelGeometry
import Langlands.AlgebraicGeometry.FiniteEtale.ConnectedCoverFiber

/-!
# Component stabilizer and inertia from monodromy

The kernel orbit is bounded above by constructing a finite étale quotient
of the marked component. Its kernel pair is a clopen union of the loci
where the two projections differ by an element of component inertia.
The opposite inclusion uses the pointed covers in `EtaleInertiaTestKernel`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Langlands.AlgebraicGeometry.ComponentComparison

variable {X D Y T : Scheme.{u}} {k : Type u} [Field k]

private theorem geom (x : T) : ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K)
    (a : Spec (.of K) ⟶ T), a (IsLocalRing.closedPoint K) = x := by
  let K := AlgebraicClosure (T.residueField x)
  refine ⟨K, inferInstance, inferInstance, Spec.map (CommRingCat.ofHom (algebraMap (T.residueField x) K)) ≫
    T.fromSpecResidueField x, T.fromSpecResidueField_apply x _⟩

private theorem curveFlat (q : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 q]
    [IsIntegral X] [IsIntegral D] (p : D ⟶ X) [Surjective p] : Flat p := by
  let : X.Over (Spec (.of k)) := ⟨q⟩
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 q›
  apply Scheme.Hom.flat_of_apply_genericPoint_eq_genericPoint (k := k)
  have h := (genericPoint_spec D).image p.continuous
  rw [Set.image_univ, Set.range_eq_univ.mpr p.surjective, closure_univ] at h
  exact h.eq (genericPoint_spec X)

private theorem openDiagonal (p : D ⟶ X) (b : D ⟶ Y) (e : Y ⟶ X)
    [Surjective b] [Flat b] [IsFinite b] (hb : b ≫ e = p)
    {R : Scheme.{u}} (i : R ⟶ pullback p p) [IsOpenImmersion i]
    (hp : IsPullback (i ≫ pullback.fst p p) (i ≫ pullback.snd p p) b b) :
    IsOpenImmersion (pullback.diagonal e) := by
  subst p
  let m := pullback.map (b ≫ e) (b ≫ e) e e b b (𝟙 X) (Category.comp_id _) (Category.comp_id _)
  have h : IsPullback i (i ≫ pullback.fst _ _ ≫ b) m (pullback.diagonal e) := by
    refine IsPullback.mk' ?_ (fun _ _ _ h _ => (cancel_mono i).mp h) ?_
    · apply pullback.hom_ext
      · simp [m]
      · simpa [m] using hp.w.symm
    · intro T a c hac
      have h1 : a ≫ pullback.fst _ _ ≫ b = c := by
        simpa [m] using congrArg (· ≫ pullback.fst e e) hac
      have h2 : a ≫ pullback.snd _ _ ≫ b = c := by
        simpa [m] using congrArg (· ≫ pullback.snd e e) hac
      let l := hp.lift (a ≫ pullback.fst _ _) (a ≫ pullback.snd _ _) (by simp [h1, h2])
      have hl : l ≫ i = a := by
        apply pullback.hom_ext
        · rw [Category.assoc]; exact hp.lift_fst _ _ _
        · rw [Category.assoc]; exact hp.lift_snd _ _ _
      exact ⟨l, hl, by rw [← Category.assoc, hl, h1]⟩
  apply MorphismProperty.of_isPullback_of_descendsAlong (P := @IsOpenImmersion)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) h _ ‹IsOpenImmersion i›
  exact ⟨⟨MorphismProperty.pullbackMap (P := @Surjective) ‹_› ‹_› rfl rfl,
    MorphismProperty.pullbackMap (P := @Flat) ‹_› ‹_› rfl rfl⟩,
    MorphismProperty.pullbackMap (P := @QuasiCompact) inferInstance inferInstance rfl rfl⟩

private theorem finiteEtaleDesc (q : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 q]
    [IsLocallyNoetherian X] [IsIntegral X] [IsIntegral D] (p : D ⟶ X)
    [Surjective p] [IsFinite p] (b : D ⟶ Y) (e : Y ⟶ X) [Surjective b] [Flat b]
    [IsFinite b] (hb : b ≫ e = p) [IsOpenImmersion (pullback.diagonal e)] :
    IsFinite e ∧ Etale e := by
  subst p
  have : IsSeparated e :=
    Langlands.AbelianScheme.FiniteEtaleQuotientPropertyDescent.isSeparated_of_comp_of_surjective_of_universallyClosed b e
  have : LocallyOfFiniteType e :=
    FiniteFlatSourceDescent.locallyOfFiniteType_of_comp_of_isFinite_of_flat_of_surjective b e
  have : IsReduced Y := GeometricallyReducedOfAlgClosedProof.isReduced_of_flat_of_surjective b
  have : IrreducibleSpace Y := b.surjective.irreducibleSpace b.continuous
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  have : Surjective e := Surjective.of_comp b e
  exact ⟨isFinite_of_surjective_precomp b e, Etale.iff_flat_and_formallyUnramified.mpr
    ⟨curveFlat q e, inferInstance, LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance⟩⟩

private theorem clopenQuotient (q : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 q]
    [IsLocallyNoetherian X] [IsIntegral X] [IsIntegral D] (p : D ⟶ X)
    [Surjective p] [IsFinite p] (R : (pullback p p).Opens) (hclosed : IsClosed R.carrier)
    (r : ∀ (K : Type u) [Field K], (Spec (.of K) ⟶ D) → (Spec (.of K) ⟶ D) → Prop)
    (he : ∀ K [Field K], Equivalence (r K))
    (hR : ∀ K [Field K] [IsAlgClosed K] (c : Spec (.of K) ⟶ pullback p p),
      c (IsLocalRing.closedPoint K) ∈ R ↔ r K (c ≫ pullback.fst p p) (c ≫ pullback.snd p p)) :
    ∃ (Y : Scheme.{u}) (b : D ⟶ Y) (e : Y ⟶ X), IsFinite e ∧ Etale e ∧ b ≫ e = p ∧
      ∀ K [Field K] [IsAlgClosed K] (a a' : Spec (.of K) ⟶ D), a ≫ b = a' ≫ b → r K a a' := by
  have : Flat p := curveFlat q p
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsClosedImmersion R.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [R.range_ι]; exact hclosed)
  let t := R.ι ≫ pullback.fst p p
  let s := R.ι ≫ pullback.snd p p
  have hts : t ≫ p = s ≫ p := by simp [t, s, pullback.condition]
  have mono : Mono (prod.lift t s) := by
    constructor
    intro T a b hab
    apply (cancel_mono R.ι).mp
    apply pullback.hom_ext
    · simpa [t] using congrArg (· ≫ prod.fst) hab
    · simpa [s] using congrArg (· ≫ prod.snd) hab
  have mem {K : Type u} [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ R.toScheme) :
      r K (a ≫ t) (a ≫ s) := by
    simpa [t, s] using (hR K (a ≫ R.ι)).mp (a (IsLocalRing.closedPoint K)).2
  have lift {T : Scheme.{u}} (a a' : T ⟶ D) (h : a ≫ p = a' ≫ p)
      (h' : ∀ K [Field K] [IsAlgClosed K] (c : Spec (.of K) ⟶ T), r K (c ≫ a) (c ≫ a')) :
      ∃ l : T ⟶ R.toScheme, l ≫ t = a ∧ l ≫ s = a' := by
    have hs : Set.range (pullback.lift a a' h) ⊆ Set.range R.ι := by
      rw [R.range_ι]
      rintro _ ⟨z, rfl⟩
      obtain ⟨K, _, _, c, rfl⟩ := geom z
      apply (hR K (c ≫ pullback.lift a a' h)).mpr
      simpa using h' K c
    exact ⟨IsOpenImmersion.lift _ _ hs, by simp [t], by simp [s]⟩
  have refl (T : Scheme.{u}) (a : T ⟶ D) := lift a a rfl (fun K _ _ _ => (he K).refl _)
  have symm (T : Scheme.{u}) (a : T ⟶ R.toScheme) :=
    lift (a ≫ s) (a ≫ t) (by simp [hts]) (fun K _ _ c => by
      simpa using (he K).symm (mem (c ≫ a)))
  have trans (T : Scheme.{u}) (a a' : T ⟶ R.toScheme) (h : a ≫ s = a' ≫ t) :=
    lift (a ≫ t) (a' ≫ s) (by rw [Category.assoc, hts, ← Category.assoc, h, Category.assoc,
      hts, ← Category.assoc]) (fun K _ _ c => by
        have ha := mem (c ≫ a)
        have ha' := mem (c ≫ a')
        rw [Category.assoc, Category.assoc, h] at ha
        rw [Category.assoc, Category.assoc] at ha'
        exact (he K).trans ha ha')
  obtain ⟨Y, b, hp, hfin, hflat, _, hsurj⟩ := finiteLocallyFreeEquivalenceRelationQuotient
    D R.toScheme t s mono refl symm trans (by unfold t; infer_instance) (by unfold t; infer_instance)
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr (by unfold t; infer_instance))
    (by unfold s; infer_instance) (by unfold s; infer_instance)
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr (by unfold s; infer_instance))
    (exists_affine_open_of_equalizing_affine t s p hts)
  let e := descendInvariantMap b hp p hts
  have hb : b ≫ e = p := descendInvariantMap_fac _ _ _ _
  have : IsOpenImmersion (pullback.diagonal e) := openDiagonal p b e hb R.ι hp
  obtain ⟨h1, h2⟩ := finiteEtaleDesc q p b e hb
  refine ⟨Y, b, e, h1, h2, hb, ?_⟩
  intro K _ _ a a' hab
  simpa only [hp.lift_fst, hp.lift_snd] using mem (hp.lift a a' hab)

private theorem equalityLocus {C : Scheme.{u}} (π : C ⟶ X) [IsFinite π] (a b : T ⟶ C)
    (h : a ≫ π = b ≫ π) : ∃ S : Set T, IsClosed S ∧
      ∀ K [Field K] (c : Spec (.of K) ⟶ T), c (IsLocalRing.closedPoint K) ∈ S ↔ c ≫ a = c ≫ b := by
  let d := pullback.diagonal π
  let l := pullback.lift a b h
  refine ⟨l ⁻¹' Set.range d, (d.isClosedMap.isClosed_range).preimage l.continuous, ?_⟩
  intro K _ c
  let z := IsLocalRing.closedPoint K
  change (c ≫ l) z ∈ Set.range d ↔ _
  constructor
  · rintro ⟨x, hx⟩
    have he : (pullback π π).fromSpecResidueField ((c ≫ l) z) ≫ pullback.fst π π =
        (pullback π π).fromSpecResidueField ((c ≫ l) z) ≫ pullback.snd π π := by
      rw [← hx, ← cancel_epi (Spec.map (d.residueFieldMap x))]
      simp [d]
    have eq := congrArg (Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo (c ≫ l))) ≫ ·) he
    rw [← Category.assoc, ← Category.assoc,
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField] at eq
    simpa [l] using eq
  · intro hc
    have hd : (c ≫ a) ≫ d = c ≫ l := by
      apply pullback.hom_ext <;> simp [d, l, hc]
    exact ⟨(c ≫ a) z, by rw [← Scheme.Hom.comp_apply, hd]⟩

variable {C U : Scheme.{u}} {Γ : Type v} [Group Γ] (ρ : Γ →* Aut C) (π : C ⟶ X)
  (hπ : ∀ g, (ρ g).asIso.hom ≫ π = π) (j : U ⟶ X)

private theorem act (a : T ⟶ C) (g h : Γ) :
    a ≫ (ρ (g * h)).asIso.hom = (a ≫ (ρ h).asIso.hom) ≫ (ρ g).asIso.hom := by
  rw [map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc]

private theorem collision (x : C) {K : Type u} [Field K] [IsAlgClosed K]
    (a : Spec (.of K) ⟶ C) (ha : Set.range a ⊆ connectedComponent x)
    {g h : Γ} (hh : h ∈ componentInertia ρ x)
    (eq : a ≫ (ρ g).asIso.hom = a ≫ (ρ h).asIso.hom) : g ∈ componentInertia ρ x := by
  have fix : a ≫ (ρ (h⁻¹ * g)).asIso.hom = a := by
    rw [act, eq, ← act, inv_mul_cancel, map_one, Aut.one_asIso, Iso.refl_hom, Category.comp_id]
  let y := a (IsLocalRing.closedPoint K)
  have hy : y ∈ connectedComponent x := ha ⟨_, rfl⟩
  have hy' : (ρ (h⁻¹ * g)).asIso.hom y = y := by
    unfold y
    rw [← Scheme.Hom.comp_apply, fix]
  have hmem : h⁻¹ * g ∈ componentStabilizer ρ x := by
    change (ρ (h⁻¹ * g)).asIso.hom x ∈ connectedComponent x
    have hx : x ∈ connectedComponent y := by rw [← connectedComponent_eq hy]; exact mem_connectedComponent
    have hm := aut_hom_mem_connectedComponent ρ (g := h⁻¹ * g) hx
    rwa [hy', ← connectedComponent_eq hy] at hm
  have hm : h⁻¹ * g ∈ componentInertia ρ x :=
    Subgroup.subset_closure ⟨hmem, K, inferInstance, inferInstance, a, fix, ha⟩
  simpa using (componentInertia ρ x).mul_mem hh hm

include hπ in
private theorem torsor [IsOpenImmersion j] (ht : IsGeometricTorsorOver ρ π hπ j)
    {K : Type u} [Field K] [IsAlgClosed K] (a b : Spec (.of K) ⟶ C)
    (hab : a ≫ π = b ≫ π) (ha : (a ≫ π) (IsLocalRing.closedPoint K) ∈ Set.range j) :
    ∃! g, b = a ≫ (ρ g).asIso.hom := by
  have hs : Set.range (a ≫ π) ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z (IsLocalRing.closedPoint K)]
  let d := IsOpenImmersion.lift j (a ≫ π) hs
  have hd : a ≫ π = d ≫ j := (IsOpenImmersion.lift_fac _ _ _).symm
  let A := pullback.lift a d hd
  let B := pullback.lift b d (hab.symm.trans hd)
  have iff (g : Γ) : B = A ≫ restrictedAction ρ π hπ j g ↔ b = a ≫ (ρ g).asIso.hom := by
    constructor
    · intro hg
      simpa [A, B, restrictedAction] using congrArg (· ≫ pullback.fst π j) hg
    · intro hg
      apply pullback.hom_ext <;> simp [A, B, restrictedAction, hg]
  exact (existsUnique_congr iff).mp (ht K A B (by simp [A, B]))

private theorem orbits (i : D ⟶ C) (I : Subgroup Γ) (K : Type u) [Field K] :
    Equivalence (fun a b : Spec (.of K) ⟶ D => ∃ g ∈ I, b ≫ i = (a ≫ i) ≫ (ρ g).asIso.hom) := by
  constructor
  · exact fun a => ⟨1, I.one_mem, by simp⟩
  · rintro a b ⟨g, hg, h⟩
    exact ⟨g⁻¹, I.inv_mem hg, by rw [h, ← act, inv_mul_cancel]; simp⟩
  · rintro a b c ⟨g, hg, h⟩ ⟨f, hf, h'⟩
    exact ⟨f * g, I.mul_mem hf hg, by rw [h', h, act]⟩

include hπ in
private theorem inertiaLocus [Finite Γ] [IsFinite π] [IsOpenImmersion j]
    (ht : IsGeometricTorsorOver ρ π hπ j) (hd : Dense (Set.range j))
    (x : C) (a b : T ⟶ C) (hab : a ≫ π = b ≫ π) (ho : IsOpenMap (a ≫ π))
    (ha : Set.range a ⊆ connectedComponent x) :
    ∃ R : T.Opens, IsClosed R.carrier ∧
      ∀ K [Field K] [IsAlgClosed K] (c : Spec (.of K) ⟶ T),
        c (IsLocalRing.closedPoint K) ∈ R ↔
          ∃ g ∈ componentInertia ρ x, c ≫ b = (c ≫ a) ≫ (ρ g).asIso.hom := by
  choose S hc hs using fun g : Γ =>
    equalityLocus π b (a ≫ (ρ g).asIso.hom) (by rw [Category.assoc, hπ g, hab])
  have cover : ∀ z : T, ∃ g, z ∈ S g := by
    have h : (a ≫ π) ⁻¹' Set.range j ⊆ ⋃ g, S g := by
      intro z hz
      obtain ⟨K, _, _, c, rfl⟩ := geom z
      obtain ⟨g, hg, -⟩ := torsor ρ π hπ j ht (c ≫ a) (c ≫ b) (by simp [hab]) hz
      exact Set.mem_iUnion.mpr ⟨g, (hs g K c).mpr (by rw [hg, Category.assoc])⟩
    exact fun z => Set.mem_iUnion.mp
      ((isClosed_iUnion_of_finite hc).closure_subset ((hd.preimage ho).mono h z))
  let I : Set Γ := componentInertia ρ x
  let L := ⋃ g ∈ I, S g
  have closed (J : Set Γ) : IsClosed (⋃ g ∈ J, S g) := J.toFinite.isClosed_biUnion fun g _ => hc g
  have comp : Lᶜ = ⋃ g ∈ Iᶜ, S g := by
    ext z
    simp only [L, Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
    constructor
    · intro hn
      obtain ⟨g, hg⟩ := cover z
      exact ⟨g, fun hi => hn ⟨g, hi, hg⟩, hg⟩
    · rintro ⟨g, hg, hzg⟩ ⟨f, hf, hzf⟩
      obtain ⟨K, _, _, c, rfl⟩ := geom z
      apply hg
      apply collision ρ x (c ≫ a) (by rintro _ ⟨z, rfl⟩; exact ha ⟨c z, rfl⟩) hf
      rw [Category.assoc, Category.assoc, ← (hs g K c).mp hzg, (hs f K c).mp hzf]
  have hop : IsOpen L := isClosed_compl_iff.mp (by rw [comp]; exact closed _)
  refine ⟨⟨L, hop⟩, closed I, ?_⟩
  intro K _ _ c
  change c (IsLocalRing.closedPoint K) ∈ L ↔ _
  simp only [L, I, Set.mem_iUnion, exists_prop, hs, Category.assoc, SetLike.mem_coe]

include hπ in
private theorem inertiaQuotient [Finite Γ] [IsFinite π] [IsOpenImmersion j]
    (ht : IsGeometricTorsorOver ρ π hπ j) (hd : Dense (Set.range j))
    (q : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 q] [IsLocallyNoetherian X]
    [IsIntegral X] [IsIntegral D] (x : C) (i : D ⟶ C) (hi : Set.range i ⊆ connectedComponent x)
    [Surjective (i ≫ π)] [IsFinite (i ≫ π)] :
    ∃ (Y : Scheme.{u}) (b : D ⟶ Y) (e : Y ⟶ X), IsFinite e ∧ Etale e ∧ b ≫ e = i ≫ π ∧
      ∀ K [Field K] [IsAlgClosed K] (a a' : Spec (.of K) ⟶ D), a ≫ b = a' ≫ b →
        ∃ g ∈ componentInertia ρ x, a' ≫ i = (a ≫ i) ≫ (ρ g).asIso.hom := by
  let p := i ≫ π
  have : Flat p := curveFlat q p
  have : LocallyOfFinitePresentation p := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr
    (by unfold p; infer_instance)
  have ho : IsOpenMap ((pullback.fst p p ≫ i) ≫ π) := by
    rw [Category.assoc]
    exact p.isOpenMap.comp (pullback.fst p p).isOpenMap
  obtain ⟨R, hc, hR⟩ := inertiaLocus ρ π hπ j ht hd x (pullback.fst p p ≫ i) (pullback.snd p p ≫ i)
    (by rw [Category.assoc, Category.assoc]; exact pullback.condition) ho
    (by rintro _ ⟨z, rfl⟩; exact hi ⟨pullback.fst p p z, rfl⟩)
  refine clopenQuotient q p R hc (fun K _ a a' =>
    ∃ g ∈ componentInertia ρ x, a' ≫ i = (a ≫ i) ≫ (ρ g).asIso.hom)
    (orbits ρ i (componentInertia ρ x)) ?_
  intro K _ _ c
  simpa only [Category.assoc] using hR K c

open FiniteEtale

private theorem kernel_fix {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (u : Spec (.of Ω) ⟶ U) (σ : FundamentalGroup u (geometricFiberFinite u))
    (hσ : σ ∈ (fundamentalGroupMap j u (u ≫ j) rfl (geometricFiberFinite u)
      (geometricFiberFinite (u ≫ j))).ker) (p : T ⟶ U) [IsFinite p] [Etale p]
    (a : Fiber u (cover p)) (e : Y ⟶ X) [IsFinite e] [Etale e] (φ : T ⟶ Y)
    (hφ : φ ≫ e = p ≫ j) : a.left ≫ φ = (σ • a).left ≫ φ := by
  let c : Fiber (u ≫ j) (cover e) := Over.homMk (a.left ≫ φ) (by
    change _ ≫ e = u ≫ j
    rw [Category.assoc, hφ, ← Category.assoc, show a.left ≫ p = u from Over.w a])
  have H := fundamentalGroupMap_smul_left_of_comp j u (u ≫ j) rfl
    (geometricFiberFinite u) (geometricFiberFinite (u ≫ j)) σ c a φ hφ rfl
  rw [MonoidHom.mem_ker] at hσ
  rw [hσ, one_smul] at H
  exact H

private theorem closed_open_inclusion (V : T.Opens) (hV : IsClosed V.carrier) :
    IsClosedImmersion V.ι := IsClosedImmersion.of_isPreimmersion _ (by rw [V.range_ι]; exact hV)

private theorem component_surj [IsFinite π] [IsOpenImmersion j] [Etale (pullback.snd π j)]
    [IsIntegral X] (D : C.Opens) (hD : IsClosed D.carrier)
    (h : Nonempty (↥((pullback.fst π j) ⁻¹ᵁ D))) : Surjective (D.ι ≫ π) := by
  have := closed_open_inclusion D hD
  let V := (pullback.fst π j) ⁻¹ᵁ D
  let f := V.ι ≫ pullback.snd π j ≫ j
  have hsub : Set.range f ⊆ Set.range (D.ι ≫ π) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨pullback.fst π j z.1, z.2⟩, by
      change (pullback.fst π j ≫ π) z.1 = (pullback.snd π j ≫ j) z.1
      rw [pullback.condition]⟩
  have : Nonempty V.toScheme := h
  have hd : Dense (Set.range f) := f.isOpenMap.isOpen_range.dense (Set.range_nonempty _)
  exact ⟨fun x => (D.ι ≫ π).isClosedMap.isClosed_range.closure_subset (hd.mono hsub x)⟩

private theorem component_integral [IsNormal C] [IsLocallyNoetherian C]
    (D : C.Opens) (x : C) (hD : D.carrier = connectedComponent x) : IsIntegral D.toScheme := by
  have hh := TraitModel.isLocallyPreirreducible_of_stalk_isDomain (X := C) fun _ => inferInstance
  have hi : IsIrreducible D.carrier := by
    rw [hD]
    exact (EtaleNormalLocallyIrreducible.isIrreducible_connectedComponent_and_isOpen hh x).1
  have : IrreducibleSpace D.toScheme := Subtype.irreducibleSpace hi
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private theorem integralBase (q : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 q]
    [IsLocallyNoetherian X] [ConnectedSpace X] : IsIntegral X := by
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have : IsReduced X := SmoothReducedBase.isReduced_of_smooth_of_isReduced q
  have : IrreducibleSpace X := EtaleNormalLocallyIrreducible.irreducibleSpace_of_connectedSpace
    (TraitModel.isLocallyPreirreducible_of_stalk_isDomain
      (fun z => (smoothNormalDomainStalks _ q inferInstance z).1))
  exact isIntegral_of_irreducibleSpace_of_isReduced X

variable [IsFinite π] [IsOpenImmersion j] [Etale (pullback.snd π j)] [IsNormal C]
  [IsLocallyNoetherian X] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (u : Spec (.of Ω) ⟶ U)
  (p : Fiber u (cover (pullback.snd π j)))

private theorem full_image [ConnectedSpace U] [IsLocallyNoetherian U]
    (x : C) (hx : x ∈ Set.range (p.left ≫ pullback.fst π j)) :
    monodromyImage ρ π hπ j u p ⊤ = componentStabilizer ρ x := by
  let z := IsLocalRing.closedPoint Ω
  let r := pullback.fst π j
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
  have hx' : x = r (p.left z) := by
    obtain ⟨y, rfl⟩ := hx
    rw [Subsingleton.elim (α := ↥(Spec (.of Ω))) y z]; rfl
  rw [hx']
  ext g
  let a : Fiber u (cover (pullback.snd π j)) :=
    Over.homMk (p.left ≫ restrictedAction ρ π hπ j g) (by
      change _ ≫ pullback.snd π j = u
      simpa [restrictedAction] using (show p.left ≫ pullback.snd π j = u from Over.w p))
  have ha : r (a.left z) = (ρ g).asIso.hom (r (p.left z)) := by
    have h : a.left ≫ r = p.left ≫ r ≫ (ρ g).asIso.hom := by
      change (p.left ≫ restrictedAction ρ π hπ j g) ≫ r = _
      simp [r, restrictedAction]
    exact congrArg (fun f => f z) h
  change _ ↔ (ρ g).asIso.hom (r (p.left z)) ∈ connectedComponent (r (p.left z))
  rw [← ha]
  constructor
  · rintro ⟨σ, -, hσ⟩
    have hm := (EtaleInertiaTest.orbit_iff u _ p a).mp ⟨σ, Over.OverMorphism.ext hσ⟩
    exact r.continuous.image_connectedComponent_subset _ ⟨_, hm, rfl⟩
  · intro h
    have hm := EtaleInertiaTest.mem_component_of_open r (fun _ => inferInstance) _ _ h
    obtain ⟨σ, hσ⟩ := (EtaleInertiaTest.orbit_iff u _ p a).mpr hm
    exact ⟨σ, Subgroup.mem_top _, by rw [hσ]; rfl⟩

private theorem kernel_subset [Finite Γ] (ht : IsGeometricTorsorOver ρ π hπ j)
    (q : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 q] [IsIntegral X]
    (x : C) (hx : x ∈ Set.range (p.left ≫ pullback.fst π j)) :
    monodromyImage ρ π hπ j u p (fundamentalGroupMap j u (u ≫ j) rfl (geometricFiberFinite u)
      (geometricFiberFinite (u ≫ j))).ker ⊆ (componentInertia ρ x : Set Γ) := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
  let D := connectedComponentOpen C x
  have hc : IsClosed D.carrier := isClosed_connectedComponent
  have := closed_open_inclusion D hc
  have : IsIntegral D.toScheme := component_integral D x rfl
  let r := pullback.fst π j
  let s := pullback.snd π j
  let V := r ⁻¹ᵁ D
  have := closed_open_inclusion V (hc.preimage r.continuous)
  have hmark : Set.range p.left ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hx
    rw [Subsingleton.elim (α := ↥(Spec (.of Ω))) z w]
    exact mem_connectedComponent
  let l := IsOpenImmersion.lift V.ι p.left hmark
  have hl : l ≫ V.ι = p.left := IsOpenImmersion.lift_fac ..
  let a : Fiber u (cover (V.ι ≫ s)) := Over.homMk l (by
    change l ≫ V.ι ≫ s = u
    rw [← Category.assoc, hl]
    exact Over.w p)
  have hv : Nonempty V.toScheme := ⟨l (IsLocalRing.closedPoint Ω)⟩
  have : Surjective (D.ι ≫ π) := component_surj π j D hc hv
  have hd : Dense (Set.range j) := j.isOpenMap.isOpen_range.dense
    ⟨_, u (IsLocalRing.closedPoint Ω), rfl⟩
  obtain ⟨Y, b, e, hfin, het, hb, he⟩ := inertiaQuotient ρ π hπ j ht hd q x D.ι
    (by rw [D.range_ι]; exact Set.Subset.rfl)
  have hV : Set.range (V.ι ≫ r) ⊆ Set.range D.ι := by
    rw [D.range_ι]
    rintro _ ⟨z, rfl⟩
    exact z.2
  let d := IsOpenImmersion.lift D.ι (V.ι ≫ r) hV
  have hd' : d ≫ D.ι = V.ι ≫ r := IsOpenImmersion.lift_fac ..
  have hf : (d ≫ b) ≫ e = (V.ι ≫ s) ≫ j := by
    rw [Category.assoc, hb, ← Category.assoc, hd', Category.assoc, Category.assoc]
    exact congrArg (V.ι ≫ ·) pullback.condition
  rintro g ⟨σ, hσ, hg⟩
  have hk := kernel_fix j u σ hσ (V.ι ≫ s) a e (d ≫ b) hf
  rw [← Category.assoc, ← Category.assoc] at hk
  obtain ⟨f, hfI, hf⟩ := he Ω _ _ hk
  let m : cover (V.ι ≫ s) ⟶ cover s := ObjectProperty.homMk (Over.homMk V.ι)
  have ham : a ≫ m.hom = p := Over.OverMorphism.ext hl
  have hs : (σ • a) ≫ m.hom = σ • p := by rw [← smul_naturality, ham]
  have hs' : (σ • a).left ≫ V.ι = p.left ≫ restrictedAction ρ π hπ j g :=
    (congrArg (fun y => y.left) hs).trans hg
  have ha : a.left ≫ V.ι = p.left := hl
  rw [Category.assoc, hd', ← Category.assoc, hs', Category.assoc a.left, hd',
    ← Category.assoc, ha] at hf
  apply collision ρ x (p.left ≫ r) _ hfI
  · simpa [r, restrictedAction] using hf
  · rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hx
    rw [Subsingleton.elim (α := ↥(Spec (.of Ω))) z w]
    exact mem_connectedComponent

end Langlands.AlgebraicGeometry.ComponentComparison

namespace Langlands.AlgebraicGeometry
open ComponentComparison

/-- Component stabilizer and inertia as the two images of pointed fundamental groups. -/
theorem componentMonodromyFundamentalGroup : ComponentMonodromyFundamentalGroupStatement.{u,v} := by
  intro k _ _ X U C q _ _ j _ Γ _ _ ρ π _ _ hπ _ _ ht Ω _ _ u p x hx
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  have : IsIntegral X := integralBase q
  have : Nonempty U := ⟨u (IsLocalRing.closedPoint Ω)⟩
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian j
  have : IrreducibleSpace U := j.isOpenEmbedding.irreducibleSpace
  exact ⟨full_image ρ π hπ j u p x hx, Set.Subset.antisymm
    (kernel_subset ρ π hπ j u p ht q x hx)
    (EtaleInertiaTest.inertia_subset_kernel ρ π hπ j u p x hx)⟩

end Langlands.AlgebraicGeometry
