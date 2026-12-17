import Langlands.AlgebraicGeometry.StratifiedMonodromy
import Langlands.AlgebraicGeometry.ComponentMonodromyProof
import Langlands.AlgebraicGeometry.SimultaneousNormalizationFibers
import Langlands.AlgebraicGeometry.AlgebraicSpace.OrbitStratumActionRestrictionProof
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Constancy of the marked pair on the strata of a radicial stratification
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace Langlands.AlgebraicGeometry.StratifiedMonodromy

section Transport

variable {Γ : Type v} [Group Γ]

/-- An equivariant isomorphism identifies the inertia and the stabilizer of corresponding
connected components. -/
theorem componentPair_iso {C₀ C₁ : Scheme.{u}} (ρ₀ : Γ →* Aut C₀) (ρ₁ : Γ →* Aut C₁)
    (e : C₀ ≅ C₁) (he : ∀ g, (ρ₀ g).asIso.hom ≫ e.hom = e.hom ≫ (ρ₁ g).asIso.hom) (x₀ : C₀) :
    componentInertia ρ₁ (e.hom x₀) = componentInertia ρ₀ x₀ ∧
      componentStabilizer ρ₁ (e.hom x₀) = componentStabilizer ρ₀ x₀ := by
  have he' : ∀ g, (ρ₁ g).asIso.hom ≫ e.inv = e.inv ≫ (ρ₀ g).asIso.hom := fun g => by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← he g, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h₁ := (componentMonodromyStatement.{u, v} Γ).2 C₀ C₁ ρ₀ ρ₁ e.hom he x₀
  have h₂ := (componentMonodromyStatement.{u, v} Γ).2 C₁ C₀ ρ₁ ρ₀ e.inv he' (e.hom x₀)
  have hx : e.inv (e.hom x₀) = x₀ := by
    rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
    simp
  rw [hx] at h₂
  exact ⟨le_antisymm h₂.2 h₁.2, le_antisymm h₂.1 h₁.1⟩

end Transport

section BaseChange

variable {S Z T : Scheme.{u}} {G : Type v} [Group G] (p : Z ⟶ S)
  (ρ : G →* Aut (Over.mk p)) (b : S ⟶ Z) (hb : b ≫ p = 𝟙 S) (t : T ⟶ S)

/-- The action on the family pulled back along `t`. -/
def pullbackAction : G →* Aut (Over.mk (pullback.snd p t)) :=
  ((Over.pullback t).mapAut (Over.mk p)).comp ρ

/-- The section pulled back along `t`. -/
def pullbackSection : T ⟶ pullback p t :=
  pullback.lift (t ≫ b) (𝟙 T) (by rw [Category.assoc, hb, Category.comp_id, Category.id_comp])

theorem pullbackSection_snd : pullbackSection p b hb t ≫ pullback.snd p t = 𝟙 T :=
  pullback.lift_snd _ _ _

theorem pullbackAction_left_fst (g : G) :
    (pullbackAction p ρ t g).asIso.hom.left ≫ pullback.fst p t =
      pullback.fst p t ≫ (ρ g).asIso.hom.left := by
  simp [pullbackAction]

theorem pullbackAction_left_snd (g : G) :
    (pullbackAction p ρ t g).asIso.hom.left ≫ pullback.snd p t = pullback.snd p t := by
  simp [pullbackAction]

theorem geometricFiberAction_fst {Ω : Type u} [Field Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)
    (g : G) : (geometricFiberAction p ρ s g).asIso.hom ≫ pullback.fst p s =
      pullback.fst p s ≫ (ρ g).asIso.hom.left := by
  change ((Over.pullback s).map (ρ g).asIso.hom).left ≫ pullback.fst p s = _
  simp

theorem geometricFiberAction_snd {Ω : Type u} [Field Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)
    (g : G) : (geometricFiberAction p ρ s g).asIso.hom ≫ pullback.snd p s =
      pullback.snd p s := by
  change ((Over.pullback s).map (ρ g).asIso.hom).left ≫ pullback.snd p s = _
  simp

/-- The marked pair is compatible with base change. -/
theorem fiberMonodromyPair_pullback {Ω : Type u} [Field Ω] (s : Spec (CommRingCat.of Ω) ⟶ T) :
    fiberMonodromyPair (pullback.snd p t) (pullbackAction p ρ t) (pullbackSection p b hb t)
        (pullbackSection_snd p b hb t) s = fiberMonodromyPair p ρ b hb (s ≫ t) := by
  let e := pullbackLeftPullbackSndIso p t s
  have he : ∀ g, (geometricFiberAction (pullback.snd p t) (pullbackAction p ρ t) s g).asIso.hom ≫
      e.hom = e.hom ≫ (geometricFiberAction p ρ (s ≫ t) g).asIso.hom := fun g => by
    apply pullback.hom_ext
    · simp only [Category.assoc, geometricFiberAction_fst, e, pullbackLeftPullbackSndIso_hom_fst,
        pullbackLeftPullbackSndIso_hom_fst_assoc]
      rw [← Category.assoc, geometricFiberAction_fst, Category.assoc, pullbackAction_left_fst]
    · simp only [Category.assoc, geometricFiberAction_snd, e, pullbackLeftPullbackSndIso_hom_snd]
  have hx : e.hom (geometricFiberMark (pullback.snd p t) (pullbackSection p b hb t)
      (pullbackSection_snd p b hb t) s) = geometricFiberMark p b hb (s ≫ t) := by
    have hl : pullback.lift (s ≫ pullbackSection p b hb t) (𝟙 _)
        (by simp [Category.assoc, pullbackSection_snd]) ≫ e.hom =
        pullback.lift ((s ≫ t) ≫ b) (𝟙 _) (by simp [Category.assoc, hb]) := by
      apply pullback.hom_ext <;> simp [e, pullbackSection]
    rw [geometricFiberMark, geometricFiberMark, ← hl]
    rfl
  have h := componentPair_iso _ _ e he
    (geometricFiberMark (pullback.snd p t) (pullbackSection p b hb t)
      (pullbackSection_snd p b hb t) s)
  rw [hx] at h
  simp only [fiberMonodromyPair]
  rw [h.1, h.2]

end BaseChange

section Congr

variable {S Z : Scheme.{u}} {G : Type v} [Group G]

/-- Transport of an action along an equality of structure morphisms. -/
def transportAction {p p' : Z ⟶ S} (h : p = p') (ρ : G →* Aut (Over.mk p)) :
    G →* Aut (Over.mk p') :=
  h ▸ ρ

theorem transportAction_left {p p' : Z ⟶ S} (h : p = p') (ρ : G →* Aut (Over.mk p)) (g : G) :
    (transportAction h ρ g).asIso.hom.left = (ρ g).asIso.hom.left := by
  subst h
  rfl

theorem fiberMonodromyPair_transport {p p' : Z ⟶ S} (h : p = p') (ρ : G →* Aut (Over.mk p))
    (b : S ⟶ Z) (hb : b ≫ p = 𝟙 S) (hb' : b ≫ p' = 𝟙 S) {Ω : Type u} [Field Ω]
    (s : Spec (CommRingCat.of Ω) ⟶ S) :
    fiberMonodromyPair p' (transportAction h ρ) b hb' s = fiberMonodromyPair p ρ b hb s := by
  subst h
  rfl

end Congr

section Pieces

variable {N A : Scheme.{u}} {p : N ⟶ A} (R : RadicialStratification p)

/-- The inverse image of a stratum is homeomorphic to the stratum, hence irreducible. -/
theorem irreducibleSpace_pullback_inclusion (i : R.strata.Index) :
    IrreducibleSpace ↥(pullback p (R.inclusion i)) := by
  have := R.integral i
  have := R.finite i
  have := R.surjective i
  have := R.radicial i
  let f := pullback.snd p (R.inclusion i)
  have hf : IsHomeomorph f := by
    rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
    exact ⟨f.continuous, f.isClosedMap, f.injective, f.surjective⟩
  exact hf.homeomorph.symm.surjective.irreducibleSpace hf.homeomorph.symm.continuous

theorem connectedSpace_pullback_inclusion (i : R.strata.Index) :
    ConnectedSpace ↥(pullback p (R.inclusion i)) := by
  have := irreducibleSpace_pullback_inclusion R i
  exact connectedSpace_iff_univ.mpr (IrreducibleSpace.isIrreducible_univ _).isConnected

/-- A field-valued point of `N` over the stratum `i` factors through the inverse image of
the stratum. -/
theorem exists_lift_pullback_inclusion (i : R.strata.Index) {K : Type u} [Field K]
    (s : Spec (CommRingCat.of K) ⟶ N)
    (hs : R.strata.label ((s ≫ p) (IsLocalRing.closedPoint K)) = i) :
    ∃ s' : Spec (CommRingCat.of K) ⟶ pullback p (R.inclusion i),
      s' ≫ pullback.fst p (R.inclusion i) = s := by
  have := R.immersion i
  obtain ⟨w, hw⟩ := AlgebraicSpace.OrbitStratumActionRestriction.exists_lift_of_isImmersion
    (R.inclusion i) (s ≫ p) (by
      rintro _ ⟨z, rfl⟩
      rw [R.range_eq i]
      have : z = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
      subst this
      exact hs)
  exact ⟨pullback.lift s w hw.symm, pullback.lift_fst _ _ _⟩

end Pieces

section Points

/-- Every stratum contains the image of a rational point of `N`. -/
theorem representative {k : Type u} [Field k] [IsAlgClosed k] {N A : Scheme.{u}} {p : N ⟶ A}
    (a : A ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType a] [LocallyOfFiniteType p]
    (R : RadicialStratification p) (i : R.strata.Index) :
    ∃ s : Spec (CommRingCat.of k) ⟶ N, s ≫ p ≫ a = 𝟙 _ ∧
      R.strata.label ((s ≫ p) (IsLocalRing.closedPoint k)) = i := by
  have := R.integral i
  have := R.surjective i
  have : JacobsonSpace N := LocallyOfFiniteType.jacobsonSpace (p ≫ a)
  obtain ⟨w⟩ : Nonempty (R.piece i) := IsIntegral.nonempty
  obtain ⟨v, hv⟩ := (pullback.snd p (R.inclusion i)).surjective w
  have hne : (p ⁻¹' {z | R.strata.label z = i}).Nonempty := by
    refine ⟨pullback.fst p (R.inclusion i) v, ?_⟩
    show R.strata.label (p (pullback.fst p (R.inclusion i) v)) = i
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hv]
    have : R.inclusion i w ∈ Set.range (R.inclusion i) := ⟨w, rfl⟩
    rwa [R.range_eq i] at this
  have hlc : IsLocallyClosed (p ⁻¹' {z | R.strata.label z = i}) :=
    (R.strata.locallyClosed i).preimage p.continuous
  obtain ⟨n, hn, hcl⟩ := nonempty_inter_closedPoints hne hlc
  have hcl : IsClosed {n} := hcl
  refine ⟨pointOfClosedPoint (p ≫ a) n hcl, pointOfClosedPoint_comp _ _ _, ?_⟩
  exact (congrArg (fun z => R.strata.label (p z))
    (pointOfClosedPoint_apply (p ≫ a) n hcl (IsLocalRing.closedPoint k))).trans hn

end Points

section Constancy

variable {k : Type u} [Field k] {X A Y N : Scheme.{u}}
  {x : X ⟶ Spec (CommRingCat.of k)} {a : A ⟶ Spec (CommRingCat.of k)}
  {q : Y ⟶ pullback a x} {G : Type v} [Group G] {p : N ⟶ A}

/-- A geometric fixed point upstairs, after any base change, maps to one of the given cover. -/
theorem hasGeometricFixedPointIn_of_pullback (D : MarkedCoverFamily q G)
    (M : EquivariantNormalizationFamily D.parameterAction p) {T : Scheme.{u}} (t : T ⟶ N)
    (g : G) (h : HasGeometricFixedPointIn
      (pullbackAction M.family.proj M.action t g).asIso.hom.left Set.univ) :
    HasGeometricFixedPointIn (D.action g).asIso.hom.left Set.univ := by
  obtain ⟨Ω, _, _, c, hc, -⟩ := h
  refine ⟨Ω, inferInstance, inferInstance, c ≫ pullback.fst _ _ ≫ M.family.toFamily, ?_,
    Set.subset_univ _⟩
  have h₁ : (c ≫ pullback.fst M.family.proj t) ≫ (M.action g).asIso.hom.left =
      c ≫ pullback.fst _ _ := by
    rw [Category.assoc, ← pullbackAction_left_fst, ← Category.assoc, hc]
  have h₂ : (M.action g).asIso.hom.left ≫ M.family.toFamily =
      M.family.toFamily ≫ (D.action g).asIso.hom.left := M.equivariant g
  calc (c ≫ pullback.fst _ _ ≫ M.family.toFamily) ≫ (D.action g).asIso.hom.left
      = (c ≫ pullback.fst M.family.proj t) ≫ M.family.toFamily ≫
          (D.action g).asIso.hom.left := by simp only [Category.assoc]
    _ = (c ≫ pullback.fst M.family.proj t) ≫ (M.action g).asIso.hom.left ≫
          M.family.toFamily := by rw [h₂]
    _ = _ := by rw [← Category.assoc, h₁, Category.assoc]

/-- An integer invertible in `k` is invertible on every `k`-scheme. -/
theorem isUnit_natCast_of_field {T : Scheme.{u}} (f : T ⟶ Spec (CommRingCat.of k)) {n : ℕ}
    (hn : IsUnit (n : k)) : IsUnit (n : Γ(T, ⊤)) := by
  have := hn.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom
  simpa using this

/-- The marked pair is constant on the geometric points over each stratum. -/
theorem constant_pair (norm : NormalizationMonodromyStatement.{u, v})
    (D : MarkedCoverFamily q G) (R : RadicialStratification p)
    (M : EquivariantNormalizationFamily D.parameterAction p)
    (hred : ∀ {T W : Scheme.{u}} (f : W ⟶ Y) (g : W ⟶ T) (t : T ⟶ A),
      IsPullback f g (q ≫ pullback.fst a x) t → IsReducedCurveFamily g)
    (b : N ⟶ M.family.Z) (hb : D.IsLift M b) :
    ∃ F : R.strata.Index → Subgroup G × Subgroup G,
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ N),
        fiberMonodromyPair M.family.proj M.action b hb.1 s =
          F (R.strata.label ((s ≫ p) (IsLocalRing.closedPoint K))) := by
  have key : ∀ i : R.strata.Index, ∃ P : Subgroup G × Subgroup G,
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ N),
        R.strata.label ((s ≫ p) (IsLocalRing.closedPoint K)) = i →
        fiberMonodromyPair M.family.proj M.action b hb.1 s = P := by
    intro i
    let ι := pullback.fst p (R.inclusion i)
    let y := pullback.snd (q ≫ pullback.fst a x) p
    have hy : IsReducedCurveFamily y := hred _ _ _ (IsPullback.of_hasPullback _ _)
    have hyι : IsReducedCurveFamily (pullback.snd y ι) :=
      hred _ _ (ι ≫ p) ((IsPullback.of_hasPullback y ι).paste_horiz
        (IsPullback.of_hasPullback (q ≫ pullback.fst a x) p))
    obtain ⟨-, hbc, -⟩ := simultaneousNormalizationFibers.{u}
      N _ _ y M.family.ξ hy M.family.normalization
    have := connectedSpace_pullback_inclusion R i
    have hb1 : b ≫ M.family.proj = 𝟙 N := hb.1
    let ξ' : pullback M.family.proj ι ⟶ pullback y ι := normalizationBaseChange y M.family.ξ ι
    have heq : pullback.snd M.family.proj ι = ξ' ≫ pullback.snd y ι := by
      have h : normalizationBaseChange y M.family.ξ ι ≫ pullback.snd y ι =
          pullback.snd (M.family.ξ ≫ y) ι := by
        simp [normalizationBaseChange]
      exact h.symm
    have hb' : pullbackSection M.family.proj b hb1 ι ≫ ξ' ≫ pullback.snd y ι = 𝟙 _ := by
      have h := pullbackSection_snd M.family.proj b hb1 ι
      rwa [heq] at h
    have htame : ∀ g : G,
        HasGeometricFixedPointIn
          (transportAction heq (pullbackAction M.family.proj M.action ι) g).asIso.hom.left
          Set.univ →
        ∃ n : ℕ, 0 < n ∧ g ^ n = 1 ∧ IsUnit (n : Γ(pullback p (R.inclusion i), ⊤)) := by
      intro g hg
      rw [transportAction_left] at hg
      obtain ⟨n, hn0, hgn, hu⟩ := D.tame g (hasGeometricFixedPointIn_of_pullback D M ι g hg)
      exact ⟨n, hn0, hgn, isUnit_natCast_of_field (ι ≫ p ≫ a) hu⟩
    obtain ⟨U, I, W, -, hUIW⟩ := norm (pullback.snd y ι) ξ' hyι (hbc _ ι)
      (transportAction heq (pullbackAction M.family.proj M.action ι))
      (pullbackSection M.family.proj b hb1 ι) hb' htame
    refine ⟨(I, W), fun K _ _ s hs => ?_⟩
    obtain ⟨s', rfl⟩ := exists_lift_pullback_inclusion R i s hs
    rw [← fiberMonodromyPair_pullback M.family.proj M.action b hb1 ι s',
      ← fiberMonodromyPair_transport heq (pullbackAction M.family.proj M.action ι)
        (pullbackSection M.family.proj b hb1 ι) (pullbackSection_snd _ _ _ _) hb' s']
    exact (hUIW K s').2
  choose F hF using key
  exact ⟨F, fun K _ _ s => hF _ K s rfl⟩

end Constancy

end Langlands.AlgebraicGeometry.StratifiedMonodromy
