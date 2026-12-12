import Langlands.BaseChange.Unitary.SimilitudeTraceWeightsReduction
import Langlands.Representation.Category.ConstituentDichotomy
import Langlands.Representation.Category.SubquotientLengthTwo

/-! # Reduction of the spherical weight separation to the full Levi weights -/

noncomputable section

set_option autoImplicit false

open CategoryTheory

universe u

namespace Langlands

open scoped Classical in
/-- Linear independence of characters: if one sum of characters is the sum of two others,
then each character occurs in the first as often as in the other two together. -/
theorem card_filter_eq_add_of_sum_eq {G ι : Type*} [Monoid G] (ψ : ι → G →* ℂ)
    (A B C : Finset ι)
    (h : ∀ g, ∑ i ∈ A, ψ i g = ∑ i ∈ B, ψ i g + ∑ i ∈ C, ψ i g) (η : G →* ℂ) :
    (A.filter (fun i => ψ i = η)).card =
      (B.filter (fun i => ψ i = η)).card + (C.filter (fun i => ψ i = η)).card := by
  classical
  let s : Finset (G →* ℂ) := (A ∪ B ∪ C).image ψ
  have hfib (D : Finset ι) (hD : D ⊆ A ∪ B ∪ C) (g : G) :
      ∑ i ∈ D, ψ i g = ∑ η ∈ s, ((D.filter (fun i => ψ i = η)).card : ℂ) * η g := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := D) (t := s) (g := ψ)
      (fun x hx => Finset.mem_image_of_mem ψ (hD hx))]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
      Finset.sum_const, nsmul_eq_mul]
  let c : (G →* ℂ) → ℂ := fun η => ((A.filter (fun i => ψ i = η)).card : ℂ) -
    (B.filter (fun i => ψ i = η)).card - (C.filter (fun i => ψ i = η)).card
  have hzero : ∑ η ∈ s, c η • ((fun f : G →* ℂ => (f : G → ℂ)) η) = 0 := by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hg := h g
    rw [hfib A (fun x hx => by simp [hx]), hfib B (fun x hx => by simp [hx]),
      hfib C (fun x hx => by simp [hx])] at hg
    simp only [c, sub_mul, Finset.sum_sub_distrib]
    rw [hg]
    ring
  have hc := linearIndependent_iff'.mp (linearIndependent_monoidHom G ℂ) s c hzero
  by_cases hη : η ∈ s
  · have h1 := hc η hη
    have h2 : (((A.filter (fun i => ψ i = η)).card : ℕ) : ℂ) =
        (((B.filter (fun i => ψ i = η)).card +
          (C.filter (fun i => ψ i = η)).card : ℕ) : ℂ) := by
      push_cast
      simp only [c] at h1
      linear_combination h1
    exact_mod_cast h2
  · have h0 (D : Finset ι) (hD : D ⊆ A ∪ B ∪ C) : (D.filter (fun i => ψ i = η)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hψ
      exact hη (hψ ▸ Finset.mem_image_of_mem ψ (hD hx))
    rw [h0 A (fun x hx => by simp [hx]), h0 B (fun x hx => by simp [hx]),
      h0 C (fun x hx => by simp [hx])]

end Langlands

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

/-- In the negative chamber, every spherical constituent that is a subrepresentation of the
principal series has a Jacquet labelling containing the absolute-value stabilizer of the
inducing character. This is the multiplicity statement in the proof of Labesse's
Proposition 8. -/
def SphericalLabelsContainAbsoluteStabilizer {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (B : BorelData G) {T : TorusCoordinates B}
    (R : RootData T) : Prop :=
  ∀ χ : B.UnramifiedCharacter, R.IsAntidominant χ →
    ∀ V : SmoothRep.{0, u, u} ℂ G, B.IsSphericalConstituent χ V →
      V.IsSubrepresentation (B.principalSeries χ) →
      ∃ labels : Finset B.W, B.HasWeylWeights χ V labels ∧
        χ.absoluteStabilizer ⊆ (labels : Set B.W)

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] (B : BorelData G)

/-- The Jacquet functor of the Borel datum applied to an intertwiner. -/
abbrev jacquetMap {V W : SmoothRep.{0, u, u} ℂ G}
    (f : V.representation.IntertwiningMap W.representation) :
    (B.jacquet V).ρ.IntertwiningMap (B.jacquet W).ρ :=
  Jacquet.Localization.map B.borel.U B.trivialRadical.theta B.borel.M B.borel.normalizes
    B.trivialRadical.invariant f

omit [LocallyCompactSpace G] in
/-- Traces on Jacquet modules are additive along a short exact sequence. This uses the
exactness of the Jacquet functor. -/
theorem trace_jacquet_eq_add (hU : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    {V I Q : SmoothRep.{0, u, u} ℂ G} (f : V ⟶ I) (p : I ⟶ Q)
    (hf : Function.Injective (SmoothRep.hom f)) (hp : Function.Surjective (SmoothRep.hom p))
    (hex : LinearMap.range (SmoothRep.hom f).toLinearMap =
      LinearMap.ker (SmoothRep.hom p).toLinearMap)
    [FiniteDimensional ℂ (B.jacquet I)] (t : B.borel.M) :
    LinearMap.trace ℂ (B.jacquet I) ((B.jacquet I).ρ t) =
      LinearMap.trace ℂ (B.jacquet V) ((B.jacquet V).ρ t) +
        LinearMap.trace ℂ (B.jacquet Q) ((B.jacquet Q).ρ t) := by
  let jf := B.jacquetMap (SmoothRep.hom f)
  let jp := B.jacquetMap (SmoothRep.hom p)
  have hjf : Function.Injective jf :=
    Jacquet.Localization.map_injective_of_smooth B.borel.U hU B.trivialRadical.theta
      B.trivialRadical.locallyConstant B.borel.M B.borel.normalizes B.trivialRadical.invariant
      _ hf I.isSmooth
  have hjp : Function.Surjective jp :=
    Jacquet.Localization.map_surjective B.borel.U B.trivialRadical.theta B.borel.M
      B.borel.normalizes B.trivialRadical.invariant _ hp
  have hjex : LinearMap.range jf.toLinearMap = LinearMap.ker jp.toLinearMap :=
    Jacquet.Localization.map_range_eq_ker B.borel.U B.trivialRadical.theta B.borel.M
      B.borel.normalizes B.trivialRadical.invariant _ _ hp hex
  let W := LinearMap.range jf.toLinearMap
  let e : Module.End ℂ (B.jacquet I) := (B.jacquet I).ρ t
  have he : W ≤ W.comap e := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(B.jacquet V).ρ t x, Representation.IntertwiningMap.isIntertwining _ _ jf t x⟩
  rw [LocalFactor.BrauerKernel.trace_eq_trace_restrict_add_trace_mapQ W e he]
  congr 1
  · let φ : (B.jacquet V) ≃ₗ[ℂ] W := LinearEquiv.ofInjective jf.toLinearMap hjf
    rw [← LinearMap.trace_conj' ((B.jacquet V).ρ t) φ]
    congr 1
    ext x
    obtain ⟨y, rfl⟩ := φ.surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change e (jf y) = jf ((B.jacquet V).ρ t y)
    exact (Representation.IntertwiningMap.isIntertwining _ _ jf t y).symm
  · let ψ : ((B.jacquet I) ⧸ W) ≃ₗ[ℂ] (B.jacquet Q) :=
      (Submodule.quotEquivOfEq W _ hjex).trans
        (jp.toLinearMap.quotKerEquivOfSurjective hjp)
    have hψ (x : B.jacquet I) : ψ (Submodule.Quotient.mk x) = jp x := rfl
    rw [← LinearMap.trace_conj' (W.mapQ W e he) ψ]
    congr 1
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hjp y
    have hx : ψ.symm (jp x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq, hψ]
    rw [LinearEquiv.conj_apply_apply, hx, Submodule.mapQ_apply, hψ]
    exact Representation.IntertwiningMap.isIntertwining _ _ jp t x

/-- The Jacquet module of a representation with Weyl-labelled weights is finite-dimensional. -/
theorem finiteDimensional_jacquet_of_hasWeylWeights {χ : B.UnramifiedCharacter}
    {V : SmoothRep.{0, u, u} ℂ G} {S : Set B.W} (h : B.HasWeylWeights χ V S) :
    FiniteDimensional ℂ (B.jacquet V) := by
  obtain ⟨m, e, s, he⟩ := h
  exact (s.trace_eq_sum_character _ (fun i => (he i).some) 1).1

/-- Weyl-labelled weights of the full principal series force the relative Weyl group to be
finite. -/
theorem finite_W_of_jacquetStatement (hJac : B.JacquetStatement) (χ : B.UnramifiedCharacter) :
    Finite B.W := by
  obtain ⟨m, e, -, -⟩ := hJac χ
  have : Finite (Set.univ : Set B.W) := Finite.of_equiv (Fin m) e
  exact Finite.of_equiv _ (Equiv.Set.univ B.W)

/-- Labesse's separation of the spherical constituent, reduced to the Jacquet module of the
full principal series, the existence of the spherical subrepresentation, and the presence of
every label of the absolute-value stabilizer in the spherical Jacquet module.

Counting the characteristic weight `δ^{1/2} χ` along `V ⊆ I(χ) ↠ I(χ)/V` shows that the
quotient has no label fixing `χ`, and every irreducible subquotient other than `V` lies in
this quotient. -/
theorem sphericalWeightSeparation_of {T : TorusCoordinates B} (R : RootData T)
    (hJac : B.JacquetStatement)
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hsub : B.SphericalSubrepresentationStatement R)
    (hfull : B.SphericalLabelsContainAbsoluteStabilizer R) :
    SphericalWeightSeparation R := by
  classical
  intro χ hχ
  obtain ⟨-, V, hVsph, -, hVsub, -⟩ := hsub χ
  have hVsub := hVsub hχ
  obtain ⟨labels, hlab, hstab⟩ := hfull χ hχ V hVsph hVsub
  refine ⟨V, labels, hVsph, hVsub, hlab, hstab, ?_⟩
  intro V' hV'irr hV'sub hV'V
  have : Finite B.W := B.finite_W_of_jacquetStatement hJac χ
  let _ : Fintype B.W := Fintype.ofFinite _
  let I := B.principalSeries χ
  have hI : B.HasWeylWeights χ I ((Finset.univ : Finset B.W) : Set B.W) := by
    rw [Finset.coe_univ]
    exact hJac χ
  have : FiniteDimensional ℂ (B.jacquet I) := B.finiteDimensional_jacquet_of_hasWeylWeights hI
  let ψ : B.W → B.borel.M →* ℂ := fun w =>
    (Units.coeHom ℂ).comp (B.borel.halfModulus * χ.weylCharacter w)
  let η : B.borel.M →* ℂ := (Units.coeHom ℂ).comp (B.borel.halfModulus * χ.toMonoidHom)
  have hP : ∀ w, ψ w = η ↔ w ∈ χ.stabilizer := by
    intro w
    change _ ↔ χ.weylCharacter w = χ.toMonoidHom
    constructor
    · intro h
      ext t
      have ht := DFunLike.congr_fun h t
      simp only [ψ, η, MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.mul_apply,
        Units.val_mul] at ht
      exact mul_left_cancel₀ (Units.ne_zero _) ht
    · intro h
      simp only [ψ, η, h]
  obtain ⟨f, hf⟩ := hVsub
  let Sf : Subrepresentation I.representation := (SmoothRep.hom f).range
  let p := SmoothRep.mkQ I Sf
  have hex : LinearMap.range (SmoothRep.hom f).toLinearMap =
      LinearMap.ker (SmoothRep.hom p).toLinearMap := (Submodule.ker_mkQ _).symm
  obtain ⟨SQ, -, hSQ⟩ := B.hasWeylWeights_of_isSubquotient hU (hJac χ)
    (SmoothRep.IsQuotient.isSubquotient ⟨p, SmoothRep.mkQ_surjective I Sf⟩)
  let FQ := (Set.toFinite SQ).toFinset
  have hSQ' : B.HasWeylWeights χ (SmoothRep.quotient I Sf) (FQ : Set B.W) := by
    rw [Set.Finite.coe_toFinset]
    exact hSQ
  have hsum : ∀ t, ∑ w ∈ Finset.univ, ψ w t = ∑ w ∈ labels, ψ w t + ∑ w ∈ FQ, ψ w t := by
    intro t
    have h := B.trace_jacquet_eq_add hU f p hf (SmoothRep.mkQ_surjective I Sf) hex t
    rw [B.trace_jacquet_eq_sum hI t, B.trace_jacquet_eq_sum hlab t,
      B.trace_jacquet_eq_sum hSQ' t] at h
    exact h
  have hcount := Langlands.card_filter_eq_add_of_sum_eq ψ Finset.univ labels FQ hsum η
  have hle : (Finset.univ.filter (fun w => ψ w = η)).card ≤
      (labels.filter (fun w => ψ w = η)).card := by
    refine Finset.card_le_card fun w hw => ?_
    have hw' := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr
      ⟨hstab (χ.stabilizer_subset_absoluteStabilizer ((hP w).mp hw')), hw'⟩
  have hQ0 : ∀ w ∈ FQ, ψ w ≠ η := by
    have h0 : (FQ.filter (fun w => ψ w = η)).card = 0 := by omega
    intro w hw hwη
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 hw hwη
  rcases SmoothRep.irreducibleSubquotient_dichotomy hV'irr hV'sub Sf with h1 | h2
  · let j : V.representation.IntertwiningMap (SmoothRep.subrepresentation I Sf).representation :=
      { toLinearMap := (SmoothRep.hom f).toLinearMap.rangeRestrict
        isIntertwining' := fun g => by
          ext v
          exact Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom f) g v) }
    have hj : Function.Bijective j :=
      ⟨fun a b hab => hf (congrArg Subtype.val hab), fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩
    let eV : V ≅ SmoothRep.subrepresentation I Sf := SmoothRep.mkIso (j.ofBijective hj)
    obtain ⟨e⟩ := SmoothRep.nonempty_iso_of_isSubquotient_of_isIrreducible hVsph.1 hV'irr
      (h1.of_iso_right eV.symm)
    exact (hV'V.false e).elim
  · obtain ⟨S'', hS''sub, hS''⟩ := B.hasWeylWeights_of_isSubquotient hU hSQ h2
    let F'' := (Set.toFinite S'').toFinset
    have hF'' : B.HasWeylWeights χ V' (F'' : Set B.W) := by
      rw [Set.Finite.coe_toFinset]
      exact hS''
    refine ⟨F'', hF'', ?_⟩
    intro S hS w hw hwχ
    let FS := (Set.toFinite S).toFinset
    have hFS : B.HasWeylWeights χ V' (FS : Set B.W) := by
      rw [Set.Finite.coe_toFinset]
      exact hS
    have hsum' : ∀ t, ∑ w ∈ FS, ψ w t = ∑ w ∈ F'', ψ w t + ∑ w ∈ (∅ : Finset B.W), ψ w t := by
      intro t
      rw [Finset.sum_empty, add_zero]
      exact (B.trace_jacquet_eq_sum hFS t).symm.trans (B.trace_jacquet_eq_sum hF'' t)
    have hc := Langlands.card_filter_eq_add_of_sum_eq ψ FS F'' ∅ hsum' η
    have h0 : (F''.filter (fun w => ψ w = η)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      exact hQ0 x ((Set.Finite.mem_toFinset _).mpr
        (hS''sub ((Set.Finite.mem_toFinset _).mp hx)))
    have hpos : 0 < (FS.filter (fun w => ψ w = η)).card :=
      Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr hw, (hP w).mpr hwχ⟩⟩
    simp only [Finset.filter_empty, Finset.card_empty, add_zero] at hc
    omega

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
