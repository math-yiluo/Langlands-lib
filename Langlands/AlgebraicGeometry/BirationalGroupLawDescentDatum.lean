import Langlands.AlgebraicGeometry.BirationalGroupLawSolutionAgreement
import Langlands.AlgebraicGeometry.BirationalGroupLawSolutionUniquenessStatement

/-! # The descent datum on a solution obtained from the uniqueness of solutions -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

section Comparison

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The comparison `X ×_S B' ⟶ X ×_S B` induced by a morphism `r : B' ⟶ B` over `S`. -/
def pullbackCmp {B B' : Scheme.{u}} (t : B ⟶ S) (t' : B' ⟶ S) (r : B' ⟶ B) (hr : r ≫ t = t') :
    pullback f t' ⟶ pullback f t :=
  pullback.lift (pullback.fst f t') (pullback.snd f t' ≫ r)
    (by rw [Category.assoc, hr, pullback.condition])

/-- The comparison lies over `X`. -/
@[reassoc (attr := simp)]
theorem pullbackCmp_fst {B B' : Scheme.{u}} (t : B ⟶ S) (t' : B' ⟶ S) (r : B' ⟶ B)
    (hr : r ≫ t = t') : pullbackCmp f t t' r hr ≫ pullback.fst f t = pullback.fst f t' :=
  pullback.lift_fst _ _ _

/-- The comparison lies over `r`. -/
@[reassoc (attr := simp)]
theorem pullbackCmp_snd {B B' : Scheme.{u}} (t : B ⟶ S) (t' : B' ⟶ S) (r : B' ⟶ B)
    (hr : r ≫ t = t') : pullbackCmp f t t' r hr ≫ pullback.snd f t = pullback.snd f t' ≫ r :=
  pullback.lift_snd _ _ _

/-- `X ×_S B'` is the base change of `X ×_S B` along `r`. -/
theorem isPullback_pullbackCmp {B B' : Scheme.{u}} (t : B ⟶ S) (t' : B' ⟶ S) (r : B' ⟶ B)
    (hr : r ≫ t = t') :
    IsPullback (pullbackCmp f t t' r hr) (pullback.snd f t') (pullback.snd f t) r := by
  subst hr
  refine IsPullback.of_right ?_ (pullbackCmp_snd f t _ r rfl) (IsPullback.of_hasPullback f t)
  rw [pullbackCmp_fst]
  exact IsPullback.of_hasPullback f (r ≫ t)

/-- Comparisons compose. -/
theorem pullbackCmp_comp {B B' B'' : Scheme.{u}} (t : B ⟶ S) (t' : B' ⟶ S) (t'' : B'' ⟶ S)
    (r : B' ⟶ B) (hr : r ≫ t = t') (r' : B'' ⟶ B') (hr' : r' ≫ t' = t'') (r'' : B'' ⟶ B)
    (hr'' : r'' ≫ t = t'') (e : r' ≫ r = r'') :
    pullbackCmp f t' t'' r' hr' ≫ pullbackCmp f t t' r hr = pullbackCmp f t t'' r'' hr'' := by
  apply pullback.hom_ext
  · simp
  · simp [e]

end Comparison

namespace BirationalGroupLaw.Solution

variable {S X S' : Scheme.{u}} {f : X ⟶ S} {m : BirationalGroupLaw f}

/-- The domain of an iterated base change of a solution. -/
theorem baseChange_baseChange_domain {S₁ S₂ X₁ X₂ : Scheme.{u}} {g₁ : S₁ ⟶ S} {g₂ : S₂ ⟶ S₁}
    {f₁ : X₁ ⟶ S₁} {f₂ : X₂ ⟶ S₂} {a₁ : X₁ ⟶ X} {a₂ : X₂ ⟶ X₁}
    (h₁ : IsPullback a₁ f₁ f g₁) (h₂ : IsPullback a₂ f₂ f₁ g₂) (σ : m.Solution) :
    ((σ.baseChange h₁).baseChange h₂).domain = (a₂ ≫ a₁) ⁻¹ᵁ σ.domain := rfl

end BirationalGroupLaw.Solution

namespace DescentDatumConstruction

open GroupScheme.Descent

variable {S S' X : Scheme.{u}} {f : X ⟶ S} (p : S' ⟶ S) (m : BirationalGroupLaw f)

/-- The base `S` of a scheme over the double overlap of `p`. -/
abbrev t₂ : Overlap p ⟶ S := fst p ≫ p

/-- The base `S` of a scheme over the triple overlap of `p`. -/
abbrev t₃ : Triple p ⟶ S := p1 p ≫ p

/-- The second coordinate of the triple overlap lies over the same point of `S`. -/
theorem p2_comp : p2 p ≫ p = t₃ p := by
  change (p12 p ≫ snd p) ≫ p = (p12 p ≫ fst p) ≫ p
  rw [Category.assoc, Category.assoc, (pullback.condition (f := p) (g := p)).symm]

/-- The third coordinate of the triple overlap lies over the same point of `S`. -/
theorem p3_comp : p3 p ≫ p = t₃ p := by
  rw [← p2_comp, p3, ← p23_fst, Category.assoc, Category.assoc, pullback.condition]

/-- `X ×_S S'` as a base change of `X`. -/
abbrev h₀ : IsPullback (pullback.fst f p) (pullback.snd f p) f p := IsPullback.of_hasPullback f p

/-- The base-changed law over `S'`. -/
abbrev m' : BirationalGroupLaw (pullback.snd f p) := m.baseChange (h₀ p)

/-- The double overlap scheme, as a base change of `X ×_S S'` along the first projection. -/
abbrev H₁ := isPullback_pullbackCmp f p (t₂ p) (fst p) rfl

/-- The double overlap scheme, as a base change of `X ×_S S'` along the second projection. -/
abbrev H₂ := isPullback_pullbackCmp f p (t₂ p) (snd p) pullback.condition.symm

/-- The triple overlap scheme, as a base change of `X ×_S S'` along the first coordinate. -/
abbrev K₁ := isPullback_pullbackCmp f p (t₃ p) (p1 p) rfl

/-- The triple overlap scheme, as a base change of `X ×_S S'` along the second coordinate. -/
abbrev K₂ := isPullback_pullbackCmp f p (t₃ p) (p2 p) (p2_comp p)

/-- The triple overlap scheme, as a base change of `X ×_S S'` along the third coordinate. -/
abbrev K₃ := isPullback_pullbackCmp f p (t₃ p) (p3 p) (p3_comp p)

/-- `p12` lies over `S`. -/
theorem p12_comp : p12 p ≫ t₂ p = t₃ p := (Category.assoc _ _ _).symm

/-- `p23` lies over `S`. -/
theorem p23_comp : p23 p ≫ t₂ p = t₃ p := by
  rw [t₂, ← Category.assoc, p23_fst, p2_comp]

/-- `p13` lies over `S`. -/
theorem p13_comp : p13 p ≫ t₂ p = t₃ p := by
  rw [t₂, ← Category.assoc, p13_fst]

/-- The triple overlap scheme, as a base change of the double overlap scheme along `p12`. -/
abbrev L₁₂ := isPullback_pullbackCmp f (t₂ p) (t₃ p) (p12 p) (p12_comp p)

/-- The triple overlap scheme, as a base change of the double overlap scheme along `p23`. -/
abbrev L₂₃ := isPullback_pullbackCmp f (t₂ p) (t₃ p) (p23 p) (p23_comp p)

/-- The triple overlap scheme, as a base change of the double overlap scheme along `p13`. -/
abbrev L₁₃ := isPullback_pullbackCmp f (t₂ p) (t₃ p) (p13 p) (p13_comp p)

/-- Both comparisons from the double overlap scheme lie over the same map to `X`. -/
theorem cmp_snd_fst : pullbackCmp f p (t₂ p) (snd p) pullback.condition.symm ≫ pullback.fst f p =
    pullbackCmp f p (t₂ p) (fst p) rfl ≫ pullback.fst f p := by
  simp

/-- The comparisons along the first and third coordinates lie over the same map to `X`. -/
theorem cmp_p3_fst : pullbackCmp f p (t₃ p) (p3 p) (p3_comp p) ≫ pullback.fst f p =
    pullbackCmp f p (t₃ p) (p1 p) rfl ≫ pullback.fst f p := by
  simp

variable {m} {X₀ : X.Opens}

/-- The preimage of the domain of `σ` under a map over `X` is the preimage of `X₀`. -/
theorem domain_eq_of_cmp (σ : (m' p m).Solution) (hσ : σ.domain = pullback.fst f p ⁻¹ᵁ X₀)
    {B : Scheme.{u}} {t : B ⟶ S} (c : pullback f t ⟶ pullback f p)
    (hc : c ≫ pullback.fst f p = pullback.fst f t) :
    c ⁻¹ᵁ σ.domain = pullback.fst f t ⁻¹ᵁ X₀ := by
  rw [hσ, ← Scheme.Hom.comp_preimage, hc]

/-- The two-step version of `domain_eq_of_cmp`. -/
theorem domain_eq_of_cmp₂ (σ : (m' p m).Solution) (hσ : σ.domain = pullback.fst f p ⁻¹ᵁ X₀)
    {B B' : Scheme.{u}} {t : B ⟶ S} {t' : B' ⟶ S} (c' : pullback f t' ⟶ pullback f t)
    (c : pullback f t ⟶ pullback f p) (hc : c ≫ pullback.fst f p = pullback.fst f t)
    (hc' : c' ≫ pullback.fst f t = pullback.fst f t') :
    c' ⁻¹ᵁ (c ⁻¹ᵁ σ.domain) = pullback.fst f t' ⁻¹ᵁ X₀ := by
  rw [domain_eq_of_cmp p σ hσ c hc, ← Scheme.Hom.comp_preimage, hc']

/-- The base change of `σ` along the second projection, as a solution of the law obtained by
base change along the first projection. -/
def σ₂ (σ : (m' p m).Solution) : ((m' p m).baseChange (H₁ p)).Solution :=
  (σ.baseChange (H₂ p)).transfer
    (BirationalGroupLaw.baseChangeDomain_baseChange_eq m (h₀ p) (H₂ p) (H₁ p) (cmp_snd_fst p)).le
    (BirationalGroupLaw.baseChangeMul_baseChange_eq m (h₀ p) (H₂ p) (H₁ p) (cmp_snd_fst p))

/-- The base change of `σ` along the third projection of the triple overlap, as a solution of the
law obtained by base change along the first projection. -/
def τ₃ (σ : (m' p m).Solution) : ((m' p m).baseChange (K₁ p)).Solution :=
  (σ.baseChange (K₃ p)).transfer
    (BirationalGroupLaw.baseChangeDomain_baseChange_eq m (h₀ p) (K₃ p) (K₁ p) (cmp_p3_fst p)).le
    (BirationalGroupLaw.baseChangeMul_baseChange_eq m (h₀ p) (K₃ p) (K₁ p) (cmp_p3_fst p))

variable (hU : BirationalGroupLawSolutionUniquenessStatement.{u})
  (hsm : Smooth f) (hse : IsSeparated f) (hlft : LocallyOfFiniteType f) (hqc : QuasiCompact f)
  (hsu : Surjective f)

include hU hsm hse hlft hqc hsu in
/-- Uniqueness of solutions over the double overlap. -/
theorem overlap_existsUnique (σ : (m' p m).Solution) :
    ∃! e : (σ.baseChange (H₁ p)).group ≅ (σ₂ p σ).group,
      ∀ (T : Scheme.{u}) (x : T ⟶ (σ.baseChange (H₁ p)).domain.toScheme)
        (y : T ⟶ (σ₂ p σ).domain.toScheme),
        x ≫ (σ.baseChange (H₁ p)).domain.ι = y ≫ (σ₂ p σ).domain.ι →
          x ≫ (σ.baseChange (H₁ p)).embedding ≫ e.hom.hom.hom.left = y ≫ (σ₂ p σ).embedding :=
  hU (Overlap p) _ (pullback.snd f (t₂ p)) inferInstance inferInstance inferInstance
    inferInstance inferInstance _ (σ.baseChange (H₁ p)) (σ₂ p σ)

include hU hsm hse hlft hqc hsu in
/-- Uniqueness of solutions over the triple overlap. -/
theorem triple_existsUnique (σ : (m' p m).Solution) :
    ∃! e : (σ.baseChange (K₁ p)).group ≅ (τ₃ p σ).group,
      ∀ (T : Scheme.{u}) (x : T ⟶ (σ.baseChange (K₁ p)).domain.toScheme)
        (y : T ⟶ (τ₃ p σ).domain.toScheme),
        x ≫ (σ.baseChange (K₁ p)).domain.ι = y ≫ (τ₃ p σ).domain.ι →
          x ≫ (σ.baseChange (K₁ p)).embedding ≫ e.hom.hom.hom.left = y ≫ (τ₃ p σ).embedding :=
  hU (Triple p) _ (pullback.snd f (t₃ p)) inferInstance inferInstance inferInstance
    inferInstance inferInstance _ (σ.baseChange (K₁ p)) (τ₃ p σ)

/-- The overlap isomorphism: the unique isomorphism between the two base changes of the group of
`σ` to the double overlap which agrees with their embeddings. -/
def overlapIso (σ : (m' p m).Solution) : OverlapIso p σ.group :=
  (overlap_existsUnique p hU hsm hse hlft hqc hsu σ).exists.choose

/-- The overlap isomorphism agrees with the embeddings. -/
theorem overlapIso_agrees (σ : (m' p m).Solution) :
    (σ.baseChange (H₁ p)).Agrees (σ.baseChange (H₂ p))
      (overlapIso p hU hsm hse hlft hqc hsu σ) :=
  (overlap_existsUnique p hU hsm hse hlft hqc hsu σ).exists.choose_spec

section Cocycle

variable (σ : (m' p m).Solution) (hσ : σ.domain = pullback.fst f p ⁻¹ᵁ X₀)

include hσ in
/-- The domains of all base changes of `σ` to the triple overlap are the preimage of `X₀`. -/
theorem domK (c : pullback f (t₃ p) ⟶ pullback f p)
    (hc : c ≫ pullback.fst f p = pullback.fst f (t₃ p)) :
    c ⁻¹ᵁ σ.domain = pullback.fst f (t₃ p) ⁻¹ᵁ X₀ :=
  domain_eq_of_cmp p σ hσ c hc

include hσ in
/-- The domains of the iterated base changes of `σ` to the triple overlap are the preimage of
`X₀`. -/
theorem domHL (c' : pullback f (t₃ p) ⟶ pullback f (t₂ p)) (c : pullback f (t₂ p) ⟶ pullback f p)
    (hc : c ≫ pullback.fst f p = pullback.fst f (t₂ p))
    (hc' : c' ≫ pullback.fst f (t₂ p) = pullback.fst f (t₃ p)) :
    c' ⁻¹ᵁ (c ⁻¹ᵁ σ.domain) = pullback.fst f (t₃ p) ⁻¹ᵁ X₀ :=
  domain_eq_of_cmp₂ p σ hσ c' c hc hc'

include hσ in
/-- The pullback of the overlap isomorphism along `p12` agrees with the embeddings. -/
theorem agrees12 :
    (σ.baseChange (K₁ p)).Agrees (σ.baseChange (K₂ p))
      (iso12 (overlapIso p hU hsm hse hlft hqc hsu σ)) := by
  have A := BirationalGroupLaw.Solution.agrees_pullbackComparison (rfl : p12 p ≫ fst p = p1 p)
    (H₁ p) (L₁₂ p) (K₁ p)
    (pullbackCmp_comp f p (t₂ p) (t₃ p) (fst p) rfl (p12 p) (p12_comp p) (p1 p) rfl rfl) σ
  have B := (overlapIso_agrees p hU hsm hse hlft hqc hsu σ).baseChange (L₁₂ p)
  have C := BirationalGroupLaw.Solution.agrees_pullbackComparison (rfl : p12 p ≫ snd p = p2 p)
    (H₂ p) (L₁₂ p) (K₂ p)
    (pullbackCmp_comp f p (t₂ p) (t₃ p) (snd p) pullback.condition.symm (p12 p) (p12_comp p)
      (p2 p) (p2_comp p) rfl) σ
  refine A.symm.trans (B.trans C ?_) ?_
  · exact (domHL p σ hσ _ _ (by simp) (by simp)).trans_le
      (domHL p σ hσ _ _ (by simp) (by simp)).symm.le
  · exact (domK p σ hσ _ (by simp)).trans_le (domHL p σ hσ _ _ (by simp) (by simp)).symm.le

include hσ in
/-- The pullback of the overlap isomorphism along `p23` agrees with the embeddings. -/
theorem agrees23 :
    (σ.baseChange (K₂ p)).Agrees (σ.baseChange (K₃ p))
      (iso23 (overlapIso p hU hsm hse hlft hqc hsu σ)) := by
  have A := BirationalGroupLaw.Solution.agrees_pullbackComparison (p23_fst p)
    (H₁ p) (L₂₃ p) (K₂ p)
    (pullbackCmp_comp f p (t₂ p) (t₃ p) (fst p) rfl (p23 p) (p23_comp p) (p2 p) (p2_comp p)
      (p23_fst p)) σ
  have B := (overlapIso_agrees p hU hsm hse hlft hqc hsu σ).baseChange (L₂₃ p)
  have C := BirationalGroupLaw.Solution.agrees_pullbackComparison (rfl : p23 p ≫ snd p = p3 p)
    (H₂ p) (L₂₃ p) (K₃ p)
    (pullbackCmp_comp f p (t₂ p) (t₃ p) (snd p) pullback.condition.symm (p23 p) (p23_comp p)
      (p3 p) (p3_comp p) rfl) σ
  refine A.symm.trans (B.trans C ?_) ?_
  · exact (domHL p σ hσ _ _ (by simp) (by simp)).trans_le
      (domHL p σ hσ _ _ (by simp) (by simp)).symm.le
  · exact (domK p σ hσ _ (by simp)).trans_le (domHL p σ hσ _ _ (by simp) (by simp)).symm.le

include hσ in
/-- The pullback of the overlap isomorphism along `p13` agrees with the embeddings. -/
theorem agrees13 :
    (σ.baseChange (K₁ p)).Agrees (σ.baseChange (K₃ p))
      (iso13 (overlapIso p hU hsm hse hlft hqc hsu σ)) := by
  have A := BirationalGroupLaw.Solution.agrees_pullbackComparison (p13_fst p)
    (H₁ p) (L₁₃ p) (K₁ p)
    (pullbackCmp_comp f p (t₂ p) (t₃ p) (fst p) rfl (p13 p) (p13_comp p) (p1 p) rfl
      (p13_fst p)) σ
  have B := (overlapIso_agrees p hU hsm hse hlft hqc hsu σ).baseChange (L₁₃ p)
  have C := BirationalGroupLaw.Solution.agrees_pullbackComparison (p13_snd p)
    (H₂ p) (L₁₃ p) (K₃ p)
    (pullbackCmp_comp f p (t₂ p) (t₃ p) (snd p) pullback.condition.symm (p13 p) (p13_comp p)
      (p3 p) (p3_comp p) (p13_snd p)) σ
  refine A.symm.trans (B.trans C ?_) ?_
  · exact (domHL p σ hσ _ _ (by simp) (by simp)).trans_le
      (domHL p σ hσ _ _ (by simp) (by simp)).symm.le
  · exact (domK p σ hσ _ (by simp)).trans_le (domHL p σ hσ _ _ (by simp) (by simp)).symm.le

include hσ in
/-- The overlap isomorphism satisfies the cocycle condition, by uniqueness of solutions over the
triple overlap. -/
theorem cocycle : Cocycle (overlapIso p hU hsm hse hlft hqc hsu σ) := by
  have Q := (agrees12 p hU hsm hse hlft hqc hsu σ hσ).trans
    (agrees23 p hU hsm hse hlft hqc hsu σ hσ)
    ((domK p σ hσ _ (by simp)).trans_le (domK p σ hσ _ (by simp)).symm.le)
  have Q13 := agrees13 p hU hsm hse hlft hqc hsu σ hσ
  have := (triple_existsUnique p hU hsm hse hlft hqc hsu σ).unique Q Q13
  exact congrArg Iso.hom this

end Cocycle

/-- The descent datum on the group of `σ` along `p`. -/
def descentDatum (σ : (m' p m).Solution) (hσ : σ.domain = pullback.fst f p ⁻¹ᵁ X₀) :
    Datum p σ.group where
  overlap := overlapIso p hU hsm hse hlft hqc hsu σ
  cocycle := cocycle p hU hsm hse hlft hqc hsu σ hσ

end DescentDatumConstruction

end Langlands.AlgebraicGeometry
