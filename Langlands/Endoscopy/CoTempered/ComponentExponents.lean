import Langlands.Endoscopy.CoTempered.ComponentChart

/-! # Exponent comparisons for a connected cut of arbitrary standard type -/

noncomputable section
set_option maxHeartbeats 1500000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.CoTempered

section Scalar
open GroupScheme Plancherel Aubert.General Aubert.General.RepresentedParabolic

universe u v w

variable {F E G : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [tE : TopologicalSpace E] [Algebra F E]
  [Group G] [TopologicalSpace G] {P : Subgroup G}
  {L : ClassicalLevi E P} {D : RationalRealization F G}

local instance : T2Space F := BruhatTits.localField_t2Space F

set_option maxHeartbeats 1200000 in
/-- A scalar action on the contracting cocharacter with modulus `|x|_F ^ b` on
an element of valuation one determines the value `b` of a genuine Jacquet exponent.
For a tempered representation this value is nonnegative. -/
theorem ClassicalLevi.CutData.exists_exponent_of_scalar (R : L.CutData D)
    {π : SmoothRep.{0,u,v} ℂ G} (hπ : IsNormalizedExponentTempered D.chart.reductive (D.rep π))
    {W : Type w} [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (σ : Representation ℂ (pointImage (R.l ≫ R.p)) W)
    (S : Subrepresentation ((jacquetFunctor R.p R.l R.r R.hp R.hr R.hl R.hmul).obj
      (D.rep π)).representation)
    (f : S.toRepresentation.IntertwiningMap σ) (hf : Function.Surjective f)
    (x : Fˣ) (hx : (fieldOrderUnits F x).toAdd = 1) (b : ℝ) (z : ℂ)
    (hz : ‖z‖ = LocalField.residueNormalizedAbsoluteValue F x ^ b)
    (hact : ∀ w, σ (splitComponentPointsMap (R.l ≫ R.p) R.a
      (CocharacterUniformizer.cocharacterPoints F R.A R.c x)) w = z • w) :
    ∃ χ : rationalPoints R.A.toGrp →* ℂˣ,
      IsNormalizedJacquetExponent R.p R.l R.r R.hp R.hl R.hr R.hmul R.ha (D.rep π) χ ∧
      ParabolicRootPresentation.cocharacterEvaluation R.c
        (SplitTorus.normalizedRealPart R.ha.isCentralSplitTorus.1.1 χ) = b ∧ 0 ≤ b := by
  have := D.chart.reductive.smooth
  obtain ⟨χ, he, _, hcone, hscalar⟩ := temperedSubquotientScalar F D.chart.G D.chart.reductive
    R.Q R.M R.U R.A R.p R.l R.r R.a R.hp R.hl R.hr R.hmul R.ha (D.rep π) hπ W σ S f hf
  refine ⟨χ, he, ?_⟩
  let hA := R.ha.isCentralSplitTorus.1.1
  let t := CocharacterUniformizer.cocharacterPoints F R.A R.c x
  have heval : ParabolicRootPresentation.cocharacterEvaluation R.c
      (SplitTorus.normalizedRealPart hA χ) = b := by
    have := R.ha.isAffine
    have hnorm : ‖(χ t : ℂ)‖ = LocalField.residueNormalizedAbsoluteValue F x ^ b := by
      rw [hscalar t z hact, hz]
    have hx' := fieldNormUnits_rpow F x
    rw [hx, Int.cast_one, fieldNormUnits_val] at hx'
    have hq : 1 < (LocalField.residueCardinality F : ℝ) := by
      exact_mod_cast LocalField.residueCardinality_gt_one F
    have hq0 : 0 < (LocalField.residueCardinality F : ℝ) := zero_lt_one.trans hq
    rw [SplitTorus.norm_eq_rpow_normalizedRealPart hA χ he.1 t,
      SplitTorus.valuation_cocharacterPoints_of_order_one hA x hx R.c,
      ← hx', ← Real.rpow_mul hq0.le, neg_one_mul, Real.rpow_right_inj hq0 hq.ne',
      neg_inj] at hnorm
    exact hnorm
  refine ⟨heval, ?_⟩
  obtain ⟨pres⟩ := hπ.nonempty_presentation R.p R.l R.a R.hp R.hl R.ha
  rw [← heval]
  exact RootCombination.linearMap_nonneg_of_mem_nonneg pres.finite_restrictedRoots
    (ParabolicRootPresentation.cocharacterEvaluation R.c)
    (fun _ hβ => (pres.cocharacterEvaluation_pos_of_mem_restrictedRoots
      R.hr R.c R.orientation hβ).le) (hcone pres)

variable [FiniteDimensional F E] [IsModuleTopology F E]
  [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

set_option maxHeartbeats 1200000 in
/-- The scalar direction of a twisted constituent evaluates a normalized Jacquet
exponent at `[E:F] k s`. Here `k` is the size of the general linear block. -/
theorem ClassicalLevi.CutData.exists_exponent_of_occursTwist (R : L.CutData D)
    {T : LocalFieldData E} (hT : T.topology = tE)
    {π : SmoothRep.{0,u,v} ℂ G} (hπ : IsNormalizedExponentTempered D.chart.reductive (D.rep π))
    {s : ℝ} (ho : L.OccursTwist T π (fun _ => True) s) :
    ∃ χ : rationalPoints R.A.toGrp →* ℂˣ,
      IsNormalizedJacquetExponent R.p R.l R.r R.hp R.hl R.hr R.hmul R.ha (D.rep π) χ ∧
      ParabolicRootPresentation.cocharacterEvaluation R.c
        (SplitTorus.normalizedRealPart R.ha.isCentralSplitTorus.1.1 χ) =
        (Module.finrank F E : ℝ) * L.k * s ∧ 0 ≤ s := by
  obtain ⟨ρ, ρ₀, τ, hi, hsc, hu, _, htw, hocc⟩ := ho
  obtain ⟨hirr, S, f, hf⟩ := (R.occurs_point_iff π ρ τ).mp hocc
  let σ : Representation ℂ (pointImage (R.l ≫ R.p)) _ :=
    (L.tensorAction ρ τ).comp R.pointEquiv.toMonoidHom
  have : σ.IsIrreducible := hirr
  have : Nontrivial (↑ρ.obj ⊗[ℂ] ↑τ.obj) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (pointImage (R.l ≫ R.p))) σ.asModule
  obtain ⟨x, hx⟩ := fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  obtain ⟨z, hact, hz⟩ := detTwistScalar L T hT ρ ρ₀ τ s hi hsc hu htw x _ (R.scalar x)
  obtain ⟨χ, he, hval, hnonneg⟩ := R.exists_exponent_of_scalar hπ σ S f hf x
    (congrArg Multiplicative.toAdd hx) _ z hz hact
  exact ⟨χ, he, hval, nonneg_of_mul_nonneg_right hnonneg
    (mul_pos (by exact_mod_cast (Module.finrank_pos (R := F) (M := E)))
      (by exact_mod_cast L.pos))⟩

end Scalar

open GroupScheme Aubert.General Aubert.General.RationalPointFamily WeylBranchPieces GeneralLinear
open scoped Classical
open AubertLevi

namespace ClassicalLevi.CutData
section Opposition
variable {F E G : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [TopologicalSpace E] [Algebra F E]
  [Group G] [TopologicalSpace G] {P Q : Subgroup G} {L : ClassicalLevi E P}
  {L' : ClassicalLevi E Q} {D : RationalRealization F G}

/-- Standard product coordinates, allowing a change along equalities of the
simple-root subset and the size of the GL factor. -/
def blocks (R : L.CutData D) {J : Finset D.chart.Roots} (hJ : R.J = J)
    {n : ℕ} (hn : L.k = n) : stdLevi D J ≃ₜ* GeneralLinear n E × L.H := by
  subst J n
  exact R.standardEquiv.trans L.equiv

/-- Opposition at two cuts. The first coordinate transforms by inverse transpose
up to inner conjugation. Only the target needs the inner block condition. -/
def Opposed (A : L.CutData D) (B : L'.CutData D) : Prop :=
  ∃ (w : normalizer D) (hw : IsLongest D A.J w) (hJ : B.J = opposite D A.J) (hk : L'.k = L.k),
    let e := B.blocks hJ hk
    StandardBlocks (D := D) (opposite D A.J) e ∧
      ∃ b : GeneralLinear L.k E, ∀ g : GeneralLinear L.k E,
        (transport D A.J w hw).symm (first e g) = first (A.blocks rfl rfl)
          (b * dualAction L.k (RingEquiv.refl E) continuous_id continuous_id g * b⁻¹)

end Opposition

variable {F E G : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] (T : LocalFieldData E)
  [Group G] [TopologicalSpace G] (D : RationalRealization F G)
variable [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [Algebra F E]

/-- Read an observed tensor constituent in the product coordinates of the
standard Levi. -/
private theorem standard_product [TopologicalSpace E] {P : Subgroup G} {L : ClassicalLevi E P}
    (A : L.CutData D) (π : SmoothRep.{0,u,max (u+1) v} ℂ G)
    (ρ : SmoothRep.{0,u,max (u+1) v} ℂ (GeneralLinear L.k E))
    (σ : SmoothRep.{0,u,max (u+1) v} ℂ L.H) (ho : L.Occurs π ρ σ) :
    (productAction (blocks A rfl rfl) ρ σ).IsIrreducible ∧
    IsSubquotient (jac D A.J π).representation (productAction (blocks A rfl rfl) ρ σ) :=
  (A.occurs_standard_iff π ρ σ).mp ho

/-- Return from the associated standard coordinates to the actual
parabolic, transporting both the simple-root index and the GL size. -/
private theorem realize_twist {P : Subgroup G} (π : SmoothRep.{0,u,max (u+1) v} ℂ G) (s : ℝ) :
    letI := T.topology
    ∀ {L : ClassicalLevi E P} (B : L.CutData D) {J : Finset D.chart.Roots} (hJ : B.J = J)
      {n : ℕ} (hn : L.k = n) (τ τ₀ : SmoothRep.{0,u,max (u+1) v} ℂ (GeneralLinear n E))
      (σ : SmoothRep.{0,u,max (u+1) v} ℂ L.H),
      τ₀.IsIrreducible → IsSupercuspidal τ₀.representation → IsUnitarizable τ₀.representation →
      IsDetTwist T τ.representation τ₀.representation s →
      (productAction (blocks B hJ hn) τ σ).IsIrreducible →
      IsSubquotient (jac D J π).representation (productAction (blocks B hJ hn) τ σ) →
      L.OccursTwist T π (fun _ => True) s := by
  let := T.topology
  intro L B J hJ n hn
  subst J n
  intro τ τ₀ σ hi hc hu ht hy hs
  exact ⟨τ, τ₀, σ, hi, hc, hu, trivial, ht, (B.occurs_standard_iff π τ σ).mpr ⟨hy, hs⟩⟩

/-- A connected Aubert pair reflects the exponent at any pair of opposed cuts. -/
theorem reflect {P Q : Subgroup G} (π π' : SmoothRep.{0,u,max (u+1) v} ℂ G)
    (hdual : D.IsAubertDual π π') (s : ℝ) :
    letI := T.topology
    ∀ {L : ClassicalLevi E P} {L' : ClassicalLevi E Q} (A : L.CutData D) (B : L'.CutData D),
      A.Opposed B → L.OccursTwist T π (fun _ => True) s → L'.OccursTwist T π' (fun _ => True) (-s) := by
  let := T.topology
  intro L L' A B hop hs
  obtain ⟨ρ, ρ₀, σ, hi, hsc, hu, _, ht, ho⟩ := hs
  have hn := L.pos
  obtain ⟨w, hw, hJ, hk, hb, b, hf⟩ := hop
  let e := blocks B hJ hk
  let e₀ := blocks A rfl rfl
  let t := transport D A.J w hw
  let a := dualAction L.k (RingEquiv.refl E) continuous_id continuous_id
  obtain ⟨_, _, hτ, hcus, hτ₀, hcus₀, hunit, htwist, _⟩ :=
    glReflection.{u,max (u+1) v} T hn (RingEquiv.refl E) continuous_id continuous_id ρ ρ₀ s hi hsc hu ht
  have hY := standard_product D A π ρ σ ho
  let Y := SmoothRep.of (productAction e₀ ρ σ) (smooth_subquotient _ _ hY.2)
  have hy : SmoothRep.IsSubquotient Y (jac D A.J π) :=
    SmoothRep.isSubquotient_iff_representation.mpr hY.2
  obtain ⟨hA, hB, z, he⟩ := jacquet_class D A.J w hw π π' hdual
  obtain ⟨X, hX, hXa, hXs, I, had, hZ⟩ :=
    levi_detect_term D (opposite D A.J) t
      (jac D A.J π) Y
      (jac D (opposite D A.J) π') hA hB z he hY.1 hy
  let Z := (innerTerm.{u,v} D (opposite D A.J) I).obj X
  have hfirst := transported_first t e₀ ρ σ hY.1 a b (first e) hf Z
    (smooth_subquotient _ _ hY.2) hZ
  have recover := recover_product T D
    (opposite D A.J) hn (blocks B hJ hk) hb
  have factor := recover
    (jac D (opposite D A.J) π')
    X hX hXa hXs I had
  have reflect := factor (SmoothRep.pullback a ρ) hτ hcus
  obtain ⟨σ', hσ', hs'⟩ := reflect hfirst
  exact realize_twist T D π' (-s) B hJ hk (SmoothRep.pullback a ρ)
    (SmoothRep.pullback a ρ₀) σ' hτ₀ hcus₀ hunit htwist hσ' hs'

end ClassicalLevi.CutData
end Langlands.Endoscopy.CoTempered
