import Langlands.Endoscopy.GeometricTransfer.SemisimpleSupport
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof

/-! # Changes of auxiliary data on supported distributions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.GeometricTransfer

open SimultaneousTransfer Weighted.OrbitalGerm Langlands.GroupScheme
open scoped SimultaneousTransfer.PointInstances

universe u
variable {F : Type u} [Field F]

theorem unipotentPoint.map {H K : GroupScheme (Spec (CommRingCat.of F))}
    {v : rationalPoints H} (hv : unipotentPoint v) (f : H ⟶ K) :
    unipotentPoint (rationalPoints.map f v) := by
  intro n ρ
  have h := hv n (ρ.restrict f)
  rw [MatrixRepresentation.rationalMatrix_restrict] at h
  exact h

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Y V : StableSpace F}

/-- An auxiliary transition with its multiplier and aligned downstairs identification. -/
structure AuxiliaryChange (Y V : StableSpace F) where
  c : Transition Y.S V.S
  i : ChartIso Y.θ V.θ
  aligned : c.Aligned i

namespace AuxiliaryChange
variable (A : AuxiliaryChange Y V)

theorem conj (g x : rationalPoints Y.H) :
    A.c.base ((rationalTwist Y.θ).conj g x) =
      (rationalTwist V.θ).conj (A.i.points g) (A.c.base x) := by
  rw [A.aligned.base_eq, A.aligned.base_eq]
  exact A.i.map_conj g x

theorem left (v s : rationalPoints Y.H) :
    A.c.base ((rationalTwist Y.θ).left v s) =
      (rationalTwist V.θ).left (A.i.points v) (A.c.base s) := by
  rw [A.aligned.base_eq, A.aligned.base_eq]
  change rationalPoints.map A.i.group.hom (v * s) * A.i.offset =
    rationalPoints.map A.i.group.hom v * (rationalPoints.map A.i.group.hom s * A.i.offset)
  rw [map_mul, mul_assoc]

theorem finite_preimage {O : Set (rationalPoints V.H)}
    (ho : FiniteOrbits (rationalTwist V.θ) O) :
    FiniteOrbits (rationalTwist Y.θ) (A.c.base ⁻¹' O) := by
  obtain ⟨R, hr, hc⟩ := ho
  refine ⟨_, hr.image A.c.base.symm, fun y hy => ?_⟩
  obtain ⟨r, h, g, _, hg⟩ := hc _ hy
  refine ⟨_, ⟨r, h, rfl⟩, A.i.points.symm g, Subgroup.mem_top _, A.c.base.injective ?_⟩
  rw [A.conj, A.i.points.apply_symm_apply, A.c.base.apply_symm_apply, hg]

theorem finite_image {O : Set (rationalPoints Y.H)}
    (ho : FiniteOrbits (rationalTwist Y.θ) O) :
    FiniteOrbits (rationalTwist V.θ) (A.c.base.symm ⁻¹' O) := by
  obtain ⟨R, hr, hc⟩ := ho
  refine ⟨_, hr.image A.c.base, fun y hy => ?_⟩
  obtain ⟨r, h, g, _, hg⟩ := hc _ hy
  refine ⟨_, ⟨r, h, rfl⟩, A.i.points g, Subgroup.mem_top _, ?_⟩
  rw [← A.conj, hg, A.c.base.apply_symm_apply]

theorem over_preimage {O : Set (rationalPoints Y.H)} {N : Set (rationalPoints V.H)}
    (hO : ∀ s ∈ O, TwistedSemisimple Y.θ s) (hN : ∀ s ∈ N, TwistedSemisimple V.θ s)
    (he : A.c.base ⁻¹' N = O) :
    A.c.base ⁻¹' overSemisimple V.θ N = overSemisimple Y.θ O := by
  have central (v s : rationalPoints Y.H) :
      A.i.points v ∈ (rationalTwist V.θ).centralizer (A.c.base s) ↔
        v ∈ (rationalTwist Y.θ).centralizer s := by
    change (rationalTwist V.θ).conj _ _ = _ ↔ (rationalTwist Y.θ).conj _ _ = _
    rw [← A.conj, A.c.base.injective.eq_iff]
  ext x
  rw [mem_preimage]
  constructor
  · rintro ⟨s, hs, _, v, hv, hu, heq⟩
    obtain ⟨a, rfl⟩ := A.c.base.surjective s
    obtain ⟨b, rfl⟩ := A.i.points.surjective v
    have ha : a ∈ O := he ▸ (show a ∈ A.c.base ⁻¹' N from hs)
    have hb : unipotentPoint b := by
      have h := hu.map A.i.group.inv
      change unipotentPoint (rationalPoints.map A.i.group.inv
        (rationalPoints.map A.i.group.hom b)) at h
      rwa [map_inv_map_hom] at h
    exact ⟨a, ha, hO _ ha, b, (central b a).mp hv, hb,
      A.c.base.injective ((A.left b a).trans heq)⟩
  · rintro ⟨s, hs, _, v, hv, hu, rfl⟩
    have ha : A.c.base s ∈ N := (show s ∈ A.c.base ⁻¹' N by rwa [he])
    exact ⟨_, ha, hN _ ha, A.i.points v, (central v s).mpr hv, hu.map A.i.group.hom,
      (A.left v s).symm⟩

variable [CharZero F] (laws : DescentLaws.{u})

include laws in
private theorem descent :
    ∃! b : Y.tests.Q ≃ₗ[ℂ] V.tests.Q,
      (∀ f, b (Y.tests.classOf f) = V.tests.classOf (A.c.tests f)) ∧
      ∀ p q, A.i.paired Y.E V.E p q → ∀ x,
        V.tests.eval q (b x) = (A.c.weight p.val q.val : ℂ) * Y.tests.eval p x :=
  A.aligned.descent Y.s V.s V.coherent laws.covariance laws.transition laws.paired
    (laws.locallyConstant _ _ _ _ _ _ Y.coherent Y.tori Y.s)
    (laws.locallyConstant _ _ _ _ _ _ V.coherent V.tori V.s)

def quotient : Y.tests.Q ≃ₗ[ℂ] V.tests.Q := (A.descent laws).exists.choose

theorem onTests (f : Y.E.testSpace Y.S.χ) :
    A.quotient laws (Y.tests.classOf f) = V.tests.classOf (A.c.tests f) :=
  (A.descent laws).exists.choose_spec.1 f

theorem onTests_symm (f : V.E.testSpace V.S.χ) :
    (A.quotient laws).symm (V.tests.classOf f) = Y.tests.classOf (A.c.symm.tests f) := by
  apply (A.quotient laws).injective
  erw [LinearEquiv.apply_symm_apply, A.onTests, A.c.symm.inverse]

omit [CharZero F] in
private theorem pull_support (c : Transition Y.S V.S) (b : Y.tests.Q ≃ₗ[ℂ] V.tests.Q)
    (hb : ∀ f, b (Y.tests.classOf f) = V.tests.classOf (c.tests f))
    {O : Set (rationalPoints V.H)} {δ : Dist V.tests}
    (hδ : δ ∈ onSet (A := V.tests) (V.E.testSpace V.S.χ).subtype V.E.project O) :
    b.toLinearMap.dualMap δ ∈ onSet (A := Y.tests) (Y.E.testSpace Y.S.χ).subtype
      Y.E.project (c.base ⁻¹' O) := by
  intro f hf
  change δ (b (Y.tests.classOf f)) = 0
  rw [hb]
  apply hδ
  intro q hq
  obtain ⟨p, hp⟩ := c.exists_lift q
  have hz : (f : Y.E.testSpace Y.S.χ).val p = 0 :=
    hf p (show c.base (Y.E.project p) ∈ O by rwa [hp])
  change (c.tests f).val q = 0
  erw [c.tests_apply f hp, hz, mul_zero]

theorem pull_geom {δ : Dist V.tests} (hδ : δ ∈ stableGeom V) :
    (A.quotient laws).toLinearMap.dualMap δ ∈ stableGeom Y := by
  obtain ⟨O, ho, h⟩ := hδ
  exact ⟨_, A.finite_preimage ho, pull_support A.c _ (A.onTests laws) h⟩

theorem push_geom {δ : Dist Y.tests} (hδ : δ ∈ stableGeom Y) :
    (A.quotient laws).symm.toLinearMap.dualMap δ ∈ stableGeom V := by
  obtain ⟨O, ho, h⟩ := hδ
  exact ⟨_, A.finite_image ho, pull_support A.c.symm _ (A.onTests_symm laws) h⟩

/-- Pullback by the multiplier-weighted change of tests. -/
def distributions : stableGeom V ≃ₗ[ℂ] stableGeom Y where
  toFun δ := ⟨_, A.pull_geom laws δ.property⟩
  invFun δ := ⟨_, A.push_geom laws δ.property⟩
  left_inv δ := Subtype.ext (LinearMap.ext fun x => congrArg δ.val
    ((A.quotient laws).apply_symm_apply x))
  right_inv δ := Subtype.ext (LinearMap.ext fun x => congrArg δ.val
    ((A.quotient laws).symm_apply_apply x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {O : Set (rationalPoints Y.H)} {N : Set (rationalPoints V.H)}
    (hO : ∀ s ∈ O, TwistedSemisimple Y.θ s) (hN : ∀ s ∈ N, TwistedSemisimple V.θ s)
    (he : A.c.base ⁻¹' N = O)

include hO hN he in
theorem pull_over {δ : Dist V.tests} (hδ : δ ∈ stableOver V N) :
    (A.quotient laws).toLinearMap.dualMap δ ∈ stableOver Y O := by
  refine ⟨A.pull_geom laws hδ.1, ?_⟩
  have hs := pull_support A.c (A.quotient laws) (A.onTests laws) hδ.2
  rwa [A.over_preimage hO hN he] at hs

include hO hN he in
theorem push_over {δ : Dist Y.tests} (hδ : δ ∈ stableOver Y O) :
    (A.quotient laws).symm.toLinearMap.dualMap δ ∈ stableOver V N := by
  refine ⟨A.push_geom laws hδ.1, ?_⟩
  have hs := pull_support A.c.symm (A.quotient laws).symm (A.onTests_symm laws) hδ.2
  have eq : A.c.symm.base ⁻¹' overSemisimple Y.θ O = overSemisimple V.θ N := by
    rw [← A.over_preimage hO hN he]
    ext x
    change A.c.base (A.c.base.symm x) ∈ overSemisimple V.θ N ↔ x ∈ overSemisimple V.θ N
    rw [A.c.base.apply_symm_apply]
  rwa [eq] at hs

/-- Restrict the dual change to the two prescribed semisimple support spaces. -/
def supported : stableOver V N ≃ₗ[ℂ] stableOver Y O where
  toFun δ := ⟨_, A.pull_over laws hO hN he δ.property⟩
  invFun δ := ⟨_, A.push_over laws hO hN he δ.property⟩
  left_inv δ := Subtype.ext (LinearMap.ext fun x => congrArg δ.val
    ((A.quotient laws).apply_symm_apply x))
  right_inv δ := Subtype.ext (LinearMap.ext fun x => congrArg δ.val
    ((A.quotient laws).symm_apply_apply x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem scalar (B : AuxiliaryChange Y V) (a : ℂˣ)
    (hb : B.c.base = A.c.base)
    (hw : ∀ p q, A.c.base (Y.E.project p) = V.E.project q →
      B.c.weight p q = a * A.c.weight p q) (x : Y.tests.Q) :
    B.quotient laws x = (a : ℂ) • A.quotient laws x := by
  obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective x
  have ht : B.c.tests f = (a : ℂ) • A.c.tests f := by
    apply Subtype.ext
    funext q
    obtain ⟨p, hp⟩ := A.c.exists_lift q
    have hp' : B.c.base (Y.E.project p) = V.E.project q := by rwa [hb]
    change (B.c.tests f).val q = (a : ℂ) * (A.c.tests f).val q
    erw [B.c.tests_apply f hp', A.c.tests_apply f hp, hw p q hp, Units.val_mul, mul_assoc]
  change B.quotient laws (Y.tests.classOf f) = (a : ℂ) • A.quotient laws (Y.tests.classOf f)
  erw [B.onTests, A.onTests, ht, map_smul]

theorem distributions_scalar (B : AuxiliaryChange Y V) (a : ℂˣ)
    (hb : B.c.base = A.c.base)
    (hw : ∀ p q, A.c.base (Y.E.project p) = V.E.project q →
      B.c.weight p q = a * A.c.weight p q) (δ : stableGeom V) :
    B.distributions laws δ = (a : ℂ) • A.distributions laws δ := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change δ.val (B.quotient laws x) = (a : ℂ) • δ.val (A.quotient laws x)
  rw [A.scalar laws B a hb hw, map_smul]

variable {X : SourceSpace F} (M : LocalMatching X Y) (D : LocalMatching X V)
    (norm : Transition.Normalization M.A D.A A.c A.i)
    {L : X.tests.Q →ₗ[ℂ] Y.tests.Q} {R : X.tests.Q →ₗ[ℂ] V.tests.Q}

include norm in
theorem quotient_transfer (hl : M.rows.IsTransfer L) (hr : D.rows.IsTransfer R) :
    (A.quotient laws).toLinearMap.comp L = R := by
  have h := norm.restricts X.d Y.s V.s M.reps D.reps laws.paired
    (laws.strong X.G V.H V.J X.α V.θ V.φ D.N V.E X.D.reductive X.D.finiteOrder)
    (laws.locallyConstant V.H V.J V.θ V.φ V.E V.S V.coherent V.tori V.s)
    (A.quotient laws) (A.descent laws).exists.choose_spec.2
  exact rowRestriction.1 _ _ _ _ _ _ _ _ h L R hl hr

include norm in
theorem transfer_independent (hl : M.rows.IsTransfer L) (hr : D.rows.IsTransfer R)
    (δ : stableOver V N) :
    L.dualMap (A.supported laws hO hN he δ).val = R.dualMap δ.val := by
  rw [← A.quotient_transfer laws M D norm hl hr]
  rfl

end AuxiliaryChange
end Langlands.Endoscopy.GeometricTransfer
