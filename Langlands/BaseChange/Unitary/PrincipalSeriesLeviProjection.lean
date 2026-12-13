import Langlands.BaseChange.Unitary.PrincipalSeriesSphericalSummand

/-! # Lifting an endomorphism from a Levi principal series -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData.BorelEmbedding

open _root_.CategoryTheory SmoothRep

universe u

variable {L G : Type u} [Group L] [TopologicalSpace L] [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace L] [NonarchimedeanGroup L]
  {BL : BorelData L} {B : BorelData G} {e : BL.BorelEmbedding B}
  (hdec : e.UnipotentDecomposition) (χ : B.UnramifiedCharacter)
  (p : (BL.principalSeries (e.character χ)).representation.IntertwiningMap
    (BL.principalSeries (e.character χ)).representation)

/-- Apply the Levi operator to the restriction of each right translate, then evaluate
at the identity of the Levi. -/
def leviTransform (f : B.principalSeries χ) (g : G) : ℂ :=
  BL.eval (e.character χ) (p (e.restrictIntertwining χ
    ((B.principalSeries χ).representation g f))) 1

theorem leviTransform_map (f : B.principalSeries χ) (x : L) (g : G) :
    leviTransform χ p f (e.hom x * g) = BL.eval (e.character χ)
      (p (e.restrictIntertwining χ ((B.principalSeries χ).representation g f))) x := by
  unfold leviTransform
  rw [map_mul, Module.End.mul_apply]
  have he (v : B.principalSeries χ) : e.restrictIntertwining χ
      ((B.principalSeries χ).representation (e.hom x) v) =
      (BL.principalSeries (e.character χ)).representation x (e.restrictIntertwining χ v) :=
    (e.restrictIntertwining χ).isIntertwining _ _ x v
  rw [he, p.isIntertwining]
  change BL.eval _ _ (1 * x) = _
  rw [one_mul]

include hdec in
theorem leviTransform_covariant (f : B.principalSeries χ)
    (u : B.borel.U) (m : B.borel.M) (g : G) :
    leviTransform χ p f ((u : G) * m * g) =
      (B.borel.halfModulus m : ℂ) * (χ.toMonoidHom m : ℂ) * leviTransform χ p f g := by
  obtain ⟨a, n, hu, ha, hn⟩ := hdec u
  have h (y : G) : leviTransform χ p f ((u : G) * y) = leviTransform χ p f y := by
    unfold leviTransform
    rw [hu, map_mul, Module.End.mul_apply, e.restrictIntertwining_mul χ _ a n hn,
      p.isIntertwining]
    let v := p (e.restrictIntertwining χ ((B.principalSeries χ).representation y f))
    change BL.eval _ v (1 * a) = BL.eval _ v 1
    have hc := BL.trivialRadical.normalizedInductionFunctor_covariant _ v ⟨a, ha⟩ 1 1
    change BL.eval _ v (a * 1 * 1) = ((1 : ℂ) * (BL.borel.halfModulus 1 : ℂ)) •
      (((e.character χ).toMonoidHom 1 : ℂ) • BL.eval _ v 1) at hc
    simpa using hc
  rw [mul_assoc, h, ← e.hom_torusEquiv_symm m, leviTransform_map]
  let t := e.torusEquiv.symm m
  let v := p (e.restrictIntertwining χ ((B.principalSeries χ).representation g f))
  have hc := BL.trivialRadical.normalizedInductionFunctor_covariant _ v 1 t 1
  change BL.eval _ v (1 * (t : L) * 1) = ((1 : ℂ) * (BL.borel.halfModulus t : ℂ)) •
    (((e.character χ).toMonoidHom t : ℂ) • BL.eval _ v 1) at hc
  rw [one_mul, mul_one, one_mul, smul_eq_mul, smul_eq_mul] at hc
  change BL.eval _ v t = _ * BL.eval _ v 1
  have ht : e.torusEquiv t = m := e.torusEquiv.apply_symm_apply m
  have hne : (BL.borel.halfModulus t : ℂ) ≠ 0 := Units.ne_zero _
  rw [hc]
  simp only [character, halfModulusRatio, MonoidHom.mul_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, ht, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

/-- The induced operator on the ambient principal series. -/
def liftEndomorphism (hdec : e.UnipotentDecomposition) (χ : B.UnramifiedCharacter)
    (p : (BL.principalSeries (e.character χ)).representation.IntertwiningMap
      (BL.principalSeries (e.character χ)).representation) :
    (B.principalSeries χ).representation.IntertwiningMap (B.principalSeries χ).representation where
  toFun f := B.trivialRadical.normalizedFunctionOf _ (leviTransform χ p f)
    (by
      intro u m g
      change leviTransform χ p f _ = ((1 : ℂ) * (B.borel.halfModulus m : ℂ)) •
        ((χ.toMonoidHom m : ℂ) • leviTransform χ p f g)
      rw [leviTransform_covariant hdec, one_mul, smul_eq_mul, smul_eq_mul, mul_assoc])
    (B.trivialRadical.normalizedInductionFunctor_exists_openSubgroup _ f).choose
    (fun k g => by
      have hk : (B.principalSeries χ).representation (k : G) f = f :=
        B.principalSeries_ext ((B.trivialRadical.normalizedInductionFunctor_exists_openSubgroup
          _ f).choose_spec k)
      change leviTransform χ p f (g * (k : G)) = leviTransform χ p f g
      unfold leviTransform
      rw [map_mul, Module.End.mul_apply, hk])
  map_add' f j := B.principalSeries_ext fun g => by
    change leviTransform χ p (f + j) g = leviTransform χ p f g + leviTransform χ p j g
    unfold leviTransform
    rw [map_add, map_add, map_add]
    rfl
  map_smul' c f := B.principalSeries_ext fun g => by
    change leviTransform χ p (c • f) g = c • leviTransform χ p f g
    unfold leviTransform
    rw [map_smul, map_smul, map_smul]
    rfl
  isIntertwining' x := LinearMap.ext fun f => B.principalSeries_ext fun g => by
    change leviTransform χ p ((B.principalSeries χ).representation x f) g =
      leviTransform χ p f (g * x)
    unfold leviTransform
    rw [map_mul, Module.End.mul_apply]

theorem restrict_liftEndomorphism (f : B.principalSeries χ) :
    e.restrictIntertwining χ (liftEndomorphism hdec χ p f) = p (e.restrictIntertwining χ f) := by
  apply BL.principalSeries_ext
  intro x
  change leviTransform χ p f (e.hom x) = _
  simpa only [mul_one, map_one, Module.End.one_apply] using leviTransform_map χ p f x 1

include hdec in
/-- The lift of a retraction onto the Levi spherical span fixes ambient fixed vectors.
Its restriction takes values in that span. -/
theorem exists_lift_projection (hB : B.IsIwasawa)
    (hL : HasSphericalSummand BL.level.openSubgroup (BL.principalSeries (e.character χ))) :
    ∃ P : (B.principalSeries χ).representation.IntertwiningMap (B.principalSeries χ).representation,
      (∀ f ∈ fixedVectors (B.principalSeries χ).representation B.level.subgroup, P f = f) ∧
      ∀ f, e.restrictIntertwining χ (P f) ∈
        sphericalSpan BL.level.openSubgroup (BL.principalSeries (e.character χ)) := by
  let A := BL.principalSeries (e.character χ)
  let S := sphericalSpan BL.level.openSubgroup A
  obtain ⟨r, hr⟩ := hL.2
  let q := (SmoothRep.hom (subtype A S)).comp (SmoothRep.hom r)
  let P := liftEndomorphism hdec χ q
  refine ⟨P, ?_, fun f => ?_⟩
  · intro f hf
    have hLf : e.restrictIntertwining χ f ∈ fixedVectors A.representation BL.level.subgroup := by
      intro k
      change A.representation k.val (e.restrictIntertwining χ f) = _
      rw [← (e.restrictIntertwining χ).isIntertwining]
      exact congrArg (e.restrictIntertwining χ) (hf ⟨e.hom k, e.map_level k k.property⟩)
    have hmem : e.restrictIntertwining χ f ∈ S :=
      fixed_mem_sphericalSpan BL.level.openSubgroup ⟨_, hLf⟩
    have he : e.restrictIntertwining χ (P f) = e.restrictIntertwining χ f := by
      rw [show P = liftEndomorphism hdec χ q from rfl, restrict_liftEndomorphism]
      exact congrArg S.toSubmodule.subtype (hr ⟨_, hmem⟩)
    apply sub_eq_zero.mp
    by_contra hn
    apply B.eval_one_ne_zero_of_mem_fixedVectors hB.exists_mul_mem
      (Submodule.sub_mem _ (map_mem_fixedVectors P hf) hf) hn
    have hz := congrArg (fun v => BL.eval (e.character χ) v 1) he
    simp only [eval_restrictIntertwining, map_one] at hz
    exact sub_eq_zero.mpr hz
  · rw [show P = liftEndomorphism hdec χ q from rfl, restrict_liftEndomorphism]
    exact (SmoothRep.hom r (e.restrictIntertwining χ f)).property

/-- Every nonzero invariant subspace whose restriction lies in the irreducible
Levi span maps onto that span. -/
theorem restrict_surjective_sphericalSpan
    (hL : HasSphericalSummand BL.level.openSubgroup (BL.principalSeries (e.character χ)))
    {V : SmoothRep.{0,u,u} ℂ G}
    (j : V.representation.IntertwiningMap (B.principalSeries χ).representation)
    (hmem : ∀ v, e.restrictIntertwining χ (j v) ∈
        sphericalSpan BL.level.openSubgroup (BL.principalSeries (e.character χ)))
    (hne : ∃ v, j v ≠ 0) :
    ∀ x ∈ sphericalSpan BL.level.openSubgroup (BL.principalSeries (e.character χ)),
      ∃ v, e.restrictIntertwining χ (j v) = x := by
  let A := BL.principalSeries (e.character χ)
  let S := sphericalSpan BL.level.openSubgroup A
  let jL : Representation.IntertwiningMap (V.representation.comp e.hom)
      ((B.principalSeries χ).representation.comp e.hom) :=
    ⟨j.toLinearMap, fun x => j.isIntertwining' (e.hom x)⟩
  let r := (e.restrictIntertwining χ).comp jL
  let q : Representation.IntertwiningMap (V.representation.comp e.hom) S.toRepresentation :=
    { toLinearMap := r.toLinearMap.codRestrict S.toSubmodule hmem
      isIntertwining' := fun g => LinearMap.ext fun v => Subtype.ext (r.isIntertwining _ _ g v) }
  have : S.toRepresentation.IsIrreducible := hL.1
  rcases Representation.IsIrreducible.surjective_or_eq_zero q with hs | hz
  · intro x hx
    obtain ⟨v, hv⟩ := hs ⟨x, hx⟩
    exact ⟨v, congrArg S.toSubmodule.subtype hv⟩
  · obtain ⟨v, hv⟩ := hne
    apply False.elim ∘ hv
    apply B.principalSeries_ext
    intro g
    have h := congrArg (fun t : Representation.IntertwiningMap (V.representation.comp e.hom) S.toRepresentation => BL.eval (e.character χ) (S.toSubmodule.subtype
      (t (V.representation g v))) 1) hz
    change B.eval χ (j (V.representation g v)) (e.hom 1) = 0 at h
    rw [j.isIntertwining, map_one] at h
    change B.eval χ (j v) (1 * g) = 0 at h
    rwa [one_mul] at h

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData.BorelEmbedding
