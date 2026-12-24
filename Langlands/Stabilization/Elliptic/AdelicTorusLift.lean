import Langlands.Stabilization.Elliptic.AdelicTorusEvaluation

/-! Lifting a local norm-zero cocharacter to an adelic cocycle. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global GroupScheme Endoscopy Endoscopy.LocalDuality
open ClassFieldTheory.Global TensorGaloisPoint

attribute [local instance] relativeIdeleAction relativeIdeleClassAction

variable (F : Type) [Field F] [NumberField F]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- An adelic cocycle reduced modulo the diagonal. -/
def reduceCocycle (b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp)
    (hb : IsAdelicCocycle F T b) :
    TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F T) :=
  ⟨(QuotientGroup.mk' (geometricDiagonal F T.toGrp).range) ∘ b, fun s t => by
    simp only [Function.comp_apply, hb.2, map_mul]
    rfl⟩

theorem reduceCocycle_apply (b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp)
    (hb : IsAdelicCocycle F T b) (s : Gal(AlgebraicClosure F/F)) :
    (reduceCocycle F T b hb).val s =
      QuotientGroup.mk' (geometricDiagonal F T.toGrp).range (b s) := rfl

/-- Class of the reduced cocycle. -/
def reduction (b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp)
    (hb : IsAdelicCocycle F T b) : TorusAdeleH1 F T :=
  lcClass (reduceCocycle F T b hb)
    (hb.1.comp (QuotientGroup.mk' (geometricDiagonal F T.toGrp).range))

section Transfer

variable (E : Type) [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [IsGalois F E] [Fintype Gal(E/F)]
  {H : Type} [Group H] [Fintype H] {d : H →* Gal(E/F)}
  (R : Representatives d) [Fintype (Gal(E/F) ⧸ d.range)]
  (x : lattice F T E) (z : H × H → Ideles E)

local notation "ρ" => cocharacterLattice.galoisRepresentation F E T

/-- The adelic cocycle as an explicit product over decomposition cosets. -/
def adelicLift (s : Gal(AlgebraicClosure F/F)) : OverAdeles F T.toGrp :=
  R.transfer ρ x (evaluate F T E) z (AlgEquiv.restrictNormalHom E s)

omit [Fintype Gal(E/F)] in
private theorem lift_locallyConstant
    (hπ : IsLocallyConstant (AlgEquiv.restrictNormalHom E :
      Gal(AlgebraicClosure F/F) →* Gal(E/F))) :
    IsLocallyConstant (adelicLift F T E R x z) :=
  hπ.comp (R.transfer ρ x (evaluate F T E) z)

omit [Fintype Gal(E/F)] in
private theorem evaluate_restrict (s : Gal(AlgebraicClosure F/F)) (j : Ideles E) :
    conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp s (evaluate F T E x j) =
      evaluate F T E (ρ (AlgEquiv.restrictNormalHom E s) x)
        (AlgEquiv.restrictNormalHom E s • j) := by
  rw [show AlgEquiv.restrictNormalHom E s = s.restrictNormal E from rfl]
  exact evaluate_conjugate F T E s x j

omit [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
    [IsGalois F E] [Fintype Gal(E/F)] [NumberField F] in
private theorem lift_mul_aux {Γ : Type} [Group Γ] (π : Γ →* Gal(E/F))
    {A : Type} [CommRing A] [Algebra F A]
    (ev : lattice F T E → Ideles E →* Lie.AffinePoints T.toGrp A)
    (hadd : ∀ x₁ x₂ j, ev (x₁ + x₂) j = ev x₁ j * ev x₂ j)
    (hx : (∑ h : H, ρ (d h) x) = 0)
    (hz : ∀ k l m, z (k * l, m) * z (k, l) = (d k • z (l, m)) * z (k, l * m))
    (act : Γ → Lie.AffinePoints T.toGrp A →* Lie.AffinePoints T.toGrp A)
    (he : ∀ s w j, act s (ev w j) = ev (ρ (π s) w) (π s • j))
    (s t : Γ) :
    R.transfer ρ x ev z (π (s * t)) =
      R.transfer ρ x ev z (π s) *
        act s (R.transfer ρ x ev z (π t)) :=
  R.transfer_mul ρ x ev z π act hadd hx hz he s t

omit [Fintype Gal(E/F)] in
theorem adelicLift_cocycle
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (hπ : IsLocallyConstant (AlgEquiv.restrictNormalHom E :
      Gal(AlgebraicClosure F/F) →* Gal(E/F)))
    (hx : (∑ h : H, ρ (d h) x) = 0)
    (hz : ∀ k l m, z (k * l, m) * z (k, l) = (d k • z (l, m)) * z (k, l * m)) :
    IsAdelicCocycle F T (adelicLift F T E R x z) := by
  exact ⟨lift_locallyConstant F T E R x z hπ, lift_mul_aux F T E R x z
    (AlgEquiv.restrictNormalHom E : Gal(AlgebraicClosure F/F) →* Gal(E/F))
    (evaluate F T E) (evaluate_add F T E hs) hx hz
    (fun s => conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp s)
    (fun s w j => evaluate_restrict F T E w s j)⟩

omit [IsGalois F E] [Fintype Gal(E/F)] in
theorem evaluate_mod (j : Ideles E) :
    QuotientGroup.mk' (geometricDiagonal F T.toGrp).range (evaluate F T E x j) =
      adelicEvaluation F T E x j := by
  rw [evaluate_apply]
  rfl

private theorem adelicLift_reduced
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (hx : (∑ h : H, ρ (d h) x) = 0) (hb : IsAdelicCocycle F T (adelicLift F T E R x z))
    (B : Gal(E/F) × Gal(E/F) → Ideles E)
    (hB : ∀ g i, ∃ c : Ideles E, ∀ l,
      B (g, R.rep i * d l) = c * (R.rep (g • i) • z (R.factor g i, l)))
    (s : Gal(AlgebraicClosure F/F)) :
    (reduceCocycle F T (adelicLift F T E R x z) hb).val s =
      adelicTateCochain F T E x B (s.restrictNormal E) := by
  rw [reduceCocycle_apply, adelicLift,
    ← R.eval_lift ρ x (evaluate F T E) z (evaluate_add F T E hs) hx B hB, map_prod]
  simp only [evaluate_mod, adelicTateCochain]
  rfl

/-- A compatible local two-cocycle and a norm-zero cocharacter give a witness
for the normalized global pairing on the reduced transfer. -/
theorem adelicLift_value
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (hx : (∑ h : H, ρ (d h) x) = 0)
    (y : RelativeIdeleCocycle F E) (hy : y.cohomologyClass = arithmeticClasses F E)
    (a : H → IdeleClassGroup (𝓞 E) E) (ha : a 1 = 1)
    (h : ∀ k l, QuotientGroup.mk (z (k, l)) * a (k * l) =
      a k * (d k • a l) * y (d k, d l))
    (hb : IsAdelicCocycle F T (adelicLift F T E R x z))
    (κ : fixedDual (geometricAction F T)) :
    HasAdelicTorusValue F T (reduction F T (adelicLift F T E R x z) hb) κ
      (κ.val (Multiplicative.ofAdd (cocharacterLattice.towerExtension F E
        (AlgebraicClosure F) T x))) := by
  obtain ⟨Y, B, hY, hq, hB⟩ := R.lift
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 E) E))
    (QuotientGroup.mk'_surjective _) (fun _ _ => rfl) y z a ha h
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hs, x, Y, B, R.norm_zero ρ x hx, hY.trans hy, hq,
    ⟨reduceCocycle F T _ hb, hb.1.comp (QuotientGroup.mk' (geometricDiagonal F T.toGrp).range), rfl, ?_⟩, rfl⟩
  exact adelicLift_reduced F T E R x z hs hx hb B hB

end Transfer

end Langlands.Stabilization.Elliptic.TorusTransfer
