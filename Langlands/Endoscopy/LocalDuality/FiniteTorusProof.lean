import Langlands.Endoscopy.LocalDuality.FiniteTorus
import Langlands.GroupScheme.Rational.NumberFieldTorusCyclotomicSplittingReduction

/-! # The local torus class map over a fixed splitting field -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open ClassFieldTheory.Local GaloisCohomology.Local Tate groupCohomology
open Representation Multiplicative
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory

universe u

/-- A lattice equivalence compatible with a surjection of acting groups
identifies the torsion coinvariants and preserves evaluation of fixed characters. -/
private theorem transportTorsion {G H M N : Type u} [Group G] [Group H]
    [AddCommGroup M] [AddCommGroup N] (ρ : Representation ℤ G M) (τ : Representation ℤ H N)
    (r : H → G) (hr : Function.Surjective r) (f : M ≃+ N)
    (hf : ∀ (h : H) (x : M), f (ρ (r h) x) = τ h (f x)) :
    ∃ q : TorsionCoinvariants ρ ≃+ TorsionCoinvariants τ,
      ∀ κ : fixedDual τ, ∃ χ : fixedDual ρ,
        (∀ x : M, χ.val (ofAdd x) = κ.val (ofAdd (f x))) ∧
        ∀ ξ : TorsionCoinvariants ρ, torsionRestriction ρ χ (ofAdd ξ) =
          torsionRestriction τ κ (ofAdd (q ξ)) := by
  let p : Coinvariants ρ →ₗ[ℤ] Coinvariants τ := Coinvariants.lift ρ
    (Coinvariants.mk τ ∘ₗ f.toAddMonoidHom.toIntLinearMap) (by
      intro g
      obtain ⟨h, rfl⟩ := hr g
      apply LinearMap.ext
      intro x
      change Coinvariants.mk τ (f (ρ (r h) x)) = Coinvariants.mk τ (f x)
      rw [hf, Coinvariants.mk_self_apply])
  let i : Coinvariants τ →ₗ[ℤ] Coinvariants ρ := Coinvariants.lift τ
    (Coinvariants.mk ρ ∘ₗ f.symm.toAddMonoidHom.toIntLinearMap) (by
      intro h
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := f.surjective y
      change Coinvariants.mk ρ (f.symm (τ h (f x))) = Coinvariants.mk ρ (f.symm (f x))
      rw [← hf, f.symm_apply_apply, f.symm_apply_apply, Coinvariants.mk_self_apply])
  let e : Coinvariants ρ ≃ₗ[ℤ] Coinvariants τ := LinearEquiv.ofLinearMap p i (by
      apply LinearMap.ext
      intro y
      obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective τ y
      exact congrArg (Coinvariants.mk τ) (f.apply_symm_apply v)) (by
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective ρ x
      exact congrArg (Coinvariants.mk ρ) (f.symm_apply_apply v))
  have ht : (Submodule.torsion ℤ (Coinvariants ρ)).map e.toLinearMap =
      Submodule.torsion ℤ (Coinvariants τ) := by
    ext y
    constructor
    · rintro ⟨x, ⟨n, hn⟩, rfl⟩
      refine ⟨n, ?_⟩
      change (n : ℤ) • e x = 0
      rw [← map_smul, show (n : ℤ) • x = 0 from hn, map_zero]
    · rintro ⟨n, hn⟩
      refine ⟨e.symm y, ⟨n, ?_⟩, e.apply_symm_apply y⟩
      change (n : ℤ) • e.symm y = 0
      rw [← map_smul, show (n : ℤ) • y = 0 from hn, map_zero]
  refine ⟨(e.ofSubmodules _ _ ht).toAddEquiv, fun κ => ?_⟩
  let χ : fixedDual ρ := ⟨κ.val.comp f.toAddMonoidHom.toMultiplicative, by
    intro g x
    obtain ⟨h, rfl⟩ := hr g
    change κ.val (ofAdd (f (ρ (r h) x))) = κ.val (ofAdd (f x))
    rw [hf, κ.property]⟩
  refine ⟨χ, fun _ => rfl, fun ξ => ?_⟩
  change onCoinvariants ρ χ (ofAdd ξ.val) = onCoinvariants τ κ (ofAdd (p ξ.val))
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective ρ ξ.val
  rw [← hx]
  rfl

/-- Restriction of automorphisms is onto, and cocharacter extension along the
splitting tower intertwines the actions. -/
private theorem transportCocharacters (F E K : Type u) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
    [IsSepClosure F K] [IsGalois F E] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F E T).toGrp) :
    let ρ := integralAction (latticeRepresentation F E T)
    let τ := torusAction F K T
    ∃ q : TorsionCoinvariants ρ ≃+ TorsionCoinvariants τ,
      ∀ κ : fixedDual τ, ∃ χ : fixedDual ρ,
        (∀ x, χ.val (ofAdd x) = κ.val (ofAdd (cocharacterLattice.towerExtension F E K T x))) ∧
        ∀ ξ : TorsionCoinvariants ρ, torsionRestriction ρ χ (ofAdd ξ) =
          torsionRestriction τ κ (ofAdd (q ξ)) := by
  let f := AddEquiv.ofBijective (cocharacterLattice.towerExtension F E K T)
    (cocharacterLattice.towerExtension_bijective F E K T hE)
  exact transportTorsion (integralAction (latticeRepresentation F E T)) (torusAction F K T)
    (AlgEquiv.restrictNormalHom E) (AlgEquiv.restrictNormalHom_surjective K) f
    (fun σ => cocharacterLattice.towerExtension_galois F E K T hE (σ.restrictNormal E) σ
      (fun x => (σ.restrictNormal_commutes E x).symm))

/-- The normalized finite tensor class map, transported through splitting and
extension of cocharacters, computes the local pairing over the given field. -/
theorem finiteTorusDuality : FiniteTorusDualityStatement.{u} := by
  intro hfree hnorm htensor hinv htate hexp hsplit
    F E K _ _ _ _ _ _ _ _ _ _ _ _ _ T hT hE
  let : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
  let A := unitsRepresentation F E
  let D := latticeRepresentation F E T
  have : Module.Free IntegralScalar.{u} D := latticeRepresentation_free F E T hE
  have : Module.Finite IntegralScalar.{u} D :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E T hE
  obtain ⟨α, hα, _⟩ := (hinv F E K).2.2.1
  have hclass := htate hinv F E K α hα
  obtain ⟨hfin, e, he, _⟩ := htensor hfree hnorm (E ≃ₐ[F] E) A D α hclass
  obtain ⟨s, hs, _⟩ := hsplit F E K T hT hE
  obtain ⟨q, hq⟩ := transportCocharacters F E K T hE
  let d : TorusH1 F K T ≃* TorusClasses F K T :=
    s.symm.trans (AddEquiv.toMultiplicative (e.symm.trans q))
  have : Finite (TensorH1 F E T) := hfin
  refine ⟨Finite.of_equiv _ s.toEquiv, d, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : cocycles₂ A, H2π A a = α := by
    exact H2_induction_on (A := A) (C := fun c => ∃ a, H2π A a = c) α fun b => ⟨b, rfl⟩
  have hvalue : finiteInvariant F E K (H2π A a) =
      rationalClass (1 / (Fintype.card (E ≃ₐ[F] E) : ℚ)) := by
    rw [ha, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    exact hα
  intro κ y
  obtain ⟨χ, hχ, heval⟩ := hq κ
  obtain ⟨⟨b, hb⟩, hcup⟩ := hexp hnorm (E ≃ₐ[F] E) A D χ
  let ξ := e.symm (s.symm y).toAdd
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective (integralAction D) ξ.val
  obtain ⟨z, _, hz⟩ := (he a ha ξ x hx).2
  refine ⟨s, hs, χ, hχ, b, hb, z, ?_, ?_⟩
  · rw [hz, show e ξ = (s.symm y).toAdd from e.apply_symm_apply _]
    exact s.apply_symm_apply y
  · change HasCupValue A D (finiteInvariant F E K) b z
      (torsionRestriction (torusAction F K T) κ (ofAdd (q ξ)))
    rw [← heval]
    exact hcup (finiteInvariant F E K) a hvalue e (he a ha) b hb ξ z hz

end Langlands.Endoscopy.LocalDuality
