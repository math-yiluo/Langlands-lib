import Langlands.Geometry.Building.TameDescent.WeilRestrictionValuation
import Langlands.Geometry.Building.KPApartment

/-! # Rescaled transport of apartments of root valuations -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.RootValuationTransport

variable {k l : Type u} [Field k] [Field l]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of l))}
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {G : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ H} {j : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] [Mono j.hom.hom.left]
  (E : RootValuationTransport i j) (d : ℝ) (hd : 0 < d)

/-- The character comparison restricted to the relative roots. -/
def rootsEquiv : relativeRoots i ≃ relativeRoots j :=
  E.chars.toEquiv.subtypeEquiv fun a => (E.root_iff a).symm

@[simp] theorem rootsEquiv_val (a : relativeRoots i) : (E.rootsEquiv a).val = E.chars a := rfl

/-- The cocharacter comparison multiplied by the positive depth scale. -/
def scaledCocharacterEquiv : V S ≃ₗ[ℝ] V T :=
  E.cochars.trans (LinearEquiv.smulOfNeZero ℝ (V T) d hd.ne')

@[simp] theorem scaledCocharacterEquiv_apply (v : V S) :
    E.scaledCocharacterEquiv d hd v = d • E.cochars v := rfl

private theorem mem_rootAnnihilator_iff (v : V S) :
    E.scaledCocharacterEquiv d hd v ∈ rootAnnihilator j ↔ v ∈ rootAnnihilator i := by
  rw [mem_rootAnnihilator, mem_rootAnnihilator]
  have he (a : characterLattice S) :
      eval T (E.chars a) (E.scaledCocharacterEquiv d hd v) = d * eval S a v := by
    rw [scaledCocharacterEquiv_apply, map_smul, smul_eq_mul, E.eval_eq]
  constructor
  · intro hv a ha
    have h := hv (E.chars a) ((E.root_iff a).2 ha)
    rw [he, mul_eq_zero] at h
    exact h.resolve_left hd.ne'
  · intro hv b hb
    obtain ⟨a, rfl⟩ := E.chars.surjective b
    rw [he, hv a ((E.root_iff a).1 hb), mul_zero]

/-- The scaled cocharacter comparison descends to the reduced translation spaces. -/
def translationEquiv : TranslationSpace i ≃ₗ[ℝ] TranslationSpace j :=
  Submodule.Quotient.equiv _ _ (E.scaledCocharacterEquiv d hd) (by
    ext v
    obtain ⟨w, rfl⟩ := (E.scaledCocharacterEquiv d hd).surjective v
    exact ⟨fun ⟨w', hw', he⟩ => (E.scaledCocharacterEquiv d hd).injective he ▸
        (E.mem_rootAnnihilator_iff d hd w').2 hw',
      fun hv => ⟨w, (E.mem_rootAnnihilator_iff d hd w).1 hv, rfl⟩⟩)

@[simp] theorem translationEquiv_mk (v : V S) :
    E.translationEquiv d hd (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (d • E.cochars v) := rfl

/-- Corresponding root forms on the reduced spaces have the same depth scale. -/
theorem rootForm_translationEquiv (a : relativeRoots i) (v : TranslationSpace i) :
    rootForm j (E.rootsEquiv a) (E.translationEquiv d hd v) = d * rootForm i a v := by
  refine Submodule.Quotient.induction_on _ v fun w => ?_
  rw [translationEquiv_mk, rootForm_mk, rootForm_mk, rootsEquiv_val, map_smul,
    smul_eq_mul, E.eval_eq]

variable {ω : kˣ → ℝ} {ν : lˣ → ℝ}
  (D : KPApartmentData j ν)
  (hω : ∀ ψ ∈ D.carrier, IsSplitTorusCompatible i ω (E.pullback d hd ψ))

/-- The image of the upstairs apartment class under rescaled valuation pullback. -/
def apartment : KPApartmentData i ω where
  carrier := E.pullback d hd '' D.carrier
  exists_eq_orbit := by
    obtain ⟨ψ, hψ, -, hD⟩ := D.exists_eq_orbit
    have hmem : ψ ∈ D.carrier := hD ▸ AddAction.mem_orbit_self ψ
    refine ⟨E.pullback d hd ψ, E.pullback_isRootDatumValuation d hd hψ, hω ψ hmem, ?_⟩
    rw [hD]
    ext φ
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      obtain ⟨v, rfl⟩ := (E.scaledCocharacterEquiv d hd).surjective w
      exact ⟨v, (E.pullback_vadd d hd ψ v).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨(d • E.cochars v) +ᵥ ψ, ⟨_, rfl⟩, E.pullback_vadd d hd ψ v⟩
  smul_mem n φ hφ := by
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    exact ⟨E.normalizer n • ψ, D.smul_mem _ _ hψ, E.pullback_smul d hd ψ n⟩

local notation "P" => E.apartment d hd D hω

private def apartmentPointEquiv : D.Apartment ≃ (P).Apartment :=
  Equiv.ofBijective
    (fun x => ⟨E.pullback d hd x.val, ⟨x.val, x.mem, rfl⟩⟩)
    ⟨fun _ _ h => KPApartmentData.Apartment.ext
      (E.pullback_injective d hd (congrArg (fun x : (P).Apartment => x.val) h)), by
      rintro ⟨φ, ψ, hψ, rfl⟩
      exact ⟨⟨ψ, hψ⟩, rfl⟩⟩

private theorem apartmentPointEquiv_vadd (v : TranslationSpace i) (x : D.Apartment) :
    E.apartmentPointEquiv d hd D hω (E.translationEquiv d hd v +ᵥ x) =
      v +ᵥ E.apartmentPointEquiv d hd D hω x := by
  refine Submodule.Quotient.induction_on _ v fun w => ?_
  exact KPApartmentData.Apartment.ext (E.pullback_vadd d hd x.val w)

/-- The inverse of rescaled pullback, as an affine equivalence from the downstairs apartment. -/
def apartmentAffineEquiv : (P).Apartment ≃ᵃ[ℝ] D.Apartment where
  toEquiv := (E.apartmentPointEquiv d hd D hω).symm
  linear := E.translationEquiv d hd
  map_vadd' x v := by
    obtain ⟨y, rfl⟩ := (E.apartmentPointEquiv d hd D hω).surjective x
    apply (E.apartmentPointEquiv d hd D hω).injective
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, apartmentPointEquiv_vadd]

@[simp] theorem apartmentAffineEquiv_linear :
    (E.apartmentAffineEquiv d hd D hω).linear = E.translationEquiv d hd := rfl

@[simp] theorem apartmentAffineEquiv_symm_val (x : D.Apartment) :
    ((E.apartmentAffineEquiv d hd D hω).symm x).val = E.pullback d hd x.val := rfl

theorem pullback_apartmentAffineEquiv_val (x : (P).Apartment) :
    E.pullback d hd (E.apartmentAffineEquiv d hd D hω x).val = x.val :=
  congrArg (fun y : (P).Apartment => y.val)
    ((E.apartmentAffineEquiv d hd D hω).symm_apply_apply x)

/-- The apartment comparison intertwines the rational normalizer actions. -/
theorem apartmentAffineEquiv_smul (n : normalizerPoints i) (x : (P).Apartment) :
    E.apartmentAffineEquiv d hd D hω (n • x) =
      E.normalizer n • E.apartmentAffineEquiv d hd D hω x := by
  apply (E.apartmentAffineEquiv d hd D hω).symm.injective
  apply KPApartmentData.Apartment.ext
  rw [AffineEquiv.symm_apply_apply, KPApartmentData.val_smul, apartmentAffineEquiv_symm_val,
    KPApartmentData.val_smul, E.pullback_smul, pullback_apartmentAffineEquiv_val]

/-- Corresponding apartment points and depths give the same filtration membership. -/
theorem mem_filtration_iff (x : (P).Apartment) (a : characterLattice S) (r : ℝ)
    (g : rationalPoints H) :
    E.points g ∈ D.filtration (E.apartmentAffineEquiv d hd D hω x) (E.chars a) (d * r) ↔
      g ∈ (P).filtration x a r := by
  obtain ⟨y, rfl⟩ := (E.apartmentAffineEquiv d hd D hω).symm.surjective x
  rw [AffineEquiv.apply_symm_apply]
  exact E.mem_rootFiltration_pullback_iff d hd y.val a r g

end Langlands.Geometry.Building.RootValuationTransport
