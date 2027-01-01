import Langlands.Stabilization.Descent.ParameterClasses
import Langlands.Stabilization.Descent.OrdinaryParametersProof
import Langlands.Stabilization.TwistedElliptic.EllipticFinitenessProof
import Langlands.Stabilization.TwistedElliptic.StableConjugacyProof

/-! # From ordinary prenorms to the parameter of a semisimple stable orbit -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic StableParameters StableCorrespondence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G) (θ : G ≅ G)

/-- The two descriptions of a stable geometric Borel pair give the same rational points. -/
def semisimplePointEquiv : MW.Semisimple θ ≃ (space hG θ).Point where
  toFun r := ⟨r.val, CompactClasses.semisimple_of_quasi r.property⟩
  invFun q := ⟨q.val, by
    obtain ⟨B, T, b, t, hbt, e, d, hb, ht⟩ := q.property
    exact ⟨B, T, b, t, hbt,
      (congrArg SubgroupFunctor.range hb).trans (SubgroupFunctor.range_iso_comp e b),
      (congrArg SubgroupFunctor.range ht).trans (SubgroupFunctor.range_iso_comp d t)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Stable conjugacy is exactly equality of the sets of stable conjugates. -/
theorem orbitClass_eq_iff {S : Space F} (p q : S.Point) :
    orbitClass p = orbitClass q ↔ StablyConjugate S.reductive S.twist p.val q.val := by
  have E := (stableConjugacy S.reductive S.twist).1
  constructor
  · intro h
    have he : S.orbit p = S.orbit q := congrArg Subtype.val h
    change q ∈ S.orbit p
    rw [he]
    exact E.refl q.val
  · intro h
    exact Subtype.ext (Set.ext fun _ => ⟨fun hp => E.trans (E.symm h) hp, fun hq => E.trans h hq⟩)

/-- Send a quotient representative to its actual orbit in the semisimple locus. -/
def stableOrbitEquiv : MW.StableClasses hG θ ≃ ↥(space hG θ).Class := by
  let f := fun r : MW.Semisimple θ => orbitClass (semisimplePointEquiv hG θ r)
  have hf (r s : MW.Semisimple θ) : f r = f s ↔ StablyConjugate hG θ r.val s.val :=
    orbitClass_eq_iff _ _
  refine Equiv.ofBijective (Quot.lift f (fun r s h => (hf r s).mpr h)) ⟨?_, ?_⟩
  · intro c d
    induction c using Quot.inductionOn with | h r =>
    induction d using Quot.inductionOn with | h s =>
    exact fun h => Quot.sound ((hf r s).mp h)
  · rintro ⟨_, q, rfl⟩
    exact ⟨MW.cls hG ((semisimplePointEquiv hG θ).symm q), rfl⟩

/-- Transport the ordinary injection to orbits and the full descent parameter space. -/
theorem parameterClasses : ParameterClassesStatement := by
  intro F _ _ L G hG θ A D M C
  obtain ⟨hi, ha, _, hc, hr⟩ := ordinaryParameters hG A D
  let e := stableOrbitEquiv hG θ
  let χ : ↥(space hG θ).Class ↪ Stab M.coords :=
    ⟨C.phi ∘ chiOrd hG A D ∘ e.symm, C.phi.injective.comp (hi.comp e.symm.injective)⟩
  have square (c : MW.StableClasses hG θ) : C.phi (chiOrd hG A D c) = χ (e c) := by
    change _ = C.phi (chiOrd hG A D (e.symm (e c)))
    rw [e.symm_apply_apply]
  have eval (r : MW.Semisimple θ) (p : MW.Parameter A D)
      (h : chiOrd hG A D (MW.cls hG r) = Quotient.mk (MW.conjugacy A D) p) :
      χ (orbitClass (semisimplePointEquiv hG θ r)) = (C.pair p.val).classOf :=
    (square (MW.cls hG r)).symm.trans ((congrArg C.phi h).trans (C.phi_mk p))
  refine ⟨⟨semisimplePointEquiv hG θ, fun _ => rfl, e, fun _ => rfl, χ, square,
    fun r X hX p hp => eval r p (ha r X hX p hp),
    fun r x p hp => eval r p (hc r x p hp).1, ?_, ?_, ?_, ?_⟩⟩
  · intro r s x y p q hp hq
    have H := (((mwParameters L).2 A).2 D).2 p q
    exact ((hc r x p hp).2.2 s y q hq).trans
      (H.1.symm.trans (H.2.trans (C.related p.val q.val)))
  · intro z
    constructor
    · rintro ⟨o, rfl⟩
      exact ⟨e.symm o, (C.phi.symm_apply_apply _).symm⟩
    · rintro ⟨c, h⟩
      exact ⟨e c, (square c).symm.trans ((congrArg C.phi h).trans (C.phi.apply_symm_apply z))⟩
  · intro hq ht p
    obtain ⟨r, hp⟩ := (hr hq ht).1 p
    obtain ⟨X, hX⟩ := prenormExistence hG θ L D r.val r.property
    exact ⟨r, hp, eval r p (ha r X hX p (hp.associated hX))⟩
  · intro hq ht
    exact C.phi.bijective.comp ((hr hq ht).2.comp e.symm.bijective)

end Langlands.Stabilization.Descent.PrenormParameters
