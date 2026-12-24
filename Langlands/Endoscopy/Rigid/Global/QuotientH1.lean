import Langlands.Endoscopy.Rigid.Global.InflationRestriction
import Langlands.Endoscopy.Rigid.Global.SectionSplitting

/-! # From global rigid classes to ordinary quotient classes

The vertical arrow from rigid cohomology in the diagram following (3.18)
of Kaletha, *Global rigid inner forms*, and its compatibility with localization.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois TwistedConjugacy StableOrbit

universe u w w' t t'

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}
  (E : PExtension ι) {G : Type w} [Group G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G]
  {Z : Subgroup G} {Q : Type t} [Group Q] [MulDistribMulAction Gal(AlgebraicClosure F/F) Q]
  (q : G →* Q) (hq : ∀ g ∈ Z, q g = 1)
  (hσ : ∀ (σ : Gal(AlgebraicClosure F/F)) g, q (σ • g) = σ • q g)

local notation "Γ" => Gal(AlgebraicClosure F/F)

omit [MulDistribMulAction Γ Q] in
include hq in
theorem quotient_eval (a : GlobalSection E) (z : RigidCocycle E G Z) (x : E.carrier) :
    q (z.val.val (a.s (E.proj x))) = q (z.val.val x) := by
  have h := congrArg q (a.evaluate z x)
  rw [map_mul, restrictCocycle_apply, hq _ (z.property.2 _), one_mul] at h
  exact h

/-- Descent through the projection after killing the band values. -/
def quotientCocycle (z : RigidCocycle E G Z) : Cocycle Γ Q :=
  let a := GlobalSection.ofExtension E
  ⟨fun σ => q (z.val.val (a.s σ)), fun σ τ => by
    have h := quotient_eval E q hq a z (a.s σ * a.s τ)
    rw [map_mul, a.proj, a.proj, z.val.property, E.smul_def, a.proj, map_mul, hσ] at h
    exact h⟩

theorem quotientCocycle_proj (z : RigidCocycle E G Z) (x : E.carrier) :
    (quotientCocycle E q hq hσ z).val (E.proj x) = q (z.val.val x) :=
  quotient_eval E q hq (GlobalSection.ofExtension E) z x

theorem quotientCocycle_section (a : GlobalSection E) (z : RigidCocycle E G Z) (σ : Γ) :
    (quotientCocycle E q hq hσ z).val σ = q (z.val.val (a.s σ)) := by
  simpa only [a.proj] using quotientCocycle_proj E q hq hσ z (a.s σ)

theorem locallyConstant_quotientCocycle (z : RigidCocycle E G Z) :
    IsLocallyConstant (quotientCocycle E q hq hσ z).val :=
  (z.property.1.comp_continuous (GlobalSection.ofExtension E).continuous).comp q

/-- The quotient map in the global rigid diagram for an equivariant map killing `Z`. -/
def toQuotientH1 : RigidH1 E G Z → LocallyConstantH1 Γ Q :=
  Quotient.lift (fun z => LocalDuality.lcClass (quotientCocycle E q hq hσ z)
    (locallyConstant_quotientCocycle E q hq hσ z)) (by
      rintro z t ⟨g, hg⟩
      apply Subtype.ext
      refine Quotient.sound ⟨q g, fun σ => ?_⟩
      obtain ⟨x, rfl⟩ := E.surjective_proj σ
      rw [quotientCocycle_proj, quotientCocycle_proj, hg, E.smul_def, map_mul, map_mul, map_inv, hσ])

theorem toQuotientH1_mk (z : RigidCocycle E G Z) :
    (toQuotientH1 E q hq hσ (RigidH1.mk E z)).val = Quotient.mk _ (quotientCocycle E q hq hσ z) :=
  rfl

theorem toQuotientH1_inflation (x : LocallyConstantH1 Γ G) :
    toQuotientH1 E q hq hσ (inflation E x) = LocalDuality.mapContinuousH1 q hσ x := by
  obtain ⟨c, hc, he⟩ := x.property
  apply Subtype.ext
  rw [inflation_eq E x c hc he, toQuotientH1_mk]
  change _ = LocalDuality.mapH1 q hσ x.val
  rw [← he]
  apply congrArg (Quotient.mk (cohomologySetoid Γ Q))
  apply Subtype.ext
  funext σ
  obtain ⟨x, rfl⟩ := E.surjective_proj σ
  rw [quotientCocycle_proj]
  rfl

theorem toQuotientH1_map {G' : Type w'} [Group G'] [MulDistribMulAction Γ G']
    {Q' : Type t'} [Group Q'] [MulDistribMulAction Γ Q'] {Z' : Subgroup G'}
    (q' : G' →* Q') (hq' : ∀ g ∈ Z', q' g = 1) (hσ' : ∀ (σ : Γ) g, q' (σ • g) = σ • q' g)
    (f : G →* G') (hf : ∀ (σ : Γ) g, f (σ • g) = σ • f g) (hfZ : ∀ g ∈ Z, f g ∈ Z')
    (r : Q →* Q') (hr : ∀ (σ : Γ) x, r (σ • x) = σ • r x)
    (comm : ∀ g, q' (f g) = r (q g)) (x : RigidH1 E G Z) :
    toQuotientH1 E q' hq' hσ' (RigidH1.map E f hf hfZ x) =
      LocalDuality.mapContinuousH1 r hr (toQuotientH1 E q hq hσ x) := by
  induction x using Quotient.inductionOn with
  | _ z =>
    apply Subtype.ext
    exact congrArg (Quotient.mk (cohomologySetoid Γ Q')) (show
      quotientCocycle E q' hq' hσ' (mapRigidCocycle E f hf hfZ z) =
        LocalDuality.mapCocycle r hr (quotientCocycle E q hq hσ z) from
      Subtype.ext (funext fun σ => comm (z.val.val ((GlobalSection.ofExtension E).s σ))))

variable {E} {v : Place F} {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}
  {H : Type w'} [Group H] [MulDistribMulAction Gal(AlgebraicClosure (Completion v)/Completion v) H]
  {R : Type t'} [Group R] [MulDistribMulAction Gal(AlgebraicClosure (Completion v)/Completion v) R]
  {D : Subgroup H} (L : LocalizingMap v E W) (f : CoefficientMap ι v Z D)
  (r : CoefficientMap ι v (⊥ : Subgroup Q) (⊥ : Subgroup R))

local notation "Γv" => Gal(AlgebraicClosure (Completion v)/Completion v)

theorem toQuotientH1_localization (qv : H →* R) (hv : ∀ h ∈ D, qv h = 1)
    (hvσ : ∀ (σ : Γv) h, qv (σ • h) = σ • qv h)
    (comm : ∀ g, qv (f.map g) = r.map (q g)) (x : RigidH1 E G Z) :
    Rigid.toQuotientH1 W qv hv hvσ (localization L f x) =
      (r.galoisLocalization (toQuotientH1 E q hq hσ x)).val := by
  induction x using Quotient.inductionOn with
  | _ z =>
    refine Eq.trans ?_ (r.galoisLocalization_eq _ _ (toQuotientH1_mk E q hq hσ z).symm).symm
    change Quotient.mk (cohomologySetoid Γv R)
      (Rigid.quotientCocycle W qv hv hvσ (localizeCocycle L f z)) = _
    apply congrArg (Quotient.mk (cohomologySetoid Γv R))
    apply Subtype.ext
    funext σ
    let w := Function.surjInv W.surjective_proj σ
    have hw : E.proj (L.map w) = decomp ι v σ := by
      rw [L.proj_map, show W.proj w = σ from Function.surjInv_eq W.surjective_proj σ]
    change qv (f.map (z.val.val (L.map w))) =
      r.map ((quotientCocycle E q hq hσ z).val (decomp ι v σ))
    rw [comm, ← hw, quotientCocycle_proj]

end Langlands.Endoscopy.Rigid.Global
