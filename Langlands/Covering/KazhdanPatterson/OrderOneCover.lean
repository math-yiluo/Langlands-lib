import Langlands.Covering.KazhdanPatterson.KPWeakEquivalence

/-! # The degree-one cover and its ordinary smooth representations -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
  (D : LocalSplitData (projection σ))

/-- In degree one the cover projection is a continuous group isomorphism. -/
def orderOneCoverEquiv :
    letI := D.topology
    σ.Extension ≃ₜ* GeneralLinear r F := by
  letI := D.topology
  have hinj : Function.Injective (projection σ) := fun x y h =>
    NormalizedTwoCocycle.Extension.ext (Subsingleton.elim x.left y.left) h
  let e := MulEquiv.ofBijective (projection σ) ⟨hinj, projection_surjective σ⟩
  exact
    { e with
      continuous_toFun := D.continuous_projection
      continuous_invFun :=
        (e.toEquiv.toHomeomorphOfContinuousOpen
          D.continuous_projection D.isOpenMap_projection).continuous_symm }

@[simp]
theorem orderOneCoverEquiv_apply (x : σ.Extension) :
    orderOneCoverEquiv σ D x = projection σ x := rfl

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))

/-- Transport a genuine representation of the degree-one cover to `GL_r(F)`
by pullback along the inverse projection. -/
def orderOneToLinear :
    KPGenuineSmoothRep.{v, u} σ D.topology ε ⥤ SmoothRep.{0, u, v} ℂ (GeneralLinear r F) :=
  letI := D.topology
  (genuineSmoothProperty (inl σ) ε).ι ⋙
    SmoothRep.pullbackFunctor (orderOneCoverEquiv σ D).symm

/-- Pull back an ordinary smooth representation along the degree-one
projection. The coefficient action is automatic for `rootsOfUnity 1 F`. -/
def orderOneFromLinear :
    SmoothRep.{0, u, v} ℂ (GeneralLinear r F) ⥤ KPGenuineSmoothRep.{v, u} σ D.topology ε :=
  letI := D.topology
  (genuineSmoothProperty (inl σ) ε).lift
    (SmoothRep.pullbackFunctor (orderOneCoverEquiv σ D))
    (fun V => GenuineSmoothRep.property_of_subsingleton (inl σ) ε
      (V.pullback (orderOneCoverEquiv σ D)))

/-- The two transports round-trip on linear objects by the identity on the
underlying vector space. -/
def orderOneLinearRoundTrip (X : SmoothRep.{0, u, v} ℂ (GeneralLinear r F)) :
    ((orderOneFromLinear σ D ε ⋙ orderOneToLinear σ D ε).obj X) ≅ X := by
  letI := D.topology
  let e := orderOneCoverEquiv σ D
  let Y := (orderOneFromLinear σ D ε ⋙ orderOneToLinear σ D ε).obj X
  have h : Y.representation = X.representation := by
    ext g x
    change X.representation (e (e.symm g)) x = X.representation g x
    rw [e.apply_symm_apply]
  exact SmoothRep.mkIso (equivOfRepresentationEq h)

/-- The corresponding round-trip isomorphism on genuine objects. -/
def orderOneGenuineRoundTrip (X : KPGenuineSmoothRep.{v, u} σ D.topology ε) :
    letI := D.topology
    ((orderOneToLinear σ D ε ⋙ orderOneFromLinear σ D ε).obj X) ≅ X := by
  letI := D.topology
  let e := orderOneCoverEquiv σ D
  let Y := (orderOneToLinear σ D ε ⋙ orderOneFromLinear σ D ε).obj X
  have h : Y.obj.representation = X.obj.representation := by
    ext g x
    change X.obj.representation (e.symm (e g)) x = X.obj.representation g x
    rw [e.symm_apply_apply]
  exact ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq h))

/-- The weak equivalence relation of Definition 4.2 reduces to isomorphism
in degree one. -/
theorem isKPWeaklyEquivalent_one_iff
    (X Y : KPGenuineSmoothRep.{v, u} σ D.topology ε) :
    letI := D.topology
    IsKPWeaklyEquivalent (inl σ) (projection σ) D.continuous_projection (projection_inl σ)
      1 (by simp) ε X Y ↔ Nonempty (X ≅ Y) := by
  let := D.topology
  constructor
  · rintro ⟨χ, hχ, ⟨e⟩⟩
    have htrivial : χ = 1 := by
      ext x
      simpa using hχ x
    subst χ
    have hrep : Langlands.twist (kpDeterminantCharacter (projection σ) 1) X.obj.representation =
        X.obj.representation := by
      ext g v
      simp [Langlands.twist]
    let T := (kpDeterminantTwist (inl σ) (projection σ) D.continuous_projection
      (projection_inl σ) 1 (by simp) ε 1 hχ).obj X
    have i : T.obj ≅ X.obj := SmoothRep.mkIso (equivOfRepresentationEq hrep)
    exact ⟨(ObjectProperty.isoMk _ i).symm ≪≫ e⟩
  · rintro ⟨e⟩
    exact isKPWeaklyEquivalent_of_iso (inl σ) (projection σ) D.continuous_projection
      (projection_inl σ) 1 (by simp) ε e

end Langlands.KazhdanPatterson
