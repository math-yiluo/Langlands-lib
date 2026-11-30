import Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateProof

/-! # Naturality of the inertia-invariant Tate equivalence for homomorphisms -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.GroupScheme.Tate.PrimeAdic

variable (p : ℕ) [Fact p.Prime]
variable {S₁ : Scheme.{u}} {G₁ : Grp (Over S₁)} [IsCommMonObj G₁.X] {T₁ : Over S₁}
  {S₂ : Scheme.{v}} {G₂ : Grp (Over S₂)} [IsCommMonObj G₂.X] {T₂ : Over S₂}
  {S₃ : Scheme.{w}} {G₃ : Grp (Over S₃)} [IsCommMonObj G₃.X] {T₃ : Over S₃}

/-- The Tate map of a composite of point homomorphisms is the composite of the Tate maps. -/
lemma pointMap_comp (φ : (T₁ ⟶ G₁.X) →* (T₂ ⟶ G₂.X)) (ψ : (T₂ ⟶ G₂.X) →* (T₃ ⟶ G₃.X)) :
    pointMap p (ψ.comp φ) = (pointMap p ψ).comp (pointMap p φ) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  apply toSection_injective G₃ T₃ (p ^ n)
  rfl

/-- The rational Tate map of a composite of point homomorphisms is the composite of the
rational Tate maps. -/
lemma rationalPointMap_comp (φ : (T₁ ⟶ G₁.X) →* (T₂ ⟶ G₂.X))
    (ψ : (T₂ ⟶ G₂.X) →* (T₃ ⟶ G₃.X)) :
    rationalPointMap p (ψ.comp φ) = (rationalPointMap p ψ).comp (rationalPointMap p φ) := by
  simp only [rationalPointMap, pointMap_comp, LinearMap.baseChange_comp]

/-- On postcomposition with a homomorphism of group schemes, the Tate map of point groups is the
Tate map of the homomorphism. -/
lemma pointMap_postcompPoints {S : Scheme.{u}} (T : Over S) {G H : Grp (Over S)}
    [IsCommMonObj G.X] [IsCommMonObj H.X] (f : G ⟶ H) :
    pointMap p (GroupScheme.postcompPoints T f) = map T p f := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  apply toSection_injective H T (p ^ n)
  rfl

/-- On postcomposition with a homomorphism of group schemes, the rational Tate map of point
groups is the rational Tate map of the homomorphism. -/
lemma rationalPointMap_postcompPoints {S : Scheme.{u}} (T : Over S) {G H : Grp (Over S)}
    [IsCommMonObj G.X] [IsCommMonObj H.X] (f : G ⟶ H) :
    rationalPointMap p (GroupScheme.postcompPoints T f) = rationalMap T p f := by
  rw [rationalPointMap, pointMap_postcompPoints]
  rfl

end Langlands.GroupScheme.Tate.PrimeAdic

namespace Langlands.AbelianScheme.NeronModel

open GroupScheme NeronModelInfra
open GroupScheme.Tate.PrimeAdic (pointMap rationalPointMap rationalPointMap_comp
  rationalPointMap_postcompPoints)

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field L] [Algebra W L] [IsFractionRing W L]
  {A A' : AbelianScheme (Spec (CommRingCat.of L))} (N : NeronModel W L A) (N' : NeronModel W L A')

/-- Reduction of integral points to the geometric special fibre commutes with a homomorphism
of Néron models. -/
lemma specialPointsHom_naturality (F : N.group ⟶ N'.group) :
    (postcompPoints _ (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (geometricSpecialPoint W)).map F))).comp
        N.specialPointsHom =
      N'.specialPointsHom.comp (postcompPoints _ (CommGroupScheme.groupHom F)) := by
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.comp_apply, postcompPoints_apply, specialPointsHom_apply]
  apply (baseChangePointsEquiv (geometricSpecialPoint W) N'.group.toGrp
    (Over.mk (𝟙 _))).injective
  rw [MulEquiv.apply_symm_apply]
  rw [show ((CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (geometricSpecialPoint W)).map F)).hom.hom) =
      ((Over.pullback (geometricSpecialPoint W)).mapGrp.map
        (CommGroupScheme.groupHom F)).hom.hom from rfl]
  rw [baseChangePointsEquiv_comp, MulEquiv.apply_symm_apply, Category.assoc]

/-- Restriction of integral points to the generic fibre commutes with a homomorphism of Néron
models extending a homomorphism of the abelian varieties. -/
lemma genericPointsHom_naturality (f : A ⟶ A') (F : N.group ⟶ N'.group)
    (hF : AbelianScheme.commHom f ≫ N'.genericIso.hom =
      N.genericIso.hom ≫ (CommGroupScheme.baseChange (specGenericFibreInclusion W L)).map F) :
    (postcompPoints _ (AbelianScheme.groupHom f)).comp N.genericPointsHom =
      N'.genericPointsHom.comp (postcompPoints _ (CommGroupScheme.groupHom F)) := by
  have hF' : N.genericIso.inv ≫ AbelianScheme.commHom f =
      (CommGroupScheme.baseChange (specGenericFibreInclusion W L)).map F ≫ N'.genericIso.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hF, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hF'' : (CommGroupScheme.groupHom N.genericIso.inv).hom.hom ≫
        (AbelianScheme.groupHom f).hom.hom =
      ((Over.pullback (specGenericFibreInclusion W L)).mapGrp.map
          (CommGroupScheme.groupHom F)).hom.hom ≫
        (CommGroupScheme.groupHom N'.genericIso.inv).hom.hom :=
    congrArg (fun g => (CommGroupScheme.groupHom g).hom.hom) hF'
  apply MonoidHom.ext
  intro x
  change ((baseChangePointsEquiv (specGenericFibreInclusion W L) N.group.toGrp _).symm
      (genericBase ≫ x) ≫ (CommGroupScheme.groupHom N.genericIso.inv).hom.hom) ≫
        (AbelianScheme.groupHom f).hom.hom =
    (baseChangePointsEquiv (specGenericFibreInclusion W L) N'.group.toGrp _).symm
      (genericBase ≫ x ≫ (CommGroupScheme.groupHom F).hom.hom) ≫
        (CommGroupScheme.groupHom N'.genericIso.inv).hom.hom
  rw [Category.assoc, hF'', ← Category.assoc]
  congr 1
  apply (baseChangePointsEquiv (specGenericFibreInclusion W L) N'.group.toGrp _).injective
  rw [baseChangePointsEquiv_comp, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    Category.assoc]

variable {Ω : Type u} [Field Ω] (s : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L))

/-- Integral points restricted to a geometric generic point commute with a homomorphism of
Néron models extending a homomorphism of the abelian varieties. -/
lemma geometricPointsHom_naturality (f : A ⟶ A') (F : N.group ⟶ N'.group)
    (hF : AbelianScheme.commHom f ≫ N'.genericIso.hom =
      N.genericIso.hom ≫ (CommGroupScheme.baseChange (specGenericFibreInclusion W L)).map F) :
    (postcompPoints _ (AbelianScheme.groupHom f)).comp (N.geometricPointsHom s) =
      (N'.geometricPointsHom s).comp (postcompPoints _ (CommGroupScheme.groupHom F)) := by
  have h := genericPointsHom_naturality N N' f F hF
  apply MonoidHom.ext
  intro x
  have hx := congrArg (fun φ => φ x) h
  simp only [MonoidHom.comp_apply, postcompPoints_apply] at hx
  simp only [geometricPointsHom, MonoidHom.comp_apply, postcompPoints_apply,
    Tate.pointRestriction_apply, Category.assoc, hx]

/-- The rational Tate map of `geometricPointsHom` recovers a vector fixed by the whole étale
fundamental group of `Spec L` at `s` from its image under `fixedTateEquiv`. -/
lemma rationalPointMap_geometricPointsHom_fixedTateEquiv [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)))
    (v : Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu) :
    rationalPointMap ℓ (N.geometricPointsHom s) (N.fixedTateEquiv s ℓ hu v) =
      (v : Tate.PrimeAdic.Rational A (Over.mk s) ℓ) := by
  conv_rhs => rw [← (N.fixedTateEquiv s ℓ hu).symm_apply_apply v]
  rfl

/-- **Naturality of the fixed-part comparison** for homomorphisms. Let `f : A ⟶ A'` be a
homomorphism of abelian varieties over `L` and `F` a homomorphism of their Néron models whose
generic fibre is `f`. Let `v` and `v'` be vectors of the rational Tate modules of `A` and `A'`
fixed by the whole étale fundamental group of `Spec L` at `s`. If `v'` is the image of `v`, then
the comparison vector of `v'` is the image of that of `v` under the Tate map of `F`. Over a
strictly Henselian base these are exactly the inertia-fixed vectors. -/
lemma fixedTateEquiv_naturality [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)))
    (f : A ⟶ A') (F : N.group ⟶ N'.group)
    (hF : AbelianScheme.commHom f ≫ N'.genericIso.hom =
      N.genericIso.hom ≫ (CommGroupScheme.baseChange (specGenericFibreInclusion W L)).map F)
    (v : Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu)
    (v' : Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A' ℓ hu)
    (hv : (v' : Tate.PrimeAdic.Rational A' (Over.mk s) ℓ) =
      Tate.PrimeAdic.rationalMap (Over.mk s) ℓ f v) :
    N'.fixedTateEquiv s ℓ hu v' =
      rationalPointMap ℓ (postcompPoints _ (CommGroupScheme.groupHom F))
        (N.fixedTateEquiv s ℓ hu v) := by
  have hval : (v' : Tate.PrimeAdic.Rational A' (Over.mk s) ℓ) =
      rationalPointMap ℓ (N'.geometricPointsHom s)
        (rationalPointMap ℓ (postcompPoints _ (CommGroupScheme.groupHom F))
          (N.fixedTateEquiv s ℓ hu v)) := by
    rw [hv, ← LinearMap.comp_apply, ← rationalPointMap_comp,
      ← geometricPointsHom_naturality N N' s f F hF, rationalPointMap_comp,
      LinearMap.comp_apply, rationalPointMap_geometricPointsHom_fixedTateEquiv,
      rationalPointMap_postcompPoints]
  have hmem : rationalPointMap ℓ (N'.geometricPointsHom s)
      (rationalPointMap ℓ (postcompPoints _ (CommGroupScheme.groupHom F))
        (N.fixedTateEquiv s ℓ hu v)) ∈
      Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A' ℓ hu :=
    hval ▸ v'.property
  have hv' : v' = ⟨_, hmem⟩ := Subtype.ext hval
  rw [hv', fixedTateEquiv_apply]

variable [HenselianLocalRing W] [IsSepClosed (ResidueField W)]

/-- **Naturality of the inertia-invariant Tate equivalence** for homomorphisms (SGA 7 I,
IX 2.2.5). Let `f : A ⟶ A'` be a homomorphism of abelian varieties over `L`, `F` a homomorphism
of their Néron models whose generic fibre is `f`, and `φ : J ⟶ J'` a homomorphism of relative
identity components of the geometric special fibres compatible with the special fibre of `F`.
If an inertia-fixed vector `v'` of `A'` is the image of an inertia-fixed vector `v` of `A`
under the rational Tate map of `f`, then the image of `v'` in `V_ℓ(J')` is the image of that
of `v` under the rational Tate map of `φ`. -/
theorem inertiaInvariantTateEquiv_naturality [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : W))
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)))
    (f : A ⟶ A') (F : N.group ⟶ N'.group)
    (hF : AbelianScheme.commHom f ≫ N'.genericIso.hom =
      N.genericIso.hom ≫ (CommGroupScheme.baseChange (specGenericFibreInclusion W L)).map F)
    {J J' : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i))
    (i' : J' ⟶ N'.geometricSpecialFibre)
    (hi' : GroupScheme.IsRelativeIdentityComponent N'.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i'))
    (φ : J ⟶ J')
    (hφ : φ ≫ i' = i ≫ (CommGroupScheme.baseChange (geometricSpecialPoint W)).map F)
    (v : Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu)
    (v' : Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A' ℓ hu)
    (hv : (v' : Tate.PrimeAdic.Rational A' (Over.mk s) ℓ) =
      Tate.PrimeAdic.rationalMap (Over.mk s) ℓ f v) :
    GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom φ)
        (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi v) =
      N'.inertiaInvariantTateEquiv s ℓ hℓ hu i' hi' v' := by
  let k₀ : Over (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W)))) := Over.mk (𝟙 _)
  have hpost : (postcompPoints k₀ (CommGroupScheme.groupHom i')).comp
        (postcompPoints k₀ (CommGroupScheme.groupHom φ)) =
      (postcompPoints k₀ (CommGroupScheme.groupHom
          ((CommGroupScheme.baseChange (geometricSpecialPoint W)).map F))).comp
        (postcompPoints k₀ (CommGroupScheme.groupHom i)) := by
    apply MonoidHom.ext
    intro x
    have h := congrArg (fun g => (CommGroupScheme.groupHom g).hom.hom) hφ
    simp only [MonoidHom.comp_apply, postcompPoints_apply, Category.assoc]
    exact congrArg (fun g => x ≫ g) h
  have hL : N.identityComponentTateEquiv ℓ i hi (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi v) =
      N.specialTateEquiv ℓ hℓ (N.fixedTateEquiv s ℓ hu v) := by
    simp only [inertiaInvariantTateEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hR : N'.identityComponentTateEquiv ℓ i' hi'
        (N'.inertiaInvariantTateEquiv s ℓ hℓ hu i' hi' v') =
      N'.specialTateEquiv ℓ hℓ (N'.fixedTateEquiv s ℓ hu v') := by
    simp only [inertiaInvariantTateEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  apply (N'.identityComponentTateEquiv ℓ i' hi').injective
  rw [hR, identityComponentTateEquiv_apply, ← rationalPointMap_postcompPoints,
    ← LinearMap.comp_apply, ← rationalPointMap_comp, hpost, rationalPointMap_comp,
    LinearMap.comp_apply, ← identityComponentTateEquiv_apply N ℓ i hi, hL, specialTateEquiv_apply,
    specialTateEquiv_apply, fixedTateEquiv_naturality N N' s ℓ hu f F hF v v' hv,
    ← LinearMap.comp_apply, ← rationalPointMap_comp, specialPointsHom_naturality,
    rationalPointMap_comp, LinearMap.comp_apply]

end Langlands.AbelianScheme.NeronModel

namespace Langlands.AbelianScheme

/-- **Naturality of the inertia-invariant Tate equivalence** for homomorphisms, as a
proposition. Over a strictly Henselian discrete valuation ring `W` with fraction field `L`, let
`f : A ⟶ A'` be a homomorphism of abelian varieties over `L` with Néron models `N` and `N'`,
let `F : N.group ⟶ N'.group` be a homomorphism whose generic fibre is `f`, and let
`φ : J ⟶ J'` be a homomorphism of relative identity components of the geometric special fibres
compatible with the special fibre of `F`. Then the specialization isomorphisms
`NeronModel.inertiaInvariantTateEquiv` of `A` and `A'` intertwine the rational Tate maps of `f`
and `φ` on inertia-fixed vectors. -/
def NeronInertiaTateHomNaturalityStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A A' : AbelianScheme (Spec (.of L))) (N : NeronModel W L A) (N' : NeronModel W L A')
    (f : A ⟶ A') (F : N.group ⟶ N'.group),
    AbelianScheme.commHom f ≫ N'.genericIso.hom =
      N.genericIso.hom ≫
        (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W L)).map F →
    ∀ (J J' : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W)))))
      (i : J ⟶ N.geometricSpecialFibre)
      (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
        (CommGroupScheme.groupHom i))
      (i' : J' ⟶ N'.geometricSpecialFibre)
      (hi' : GroupScheme.IsRelativeIdentityComponent N'.geometricSpecialFibre.toGrp
        (CommGroupScheme.groupHom i'))
      (φ : J ⟶ J'),
      φ ≫ i' = i ≫ (CommGroupScheme.baseChange (geometricSpecialPoint W)).map F →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W))
      (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
      (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤)))
      (v : Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu)
      (v' : Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A' ℓ hu),
      (v' : Tate.PrimeAdic.Rational A' (Over.mk s) ℓ) =
          Tate.PrimeAdic.rationalMap (Over.mk s) ℓ f v →
        GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom φ)
            (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi v) =
          N'.inertiaInvariantTateEquiv s ℓ hℓ hu i' hi' v'

/-- The proposition `NeronInertiaTateHomNaturalityStatement` holds. -/
theorem neronInertiaTateHomNaturality : NeronInertiaTateHomNaturalityStatement.{u} := by
  intro W L _ _ _ _ _ _ _ _ A A' N N' f F hF J J' i hi i' hi' φ hφ ℓ _ hℓ Ω _ _ s hu v v' hv
  exact NeronModel.inertiaInvariantTateEquiv_naturality N N' s ℓ hℓ hu f F hF i hi i' hi' φ hφ
    v v' hv

end Langlands.AbelianScheme
