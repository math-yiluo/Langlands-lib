import Langlands.Endoscopy.LocalDuality.CocenterInvariant
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.Derived.KernelAnnihilation
import Langlands.GroupScheme.HomDescent
import Langlands.GroupScheme.AlgebraicFundamentalGroupFunctorProof
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Torus tests characterize the local invariant

This file proves `CocenterInvariantStatement`. Let `H` be a connected reductive group
over a nonarchimedean local field whose derived subgroup is simply connected, and let
`q : H → T₀` be its quotient by the derived subgroup, a torus. Given local duality for
tori and its naturality, the torus comparison of fundamental groups, the bijectivity
of `q` on torsion coinvariants and the injectivity of `q` on first cohomology, the
invariant of a class `x` is the unique `a` with
`reductiveClassesMap q a = torusToReductive (d₀ (q_* x))`, where `d₀` is the class
map of `T₀`. Every other torus test reduces to this one because every morphism from
`H` to a torus factors through `q` (fpqc descent of homomorphisms) and the torus class
maps are natural (`torusClass_naturality`). -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Representation Multiplicative
open scoped _root_.CategoryTheory.MonObj

universe u v w

set_option backward.isDefEq.respectTransparency false

section Algebra

/-- Complex characters separate the elements of a finite commutative group. -/
theorem eq_of_forall_character_eq {A : Type v} [CommGroup A] [Finite A] {a b : A}
    (h : ∀ χ : A →* ℂˣ, χ a = χ b) : a = b := by
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  exact (CommGroup.forall_apply_eq_apply_iff A).mp h

variable {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M] {N : Type w} [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}

/-- The inverse of a bijective intertwining map is intertwining. -/
def intertwiningInverse (f : IntertwiningMap ρ τ) (hf : Function.Bijective f) :
    IntertwiningMap τ ρ :=
  { toLinearMap := (LinearEquiv.ofBijective f.toLinearMap hf).symm.toLinearMap
    isIntertwining' := fun σ => LinearMap.ext fun y => hf.1 (by
      have h : ∀ z, f ((LinearEquiv.ofBijective f.toLinearMap hf).symm z) = z := fun z =>
        (LinearEquiv.ofBijective f.toLinearMap hf).apply_symm_apply z
      change f ((LinearEquiv.ofBijective f.toLinearMap hf).symm (τ σ y)) =
        f (ρ σ ((LinearEquiv.ofBijective f.toLinearMap hf).symm y))
      rw [h, f.isIntertwining, h]) }

/-- A bijective intertwining map induces an injective map on coinvariants. -/
theorem coinvariantsMap_injective (f : IntertwiningMap ρ τ) (hf : Function.Bijective f) :
    Function.Injective (Coinvariants.map ρ τ f) := by
  have hgf : ∀ x, Coinvariants.map τ ρ (intertwiningInverse f hf)
      (Coinvariants.map ρ τ f x) = x := by
    intro x
    obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective ρ x
    rw [Coinvariants.map_mk, Coinvariants.map_mk]
    exact congrArg (Coinvariants.mk ρ)
      ((LinearEquiv.ofBijective f.toLinearMap hf).symm_apply_apply y)
  intro x y h
  rw [← hgf x, ← hgf y, h]

end Algebra

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- The covariant map on torsion coinvariants preserves composition. -/
theorem reductiveClassesMap_comp {G H J : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) (hJ : IsConnectedReductive J)
    (f : G ⟶ H) (g : H ⟶ J) (a : ReductiveClasses F K G hG) :
    reductiveClassesMap F K hG hJ (f ≫ g) a =
      reductiveClassesMap F K hH hJ g (reductiveClassesMap F K hG hH f a) := by
  obtain ⟨y, hy⟩ := Coinvariants.mk_surjective _ a.toAdd.val
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change Coinvariants.map _ _ _ a.toAdd.val =
    Coinvariants.map _ _ _ (Coinvariants.map _ _ _ a.toAdd.val)
  rw [← hy]
  change Coinvariants.mk _ (fundamentalGroupMap F K G J hG hJ (f ≫ g) y) =
    Coinvariants.mk _ (fundamentalGroupMap F K H J hH hJ g (fundamentalGroupMap F K G H hG hH f y))
  exact congrArg (Coinvariants.mk _) (LinearMap.congr_fun
    ((algebraicFundamentalGroupFunctor F K).2 G H J hG hH hJ _ _ _ f g) y).symm

omit [IsSepClosure F K] in
/-- Cohomology classes are pushed forward compatibly along a composite ending in a
morphism of tori. -/
theorem schemeH1Map_comp_groupHom {H : GroupScheme (Spec (CommRingCat.of F))}
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} (q : H ⟶ T.toGrp) (g : T ⟶ U)
    (x : SchemeH1 F K H) :
    schemeH1Map F K (q ≫ CommGroupScheme.groupHom g) x =
      torusH1Map F K g (schemeH1Map F K q x) := by
  obtain ⟨c, z, hz, rfl⟩ := x
  apply Subtype.ext
  change Quotient.mk _ (mapCocycle _ _ z) = Quotient.mk _ (mapCocycle _ _ (mapCocycle _ _ z))
  congr 1

/-- Every homomorphism from a connected reductive group to a torus factors through
a torus quotient by the derived subgroup. -/
theorem exists_factor_cocenterQuotient {H D : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) {dd : D ⟶ H} (hd : IsDerivedSubgroup dd)
    {T0 : CommGroupScheme (Spec (CommRingCat.of F))} (q : H ⟶ T0.toGrp)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range dd) q) (hT0 : IsTorus T0.toGrp)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsTorus T.toGrp) (q' : H ⟶ T.toGrp) :
    ∃ g : T0 ⟶ T, q ≫ CommGroupScheme.groupHom g = q' := by
  let : Flat q.hom.hom.left := hq.1
  let : Surjective q.hom.hom.left := hq.2.1
  let : IsAffineHom H.X.hom := hH.isAffineHom
  let : IsAffineHom T0.X.hom := hT0.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : IsAffineHom T.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let : IsAffine T0.X.left := isAffine_of_isAffineHom T0.X.hom
  have hk : IsDerivedSubgroup (kernelι q) :=
    ⟨by
      change IsClosedImmersion (kernelι q).hom.hom.left
      infer_instance, hq.2.2.2.trans hd.2⟩
  have hk' : kernelι q ≫ q' = 0 := hk.comp_eq_one q'
  exact ⟨Additive.ofMul (FpqcHomDescent.hom q q' hk'), FpqcHomDescent.fac q q' hk'⟩

section Duality

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Every character of the torsion coinvariants of a torus is evaluation at a fixed
dual point, as follows from the two duality isomorphisms. -/
theorem torsionRestriction_surjective_of_duality (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (d : TorusH1 F K T ≃* TorusClasses F K T) (hd : IsTorusClassMap F K T d)
    (e : Components (torusAction F K T) ≃* (TorusH1 F K T →* ℂˣ))
    (he : IsTorusDuality F K T e) (χ : TorusClasses F K T →* ℂˣ) :
    ∃ κ, torsionRestriction (torusAction F K T) κ = χ := by
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_surjective (e.symm (χ.comp d.toMonoidHom))
  refine ⟨κ, MonoidHom.ext fun z => ?_⟩
  obtain ⟨y, rfl⟩ := d.surjective z
  have h : torsionRestriction (torusAction F K T) κ (d y) =
      e (component (torusAction F K T) κ) y := (hd κ y _).2 ((he κ y _).1 rfl)
  rw [h]
  change e (QuotientGroup.mk κ) y = χ (d y)
  rw [hκ, MulEquiv.apply_symm_apply]
  rfl

/-- The class maps of tori are compatible with the covariant maps on torsion
coinvariants of fundamental groups. -/
theorem torusClass_naturality (hDual : TorusDualityStatement.{u})
    (hFund : TorusFundamentalStatement.{u}) (T U : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (f : T ⟶ U)
    (dT : TorusH1 F K T ≃* TorusClasses F K T) (hdT : IsTorusClassMap F K T dT)
    (dU : TorusH1 F K U ≃* TorusClasses F K U) (hdU : IsTorusClassMap F K U dU)
    (y : TorusH1 F K T) :
    reductiveClassesMap F K hT.isConnectedReductive_of_fieldSplitting
        hU.isConnectedReductive_of_fieldSplitting (CommGroupScheme.groupHom f)
        (torusToReductive F K T hT (dT y)) =
      torusToReductive F K U hU (dU (torusH1Map F K f y)) := by
  obtain ⟨⟨-, -, -, eT, heT, -⟩, -⟩ := hDual F K T hT
  obtain ⟨⟨hfinU, -, -, eU, heU, -⟩, -⟩ := hDual F K U hU
  obtain ⟨p, hp, -⟩ := (hDual F K T hT).2 U hU f
  obtain ⟨w, hw⟩ := (hFund F K U hU).2.1.2 (reductiveClassesMap F K
    hT.isConnectedReductive_of_fieldSplitting hU.isConnectedReductive_of_fieldSplitting
    (CommGroupScheme.groupHom f) (torusToReductive F K T hT (dT y)))
  rw [← hw]
  congr 1
  symm
  have : Finite (TorusClasses F K U) := Finite.of_equiv _ dU.toEquiv
  apply eq_of_forall_character_eq
  intro χ
  obtain ⟨κU, rfl⟩ := torsionRestriction_surjective_of_duality F K U dU hdU eU heU χ
  obtain ⟨κ, hpull, hcomp⟩ := hp.1 κU
  have h1 : torsionRestriction (torusAction F K U) κU (dU (torusH1Map F K f y)) =
      eU (component _ κU) (torusH1Map F K f y) := (hdU κU _ _).2 ((heU κU _ _).1 rfl)
  have h2 : eU (component _ κU) (torusH1Map F K f y) = eT (component _ κ) y := by
    rw [← hcomp, hp.2 eT eU heT heU]
    rfl
  have h3 : torsionRestriction (torusAction F K T) κ (dT y) = eT (component _ κ) y :=
    (hdT κ _ _).2 ((heT κ _ _).1 rfl)
  rw [h1, h2, ← h3]
  obtain ⟨ν, hν⟩ := Coinvariants.mk_surjective (torusAction F K T) (dT y).toAdd.val
  obtain ⟨m₀, hm₀⟩ := Coinvariants.mk_surjective (torusAction F K U) w.toAdd.val
  have key : Coinvariants.mk (torusAction F K U) m₀ = Coinvariants.mk (torusAction F K U)
      (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f) := by
    apply coinvariantsMap_injective (torusToFundamental F K U hU) (hFund F K U hU).1
    rw [Coinvariants.map_mk, Coinvariants.map_mk]
    have hfac := (hFund F K T hT).2.2 U.toGrp hU.isConnectedReductive_of_fieldSplitting
      (wholeTorusChoice F U hU) f ν
    rw [show (wholeTorusChoice F U hU).inclusion = 𝟙 _ from rfl, Category.comp_id] at hfac
    have hw' := congrArg (fun r => r.toAdd.val) hw
    change Coinvariants.map _ _ (torusToFundamental F K U hU) w.toAdd.val =
      Coinvariants.map _ _ _ (Coinvariants.map _ _ (torusToFundamental F K T hT)
        (dT y).toAdd.val) at hw'
    rw [← hm₀, ← hν, Coinvariants.map_mk, Coinvariants.map_mk, Coinvariants.map_mk] at hw'
    rw [hw']
    exact congrArg (Coinvariants.mk _) hfac
  change onCoinvariants _ κ (ofAdd (dT y).toAdd.val) = onCoinvariants _ κU (ofAdd w.toAdd.val)
  rw [← hν, ← hm₀, key]
  exact hpull ν

end Duality

/-- For groups with simply connected derived group the torus tests give a unique
invariant and distinguish cohomology classes. -/
theorem cocenterInvariant : CocenterInvariantStatement.{u} := by
  intro hDual hFund hClasses hLocal hH1 F K _ _ _ _ _ _ _ H hH hsc
  obtain ⟨D, dd, hd, hD⟩ := hsc
  obtain ⟨T0, q, -, hq, hT0, -⟩ := cocenterQuotientExistence F H D dd hH hd
  have hCC := hClasses hFund F K H D hH dd hd hD T0 hT0 q hq
  have hInj := hH1 hLocal F K H D dd hH hd hD T0 hT0 q hq
  obtain ⟨d0, hd0, -⟩ := (hDual F K T0 hT0).1.2.2.1
  have hTest : ∀ x a, reductiveClassesMap F K hH hT0.isConnectedReductive_of_fieldSplitting q a =
      torusToReductive F K T0 hT0 (d0 (schemeH1Map F K q x)) →
      HasCocenterInvariant F K H hH x a := by
    intro x a ha T hT q' d hdc
    obtain ⟨g, rfl⟩ := exists_factor_cocenterQuotient F hH hd q hq hT0 hT q'
    rw [reductiveClassesMap_comp F K hH hT0.isConnectedReductive_of_fieldSplitting
      hT.isConnectedReductive_of_fieldSplitting q (CommGroupScheme.groupHom g) a, ha,
      torusClass_naturality F K hDual hFund T0 T hT0 hT g d0 hd0 d hdc,
      schemeH1Map_comp_groupHom]
  refine ⟨fun x => ?_, fun x y a hx hy => ?_⟩
  · obtain ⟨a, ha⟩ := hCC.2.2 (torusToReductive F K T0 hT0 (d0 (schemeH1Map F K q x)))
    refine ⟨a, hTest x a ha, fun b hb => hCC.2.1 ?_⟩
    rw [ha]
    exact hb T0 hT0 q d0 hd0
  · apply hInj
    apply d0.injective
    apply (hFund F K T0 hT0).2.1.1
    rw [← hx T0 hT0 q d0 hd0, ← hy T0 hT0 q d0 hd0]

end Langlands.Endoscopy.LocalDuality
