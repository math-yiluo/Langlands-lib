import Langlands.Correspondence.Laumon.KummerConstantMap
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.ExtendOverInertia
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.Gluing
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.Connected
import WeilConjectures.AlgebraicGeometry.Regular

/-!
# Extending covers of the punctured line over the origin

A connected finite étale cover of `𝔾_m` over a perfect field `k'` extends to a finite étale
cover of the affine line when the inertia group at the origin acts trivially on its generic
geometric fibre.
This is the step of Katz (1986), (1.3.2), p. 75, and of the proof of (1.4.1), p. 77, in which the
inverse image of a covering under the Kummer and constant-extension map is extended across `0`.
This module specializes weil-conjectures's
`Scheme.FiniteEtale.exists_pullback_toOpen_iso_of_forall_inertia` to the open immersion
`gmToSpecPolynomial k' : 𝔾_m → Spec k'[X]`, in a form that does not mention the function field of
the scheme: the separably closed field `Ω` is given with a ring homomorphism `k'[X] → Ω`, the
evaluation at a unit `ϖ` over `c : k' → Ω`, and the inertia group is described by a maximal
ideal of the integral closure of the image of `k'[X]` in `Ω`
(`exists_pullback_gmToSpecPolynomial_iso`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

variable (k' : Type u) [Field k']

/-- The open immersion `𝔾_m → Spec k'[X]`: the inclusion into the affine line followed by
weil-conjectures's identification of the affine line with `Spec k'[X]`. -/
def gmToSpecPolynomial : (gmOpen k' : Scheme.{u}) ⟶ Spec (.of k'[X]) :=
  (gmOpen k').ι ≫ (affineLine.isoSpecPolynomial k').hom

instance isOpenImmersion_gmToSpecPolynomial : IsOpenImmersion (gmToSpecPolynomial k') := by
  unfold gmToSpecPolynomial
  infer_instance

variable {k'}

/-- The morphism `Spec A → 𝔾_m` attached to `ψ : k' → A` and a unit `a`, followed by
`𝔾_m → Spec k'[X]`, is `Spec` of the evaluation `k'[X] → A` at `a`. -/
theorem gmSpecHom_comp_gmToSpecPolynomial {A : Type u} [CommRing A] (ψ : k' →+* A) (a : Aˣ) :
    gmSpecHom ψ a ≫ gmToSpecPolynomial k' =
      Spec.map (CommRingCat.ofHom (eval₂RingHom ψ (a : A))) := by
  rw [gmToSpecPolynomial, ← Category.assoc, ← Iso.eq_comp_inv]
  apply AffineSpace.hom_ext
  · rw [Category.assoc, Category.assoc, affineLine.isoSpecPolynomial_inv_over, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    refine (gmSpecHom_comp_gmStructure _ _).trans ?_
    congr 2
    ext c
    simp
  · intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply]
    change (gmSpecHom ψ a).appTop (gmCoordinate k') =
      (Spec.map (CommRingCat.ofHom (eval₂RingHom ψ (a : A)))).appTop
        ((affineLine.isoSpecPolynomial k').inv.appTop (lineCoordinate k'))
    rw [lineCoordinate_pullback_isoSpecPolynomial_inv, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply, gmSpecHom_appTop_gmCoordinate]
    congr 1
    simp

variable (k')

/-- The image of `𝔾_m` in `Spec k'[X]` is the basic open of the variable. -/
theorem opensRange_gmToSpecPolynomial :
    (gmToSpecPolynomial k').opensRange =
      (Spec (.of k'[X])).basicOpen ((Scheme.ΓSpecIso (.of k'[X])).inv X) := by
  ext x
  rw [basicOpen_eq_of_affine]
  constructor
  · rintro ⟨y, rfl⟩
    have h1 : (affineLine.isoSpecPolynomial k').inv ((gmToSpecPolynomial k') y) =
        (gmOpen k').ι y := by
      rw [gmToSpecPolynomial, ← Scheme.Hom.comp_apply, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have h2 : (gmOpen k').ι y ∈ gmOpen k' := by
      have : (gmOpen k').ι y ∈ Set.range (gmOpen k').ι := ⟨y, rfl⟩
      rwa [Scheme.Opens.range_ι] at this
    rw [← h1] at h2
    exact (affineLine.isoSpecPolynomial_inv_mem_basicOpen_iff k' _).mp h2
  · intro hx
    have h : (affineLine.isoSpecPolynomial k').inv x ∈ gmOpen k' :=
      (affineLine.isoSpecPolynomial_inv_mem_basicOpen_iff k' x).mpr hx
    have h' : (affineLine.isoSpecPolynomial k').inv x ∈ Set.range (gmOpen k').ι := by
      rw [Scheme.Opens.range_ι]
      exact h
    obtain ⟨y, hy⟩ := h'
    refine ⟨y, ?_⟩
    rw [gmToSpecPolynomial, Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl

section Integral

/-- An element is integral for a ring homomorphism `f : A → Ω` if and only if it is integral over
the range of `f`. -/
theorem isIntegralElem_iff_isIntegral_range {A Ω : Type*} [CommRing A] [CommRing Ω] (f : A →+* Ω)
    (x : Ω) : f.IsIntegralElem x ↔ IsIntegral f.range x := by
  constructor
  · rintro ⟨p, hp, hx⟩
    refine ⟨p.map f.rangeRestrict, hp.map _, ?_⟩
    rw [eval₂_map]
    exact hx
  · rintro ⟨p, hp, hx⟩
    by_cases hnt : Nontrivial f.range
    · obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic
        (mem_lifts_of_surjective f.rangeRestrict_surjective p) hp
      refine ⟨q, hqm, ?_⟩
      rw [← hq, eval₂_map] at hx
      exact hx
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have h01 : (0 : Ω) = 1 := congrArg Subtype.val (Subsingleton.elim (0 : f.range) 1)
      refine ⟨1, monic_one, ?_⟩
      rw [eval₂_one, ← h01]

end Integral

local notation "𝕊" => Spec (CommRingCat.of k'[X])

open Scheme.FiniteEtale in
/-- **Extension over the origin.** Let `k'` be a perfect field, `Ω` a separably closed field and
`φ : k'[X] → Ω` the evaluation at a unit `ϖ` over `c : k' → Ω`, injective and such that every
element of `Ω` is a root of a polynomial over `k'[X]` whose image over `Ω` is separable. Let `P`
be a maximal ideal of the integral closure of the range of `φ` in `Ω` containing `ϖ`, and `Z` a
connected finite étale cover of `𝔾_m`. Suppose that every ring automorphism `σ` of `Ω` that
fixes the range of `φ` and satisfies `σ b - b ∈ P` for every `b` in the integral closure fixes
the points of the fibre of `Z` at the geometric point `Spec Ω → 𝔾_m` attached to `c` and `ϖ`.
Then `Z` is isomorphic to the pullback of a finite étale cover of `Spec k'[X]`. -/
theorem exists_pullback_gmToSpecPolynomial_iso [PerfectField k'] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (c : k' →+* Ω) (ϖ : Ωˣ)
    (hinj : Function.Injective (eval₂RingHom c (ϖ : Ω)))
    (hsep : ∀ x : Ω, ∃ f : k'[X][X], (f.map (eval₂RingHom c (ϖ : Ω))).Separable ∧
      eval₂ (eval₂RingHom c (ϖ : Ω)) x f = 0)
    (P : Ideal (integralClosure (eval₂RingHom c (ϖ : Ω)).range Ω)) [P.IsMaximal]
    (hP : ∃ b ∈ P, (b : Ω) = ϖ)
    (Z : (gmOpen k' : Scheme.{u}).FiniteEtale) [PreGaloisCategory.IsConnected Z]
    (hZ : ∀ σ : Ω ≃+* Ω, (∀ a, σ (eval₂RingHom c (ϖ : Ω) a) = eval₂RingHom c (ϖ : Ω) a) →
      (∀ b : integralClosure (eval₂RingHom c (ϖ : Ω)).range Ω, ∃ d ∈ P, (d : Ω) = σ b - b) →
      ∀ t : (fiber (gmSpecHom c ϖ)).obj Z,
        Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ t.left = t.left) :
    ∃ Z' : (Spec (.of k'[X])).FiniteEtale,
      Nonempty ((pullback (gmToSpecPolynomial k')).obj Z' ≅ Z) := by
  classical
  let φ : k'[X] →+* Ω := eval₂RingHom c (ϖ : Ω)
  let γ : Γ(𝕊, ⊤) ≃+* k'[X] := (Scheme.ΓSpecIso (.of k'[X])).commRingCatIsoToRingEquiv
  let algΓ : Algebra Γ(𝕊, ⊤) Ω := (φ.comp γ.toRingHom).toAlgebra
  have hΓinj : Function.Injective (algebraMap Γ(𝕊, ⊤) Ω) := hinj.comp γ.injective
  have hW : IsAffineOpen (⊤ : (𝕊).Opens) := isAffineOpen_top 𝕊
  have hne : Nonempty (⊤ : (𝕊).Opens) := ⟨⟨gmToSpecPolynomial k' (Classical.arbitrary _), trivial⟩⟩
  have hfr : IsFractionRing Γ(𝕊, ⊤) (𝕊).functionField :=
    functionField_isFractionRing_of_isAffineOpen 𝕊 ⊤ hW
  let algF : Algebra (𝕊).functionField Ω := (IsFractionRing.lift hΓinj).toAlgebra
  have htower : IsScalarTower Γ(𝕊, ⊤) (𝕊).functionField Ω :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hΓinj x).symm
  have halgΓ : ∀ g : Γ(𝕊, ⊤), algebraMap Γ(𝕊, ⊤) Ω g = φ (γ g) := fun _ => rfl
  -- `Ω` is Galois over the function field
  have hsepF : ∀ x : Ω, IsSeparable (𝕊).functionField x := by
    intro x
    obtain ⟨f, hf, hx⟩ := hsep x
    let g : (𝕊).functionField[X] :=
      f.map ((algebraMap Γ(𝕊, ⊤) (𝕊).functionField).comp γ.symm.toRingHom)
    have hmap : g.map (algebraMap (𝕊).functionField Ω) = f.map φ := by
      rw [Polynomial.map_map]
      congr 1
      refine RingHom.ext fun a => ?_
      change algebraMap (𝕊).functionField Ω (algebraMap Γ(𝕊, ⊤) (𝕊).functionField (γ.symm a)) =
        φ a
      rw [← IsScalarTower.algebraMap_apply, halgΓ, RingEquiv.apply_symm_apply]
    have hgsep : g.Separable := (Polynomial.separable_map _).mp (hmap ▸ hf)
    have hgx : Polynomial.aeval x g = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap, Polynomial.eval_map]
      exact hx
    exact hgsep.of_dvd (minpoly.dvd _ x hgx)
  have hint : Algebra.IsSeparable (𝕊).functionField Ω := ⟨hsepF⟩
  have hgal : IsGalois (𝕊).functionField Ω := by
    have : IsSepClosure (𝕊).functionField Ω := ⟨inferInstance, hint⟩
    exact IsSepClosure.isGalois
  -- the ring of functions is a principal ideal domain
  have hpid : IsPrincipalIdealRing Γ(𝕊, ⊤) :=
    IsPrincipalIdealRing.of_surjective γ.symm.toRingHom γ.symm.surjective
  have hded : IsDedekindDomain Γ(𝕊, ⊤) := inferInstance
  let ϖS : Γ(𝕊, ⊤) := (Scheme.ΓSpecIso (.of k'[X])).inv X
  have hγϖ : γ ϖS = X := γ.apply_symm_apply X
  have hϖS0 : ϖS ≠ 0 := fun h => X_ne_zero (R := k') (by rw [← hγϖ, h, map_zero])
  have hirr : Irreducible ϖS := (MulEquiv.irreducible_iff γ.toMulEquiv).mp
    (by change Irreducible (γ ϖS); rw [hγϖ]; exact irreducible_X)
  let m : Ideal Γ(𝕊, ⊤) := Ideal.span {ϖS}
  have hm : m.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  have hϖm : ∀ p : Ideal Γ(𝕊, ⊤), p.IsPrime → ϖS ∈ p → p = m := fun p hp hmem =>
    (hm.eq_of_le hp.ne_top ((Ideal.span_singleton_le_iff_mem p).mpr hmem)).symm
  -- the residue field at the origin is `k'`
  have hperf : PerfectField m.ResidueField := by
    let ρ : k' →+* m.ResidueField :=
      (algebraMap Γ(𝕊, ⊤) m.ResidueField).comp (γ.symm.toRingHom.comp C)
    let _ : Algebra k' m.ResidueField := ρ.toAlgebra
    have hsurj : Function.Surjective (algebraMap k' m.ResidueField) := by
      intro y
      obtain ⟨g, rfl⟩ := m.algebraMap_residueField_surjective y
      refine ⟨(γ g).coeff 0, ?_⟩
      change algebraMap Γ(𝕊, ⊤) m.ResidueField (γ.symm (C ((γ g).coeff 0))) = _
      have hg : g = γ.symm (C ((γ g).coeff 0)) + γ.symm ((γ g).divX) * ϖS := by
        apply γ.injective
        rw [map_add, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hγϖ,
          add_comm]
        exact (Polynomial.divX_mul_X_add (γ g)).symm
      conv_rhs => rw [hg]
      rw [map_add, map_mul, (Ideal.algebraMap_residueField_eq_zero (I := m)).mpr
        (Ideal.mem_span_singleton_self ϖS), mul_zero, add_zero]
    have : Algebra.IsAlgebraic k' m.ResidueField :=
      ⟨fun y => by obtain ⟨a, rfl⟩ := hsurj y; exact isAlgebraic_algebraMap a⟩
    exact Algebra.IsAlgebraic.perfectField (K := k')
  -- the maximal ideal of the integral closure
  have hiff : ∀ x : Ω, IsIntegral Γ(𝕊, ⊤) x ↔ IsIntegral φ.range x := by
    intro x
    rw [← isIntegralElem_iff_isIntegral_range φ x]
    constructor
    · rintro ⟨q, hq, hx⟩
      refine ⟨q.map γ.toRingHom, hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hx
    · rintro ⟨q, hq, hx⟩
      refine ⟨q.map γ.symm.toRingHom, hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have : (algebraMap Γ(𝕊, ⊤) Ω).comp γ.symm.toRingHom = φ :=
        RingHom.ext fun a => by
          change φ (γ (γ.symm a)) = φ a
          rw [RingEquiv.apply_symm_apply]
      rw [this]
      exact hx
  let θ : integralClosure Γ(𝕊, ⊤) Ω →+* integralClosure φ.range Ω :=
    { toFun := fun x => ⟨x, (hiff x).mp x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hθ : Function.Surjective θ := fun b => ⟨⟨b, (hiff b).mpr b.2⟩, rfl⟩
  let Q : Ideal (integralClosure Γ(𝕊, ⊤) Ω) := P.comap θ
  have hQmax : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective θ hθ
  have hQover : Q.LiesOver m := by
    refine ⟨?_⟩
    have hmem : ϖS ∈ Q.under Γ(𝕊, ⊤) := by
      obtain ⟨b, hbP, hb⟩ := hP
      change θ (algebraMap Γ(𝕊, ⊤) (integralClosure Γ(𝕊, ⊤) Ω) ϖS) ∈ P
      have : θ (algebraMap Γ(𝕊, ⊤) (integralClosure Γ(𝕊, ⊤) Ω) ϖS) = b := by
        apply Subtype.ext
        rw [hb]
        change φ (γ ϖS) = _
        rw [hγϖ]
        exact eval₂_X _ _
      rw [this]
      exact hbP
    exact (hϖm _ (Ideal.IsPrime.under Γ(𝕊, ⊤) Q) hmem).symm
  have hWU : (gmToSpecPolynomial k').opensRange ⊓ ⊤ = (𝕊).basicOpen ϖS := by
    rw [inf_top_eq]
    exact opensRange_gmToSpecPolynomial k'
  -- `Z` is integral, being connected and smooth over `k'`
  have : ConnectedSpace Z.obj.left := connectedSpace_of_isConnected Z
  have : Etale Z.obj.hom := Z.obj.prop
  let qZ : Z.obj.left ⟶ Spec (.of k') := Z.obj.hom ≫ gmStructure k'
  have : Smooth qZ := inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian qZ
  have := IsRegular.of_smooth qZ
  have hZint : IsIntegral Z.obj.left := IsRegular.isIntegral _
  -- the generic geometric point is the point attached to `c` and `ϖ`
  have hpt : pointOfAlgebra Ω (genericPointLift (gmToSpecPolynomial k')) = gmSpecHom c ϖ := by
    rw [← cancel_mono (gmToSpecPolynomial k'), gmSpecHom_comp_gmToSpecPolynomial, pointOfAlgebra,
      Category.assoc, genericPointLift_comp, hW.fromSpecFunctionField_eq,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    change algebraMap (𝕊).functionField Ω (algebraMap Γ(𝕊, ⊤) (𝕊).functionField (γ.symm a)) = φ a
    rw [← IsScalarTower.algebraMap_apply, halgΓ, RingEquiv.apply_symm_apply]
  have hIZ : ∀ σ ∈ Q.inertia (Ω ≃ₐ[(𝕊).functionField] Ω),
      ∀ t : (fiber (pointOfAlgebra Ω (genericPointLift (gmToSpecPolynomial k')))).obj Z,
        (galoisToAut (genericPointLift (gmToSpecPolynomial k')) σ).asIso.hom.app Z t = t := by
    intro σ hσ t
    refine fiber_ext _ ?_
    rw [galoisToAut_hom_app_left]
    let t' : (fiber (gmSpecHom c ϖ)).obj Z :=
      fiberMk _ Z t.left ((fiber_left_comp _ t).trans hpt)
    refine hZ σ.toRingEquiv ?_ ?_ t'
    · intro a
      have ha : φ a = algebraMap (𝕊).functionField Ω
          (algebraMap Γ(𝕊, ⊤) (𝕊).functionField (γ.symm a)) := by
        rw [← IsScalarTower.algebraMap_apply, halgΓ, RingEquiv.apply_symm_apply]
      change σ (φ a) = φ a
      rw [ha, σ.commutes]
    · intro b
      obtain ⟨x, rfl⟩ := hθ b
      exact ⟨θ (σ • x - x), hσ x, rfl⟩
  have hjV : (gmToSpecPolynomial k').opensRange ≤ (⊤ : (𝕊).Opens) := le_top
  obtain ⟨Z', ⟨e⟩⟩ := exists_pullback_toOpen_iso_of_forall_inertia (gmToSpecPolynomial k') hW ϖS
    hϖS0 hWU m hϖm Q ⊤ hjV le_rfl Z le_sup_right hIZ
  refine ⟨(pullback (𝕊).topIso.inv).obj Z', ⟨?_⟩⟩
  have hcomp : gmToSpecPolynomial k' ≫ (𝕊).topIso.inv =
      toOpen (gmToSpecPolynomial k') ⊤ hjV := by
    rw [← cancel_mono (⊤ : (𝕊).Opens).ι, Category.assoc, Scheme.toIso_inv_ι, Category.comp_id]
    exact (IsOpenImmersion.lift_fac _ _ _).symm
  exact (pullbackCompIso (gmToSpecPolynomial k') (𝕊).topIso.inv Z').symm ≪≫
    eqToIso (by rw [hcomp]) ≪≫ e

end Langlands.Henniart.Laumon
