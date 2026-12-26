import Langlands.Endoscopy.Weighted.DiagramIntegralTransport
import Langlands.Endoscopy.Weighted.DiagramUnramifiedComap
import Langlands.Endoscopy.Weighted.DiagramCoverTorus
import Langlands.Endoscopy.Weighted.DiagramCentralDecomposition
import Langlands.Endoscopy.Weighted.UnramifiedTorusConjugacy
import Langlands.GroupScheme.IntegralModel.LocalSimplyConnectedCover
import Langlands.GroupScheme.Reductive.StrictlyHenselianSimplyConnectedCover

/-! # Proof of the integral transporters for the tori of an unramified diagram -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalGalois.Separable

section GroupTheory

variable {G G' : Type*} [Group G] [Group G']

/-- Conjugation commutes with left multiplication by a central element. -/
theorem conj_central_mul_left (z a b : G') (hz : ∀ y, z * y = y * z) :
    b * (z * a) * b⁻¹ = z * (b * a * b⁻¹) := by
  rw [← mul_assoc, ← hz b]
  simp only [mul_assoc]

/-- Conjugation by `z * g` with `z` central is conjugation by `g`. -/
theorem conj_mul_central (z g a : G') (hz : ∀ y, z * y = y * z) :
    (z * g) * a * (z * g)⁻¹ = g * a * g⁻¹ := by
  rw [mul_inv_rev, show z * g * a * (g⁻¹ * z⁻¹) = z * (g * a * g⁻¹) * z⁻¹ by group, hz,
    mul_inv_cancel_right]

/-- If `z` and `z * a` lie in a subgroup, so does `a`. -/
theorem mem_of_mul_mem_left {U : Subgroup G'} {z a : G'} (hz : z ∈ U) (h : z * a ∈ U) :
    a ∈ U := by
  have := U.mul_mem (U.inv_mem hz) h
  rwa [inv_mul_cancel_left] at this

/-- Let `J : G →* G'` be a homomorphism such that every element of `G'` is a product of a central
element lying in the subgroups `U` and `V` and an element of the image of `J`. If conjugation by
`h` carries the preimage of `U` onto the preimage of `V`, then conjugation by `J h` carries `U`
onto `V`. -/
theorem map_conj_eq_of_forall_mem_iff (J : G →* G') {U V : Subgroup G'}
    (hdec : ∀ x : G', ∃ (z : G') (c : G), x = z * J c ∧ (∀ y, z * y = y * z) ∧ z ∈ U ∧ z ∈ V)
    (h : G) (hh : ∀ c, J c ∈ U ↔ J (h * c * h⁻¹) ∈ V) :
    U.map (MulAut.conj (J h)).toMonoidHom = V := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨z, c, rfl, hz, hzU, hzV⟩ := hdec u
    change J h * (z * J c) * (J h)⁻¹ ∈ V
    rw [conj_central_mul_left _ _ _ hz]
    have := (hh c).1 (mem_of_mul_mem_left hzU hu)
    rw [map_mul, map_mul, map_inv] at this
    exact V.mul_mem hzV this
  · intro hv
    obtain ⟨z, c, rfl, hz, hzU, hzV⟩ := hdec v
    have hc : J c ∈ V := mem_of_mul_mem_left hzV hv
    have hc' : J (h⁻¹ * c * h) ∈ U := (hh _).2 (by
      rwa [show h * (h⁻¹ * c * h) * h⁻¹ = c by group])
    refine ⟨z * J (h⁻¹ * c * h), U.mul_mem hzU hc', ?_⟩
    change J h * (z * J (h⁻¹ * c * h)) * (J h)⁻¹ = z * J c
    rw [conj_central_mul_left _ _ _ hz]
    congr 1
    simp only [map_mul, map_inv]
    group

/-- Under the same decomposition hypothesis for `U`, if conjugation by `h` agrees with conjugation
by `c₀` on the preimage of `U`, then conjugation by `J h` agrees on `U` with conjugation by
`z₀ * J c₀` for every central `z₀`. -/
theorem conj_eq_of_forall_conj_eq (J : G →* G') {U : Subgroup G'}
    (hdec : ∀ x : G', ∃ (z : G') (c : G), x = z * J c ∧ (∀ y, z * y = y * z) ∧ z ∈ U)
    (h c₀ : G) (hh : ∀ c, J c ∈ U → h * c * h⁻¹ = c₀ * c * c₀⁻¹) (z₀ : G')
    (hz₀ : ∀ y, z₀ * y = y * z₀) :
    ∀ a ∈ U, J h * a * (J h)⁻¹ = (z₀ * J c₀) * a * (z₀ * J c₀)⁻¹ := by
  intro a ha
  obtain ⟨z, c, rfl, hz, hzU⟩ := hdec a
  rw [conj_mul_central _ _ _ hz₀, conj_central_mul_left _ _ _ hz,
    conj_central_mul_left _ _ _ hz]
  congr 1
  have := congrArg J (hh c (mem_of_mul_mem_left hzU ha))
  simpa only [map_mul, map_inv] using this

end GroupTheory

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance diagramTransportIntegersAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger (vR := ValuativeRel.valuation F)
    (vA := fixedFieldValuation F)

local instance diagramTransportIntegersScalarTower :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger (vR := ValuativeRel.valuation F)
    (vA := fixedFieldValuation F)

/-- The statement `DiagramIntegralTransportStatement` for a fixed local field `F`: the model
`L` of the simply connected cover is built from the relative derived group of `M` and its simply
connected central cover, and the transporters come from conjugacy of maximal tori and lifting of
Weyl elements over the integers of the maximal unramified extension. -/
theorem diagramIntegralTransport_of [CharZero F]
    {H D C : GroupScheme (Spec (CommRingCat.of F))} (d : D ⟶ H) (π : C ⟶ D)
    (hc : IsSimplyConnectedDerivedCover d π) (M : IntegralModel ↥𝒪[F] F H)
    (hM : IsReductive M.group) :
    ∃ L : IntegralModel ↥𝒪[F] F C, IsReductive L.group ∧ Nonempty (L.Hom M (π ≫ d)) ∧
      L.integralPoints = M.integralPoints.comap (rationalPoints.map (π ≫ d)) ∧
      let A := CommAlgCat.of F (SeparableClosure F)
      let j := C.affinePointsTarget (π ≫ d) A
      unramifiedUnit L = (unramifiedUnit M).comap j ⊓
        (C.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range ∧
      ∀ (T S : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ H) (s : S.toGrp ⟶ H),
        IsMaximalTorus t → IsMaximalTorus s →
        ∀ (Q : IntegralModel ↥𝒪[F] F T.toGrp) (P : IntegralModel ↥𝒪[F] F S.toGrp),
        IsReductive Q.group → Nonempty (Q.Hom M t) →
        IsReductive P.group → Nonempty (P.Hom M s) →
        let U := (affinePointsTarget T.toGrp t A).range
        let V := (affinePointsTarget S.toGrp s A).range
        (∃ h ∈ unramifiedUnit L, U.map (MulAut.conj (j h)).toMonoidHom = V) ∧
        ∀ x : H.affinePoints A, U.map (MulAut.conj x).toMonoidHom = V →
          ∃ h ∈ unramifiedUnit L, ∀ a ∈ U, j h * a * (j h)⁻¹ = x * a * x⁻¹ := by
  -- The relative derived group of the model.
  obtain ⟨𝒟', jD, ⟨hj, hnormal, h𝒟', h𝒟'ss, Qd, q, hQd, hq⟩, -⟩ :=
    relativeDerivedGroup _ M.group hM
  have hjη : IsDerivedSubgroup
      ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map jD ≫ M.genericIso.hom) :=
    (isDerivedSubgroup_fieldFiber_of_semisimple_torusQuotient jD hj h𝒟' h𝒟'ss q hQd hq
      (Spec.algebraMap (↥𝒪[F]) F)).comp_iso_via_comap M.genericIso
  let eD : D ≅ (baseChange (Spec.algebraMap (↥𝒪[F]) F)).obj 𝒟' :=
    hc.isDerivedSubgroup.iso hjη
  -- Its simply connected central cover.
  have hloc : LocalSimplyConnectedCentralCover.{u} :=
    localSimplyConnectedCentralCover_of_strictlyHenselian fun A _ _ _ G hG hss =>
      exists_simplyConnectedCentralCover_of_strictlyHenselian A G hG hss
  obtain ⟨𝒞, p, h𝒞, h𝒞sc, hp⟩ := hloc 𝒟' h𝒟' h𝒟'ss (π ≫ eD.hom)
    hc.isSimplyConnectedCover.isSimplyConnected
    (hc.isSimplyConnectedCover.isCentralIsogeny.comp_iso eD)
  have hsc : IsSimplyConnected ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).obj 𝒞) :=
    (fieldSimplyConnected_iff_geometricFiber 𝒞 (Spec.algebraMap (↥𝒪[F]) F)).2 (h𝒞sc _)
  have hDss : IsSemisimple D := hc.isSimplyConnectedCover.isSemisimple
  have hqη : IsCentralIsogeny ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫ eD.inv) :=
    (hp.baseChange (Spec.algebraMap (↥𝒪[F]) F)).comp_iso eD.symm
  have hcov : IsSimplyConnectedCover
      ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫ eD.inv) :=
    ⟨hDss, hsc, hqη, simplyConnectedCentralCoverUniversalProperty F _ D _ hsc hDss hqη⟩
  let eC : C ≅ (baseChange (Spec.algebraMap (↥𝒪[F]) F)).obj 𝒞 :=
    hc.isSimplyConnectedCover.iso hcov
  have : IsAffineHom 𝒞.X.hom := h𝒞.isAffineHom
  have : Smooth 𝒞.X.hom := h𝒞.smooth
  let L : IntegralModel ↥𝒪[F] F C := { group := 𝒞, genericIso := eC.symm }
  have hcomm : (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map (p ≫ jD) ≫ M.genericIso.hom =
      L.genericIso.hom ≫ π ≫ d := by
    change _ = eC.inv ≫ π ≫ d
    calc (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map (p ≫ jD) ≫ M.genericIso.hom
        = (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫
            ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map jD ≫ M.genericIso.hom) := by
          rw [Functor.map_comp, Category.assoc]
      _ = (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫ eD.inv ≫ d := by
          rw [hc.isDerivedSubgroup.iso_inv_comp hjη]
      _ = eC.inv ≫ (eC.hom ≫ (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫ eD.inv) ≫ d := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = eC.inv ≫ π ≫ d := by
          rw [hc.isSimplyConnectedCover.iso_hom_comp hcov]
  let φ : L.Hom M (π ≫ d) := ⟨p ≫ jD, hcomm⟩
  have : IsClosedImmersion jD.hom.hom.left := hj
  have : IsFinite p.hom.hom.left := hp.isFinite
  have : UniversallyClosed φ.hom.hom.hom.left := by
    change UniversallyClosed (p.hom.hom.left ≫ jD.hom.hom.left)
    infer_instance
  have hφ : ValuativeCriterion.Existence φ.hom.hom.hom.left := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) φ.hom.hom.hom.left := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    exact h.1
  refine ⟨L, h𝒞, ⟨φ⟩, φ.comap_integralPoints_of_universallyClosed.symm, ?_⟩
  intro A J
  refine ⟨unramifiedUnit_eq_comap_inf_of_existence L M φ hφ, ?_⟩
  intro T S t s ht hs 𝒯 𝒮 h𝒯 ⟨φT⟩ h𝒮 ⟨φS⟩ U V
  have : IsAlgClosed (SeparableClosure F) := IsSepClosed.isAlgClosed_of_perfectField _
  -- The tori of the cover attached to the two tori.
  obtain ⟨T₁, i₁, hT₁, hi₁cl, hi₁max, hK₁⟩ := exists_coverTorus M hM L h𝒞 jD p hj hnormal h𝒟'
    h𝒟'ss q hQd hq hp φ rfl t ht 𝒯 h𝒯 φT
  obtain ⟨T₂, i₂, hT₂, hi₂cl, hi₂max, hK₂⟩ := exists_coverTorus M hM L h𝒞 jD p hj hnormal h𝒟'
    h𝒟'ss q hQd hq hp φ rfl s hs 𝒮 h𝒮 φS
  -- Central decomposition of geometric points.
  have hdec : ∀ x : H.affinePoints A, ∃ (z : H.affinePoints A) (c : C.affinePoints A),
      x = z * J c ∧ (∀ y, z * y = y * z) ∧ z ∈ U ∧ z ∈ V := by
    intro x
    obtain ⟨z, c, hx, hz, hzT⟩ := exists_central_mul_coverPoint hc (SeparableClosure F) x
    exact ⟨z, c, hx, hz, hzT T t ht, hzT S s hs⟩
  -- The integral conjugator of the two tori of the cover.
  obtain ⟨g, hg⟩ := exists_unramifiedPoint_conj_torus_iff F h𝒞 i₁ i₂ hT₁ hi₁max hT₂ hi₂max
  obtain ⟨h₀, he₀⟩ : ∃ h₀ : C.affinePoints A, L.genericPointMulEquiv (SeparableClosure F) h₀ =
      Lie.affineMap L.group (unramifiedIntegersToSepClosure F) g :=
    (L.genericPointMulEquiv (SeparableClosure F)).surjective _
  have hmem₀ : h₀ ∈ unramifiedUnit L := (mem_unramifiedUnit_iff L h₀).2 ⟨g, he₀⟩
  have hmap₀ : U.map (MulAut.conj (J h₀)).toMonoidHom = V := by
    refine map_conj_eq_of_forall_mem_iff J hdec h₀ fun c => (hK₁ c).trans ((hg _).trans ?_)
    refine ((hK₂ _).trans ?_).symm
    rw [map_mul, map_mul, map_inv, he₀]
  refine ⟨⟨h₀, hmem₀, hmap₀⟩, fun x hx => ?_⟩
  obtain ⟨z₀, c₀, rfl, hz₀, -, -⟩ := hdec x
  have hmapc₀ : U.map (MulAut.conj (J c₀)).toMonoidHom = V := by
    have : (MulAut.conj (z₀ * J c₀)).toMonoidHom = (MulAut.conj (J c₀)).toMonoidHom :=
      MonoidHom.ext fun a => conj_mul_central _ _ _ hz₀
    rw [this] at hx
    exact hx
  have hUV : ∀ g : C.affinePoints A, U.map (MulAut.conj (J g)).toMonoidHom = V →
      ∀ v, v ∈ V ↔ (J g)⁻¹ * v * J g ∈ U := by
    intro g hg v
    rw [← hg, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  -- `h₀⁻¹ c₀` normalizes the torus.
  have hnormU : ∀ a, a ∈ U ↔ J (h₀⁻¹ * c₀) * a * (J (h₀⁻¹ * c₀))⁻¹ ∈ U := by
    intro a
    have h1 := hUV c₀ hmapc₀ (J c₀ * a * (J c₀)⁻¹)
    have h2 := hUV h₀ hmap₀ (J c₀ * a * (J c₀)⁻¹)
    rw [show (J c₀)⁻¹ * (J c₀ * a * (J c₀)⁻¹) * J c₀ = a by group] at h1
    refine h1.symm.trans (h2.trans (iff_of_eq (congrArg (· ∈ U) ?_)))
    simp only [map_mul, map_inv]
    group
  have hnorm : ∀ x' : Lie.AffinePoints L.group (SeparableClosure F),
      (∃ y : Lie.AffinePoints T₁.toGrp (SeparableClosure F), x' = y ≫ i₁.hom.hom) ↔
      ∃ y : Lie.AffinePoints T₁.toGrp (SeparableClosure F),
        L.genericPointMulEquiv (SeparableClosure F) (h₀⁻¹ * c₀) * x' *
          (L.genericPointMulEquiv (SeparableClosure F) (h₀⁻¹ * c₀))⁻¹ = y ≫ i₁.hom.hom := by
    intro x'
    obtain ⟨c', rfl⟩ := (L.genericPointMulEquiv (SeparableClosure F)).surjective x'
    have : L.genericPointMulEquiv (SeparableClosure F) (h₀⁻¹ * c₀) *
        L.genericPointMulEquiv (SeparableClosure F) c' *
          (L.genericPointMulEquiv (SeparableClosure F) (h₀⁻¹ * c₀))⁻¹ =
        L.genericPointMulEquiv (SeparableClosure F) (h₀⁻¹ * c₀ * c' * (h₀⁻¹ * c₀)⁻¹) := by
      simp only [map_mul, map_inv]
    rw [this, ← hK₁, ← hK₁]
    refine (hnormU _).trans (iff_of_eq (congrArg (· ∈ U) ?_))
    simp only [J, A, map_mul, map_inv]
  -- The integral lift of the Weyl element.
  obtain ⟨n, hn⟩ := exists_unramifiedPoint_conj_eq_of_normalizes F h𝒞 i₁ hT₁ hi₁cl hi₁max _ hnorm
  obtain ⟨n', hen⟩ : ∃ n' : C.affinePoints A, L.genericPointMulEquiv (SeparableClosure F) n' =
      Lie.affineMap L.group (unramifiedIntegersToSepClosure F) n :=
    (L.genericPointMulEquiv (SeparableClosure F)).surjective _
  refine ⟨h₀ * n', (mem_unramifiedUnit_iff L _).2 ⟨g * n, by rw [map_mul, he₀, hen, map_mul]⟩, ?_⟩
  refine conj_eq_of_forall_conj_eq J (fun x => ?_) (h₀ * n') c₀ ?_ z₀ hz₀
  · obtain ⟨z, c, hx, hz, hzU, -⟩ := hdec x
    exact ⟨z, c, hx, hz, hzU⟩
  · intro c' hc'
    obtain ⟨y, hy⟩ := (hK₁ c').1 hc'
    have key : n' * c' * n'⁻¹ = (h₀⁻¹ * c₀) * c' * (h₀⁻¹ * c₀)⁻¹ := by
      apply (L.genericPointMulEquiv (SeparableClosure F)).injective
      have h1 := hn y
      rw [← hy, ← hen] at h1
      simpa only [map_mul, map_inv] using h1
    calc h₀ * n' * c' * (h₀ * n')⁻¹ = h₀ * (n' * c' * n'⁻¹) * h₀⁻¹ := by group
      _ = h₀ * ((h₀⁻¹ * c₀) * c' * (h₀⁻¹ * c₀)⁻¹) * h₀⁻¹ := by rw [key]
      _ = c₀ * c' * c₀⁻¹ := by group

/-- **Integral transporters for the tori of an unramified diagram.** -/
theorem diagramIntegralTransport : DiagramIntegralTransportStatement.{u} :=
  fun {F} _ _ _ _ _ _ _ _ d π hc M hM => diagramIntegralTransport_of F d π hc M hM

end Langlands.Endoscopy.Weighted
