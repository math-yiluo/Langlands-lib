import Langlands.AbelianScheme.ComplexProjectiveRatios
import Langlands.AbelianScheme.ComplexUniformizationComparison
import Langlands.AbelianScheme.ComplexExponentialProof
import Langlands.AlgebraicGeometry.ProjectiveSpace.Charts
import Langlands.AnthropicFLT.P2M.Sol.S_AlgebraicGeometry_ProjSpace_mem_map_iff_forall_app_awayToSection_eq_zero_of_baseChange_field

/-! # Ratio coordinates along complex exponentials

Let `e` be a closed immersion of an abelian scheme `X` over `Spec ℂ` into projective space.
Along a complex exponential of `X`, the ratio coordinates of `e` are holomorphic, and at the
origin their differentials are the algebraic tangent values of the pulled-back ratio sections.
Because the ratio sections generate the coordinate ring of an affine chart, and `e` is a
closed immersion, these tangent values determine the tangent vector; hence the differentials
of the ratio coordinates at the origin have no common kernel. -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Topology Filter
open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Langlands.AbelianScheme.complexPointTopology

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.ProjectiveSpace
open Langlands.AlgebraicGeometry.Picard Langlands.Analysis.SeveralComplex

namespace ComplexProjectiveRatios

variable {X : AbelianScheme ComplexBase} {N : ℕ} (e : X.X.left ⟶ ProjectiveSpace ℂ N)
  (he : e ≫ projectiveSpaceToSpec ℂ N = X.X.hom)

include he in
/-- **Ratio sections detect tangent vectors.** If `e` is a closed immersion and the identity
lies in the chart `D₊(Xⱼ)`, a tangent vector at the identity on which every pulled-back ratio
section `Xᵢ / Xⱼ` has tangent value zero is zero. -/
theorem eq_zero_of_tangentValue_ratioSection [IsClosedImmersion e] (t : ComplexLie X)
    (j : Fin (N + 1))
    (hu : (1 : GroupScheme.rationalPoints X.toGrp).left (IsLocalRing.closedPoint ℂ) ∈
      e ⁻¹ᵁ projectiveSpaceCoordinateOpen ℂ N j)
    (h : ∀ i, complexTangentValue X t _ hu (ratioSection e j i) = 0) : t = 0 := by
  let o : GroupScheme.rationalPoints X.toGrp := 1
  let _ := stalkAlgebraOver X.X.hom (o.left (IsLocalRing.closedPoint ℂ))
  let _ := (rationalStalkAugmentation X.X.hom o.left (Over.w o)).toRingHom.toAlgebra
  set D := tangentSpaceAtPointDerivationEquiv X.X o t with hD
  set W := e ⁻¹ᵁ projectiveSpaceCoordinateOpen ℂ N j with hW
  let 𝒜 := projectiveSpaceGrading ℂ N
  let aw := Proj.awayToSection 𝒜 (MvPolynomial.X j)
  let φ : Away 𝒜 (MvPolynomial.X j) →+*
      X.X.left.presheaf.stalk (o.left (IsLocalRing.closedPoint ℂ)) :=
    (X.X.left.presheaf.germ W _ hu).hom.comp ((e.app _).hom.comp aw.hom)
  have hgen : ∀ i, D (φ (ProjSpace.ratio ℂ N j i)) = 0 := fun i => h i
  have halg : ∀ c : ℂ, φ (algebraMap ℂ _ c) = algebraMap ℂ _ c := by
    intro c
    rw [show algebraMap ℂ (X.X.left.presheaf.stalk (o.left (IsLocalRing.closedPoint ℂ))) c = _
      from stalkAlgebraOver_algebraMap X.X.hom _ c]
    have key := P2MW.S_AlgebraicGeometry_ProjSpace_mem_map_iff_forall_app_awayToSection_eq_zero_of_baseChange_field.RM7Aux.map_appTop_π_eq_awayToSection_algebraMap
      ℂ N j c
    have h1 : aw (algebraMap ℂ _ c) = (ProjectiveSpace ℂ N).presheaf.map
        (homOfLE (le_top : projectiveSpaceCoordinateOpen ℂ N j ≤ ⊤)).op
        ((projectiveSpaceToSpec ℂ N).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) :=
      key.symm
    have h2 : X.X.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) =
        e.appTop ((projectiveSpaceToSpec ℂ N).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := by
      rw [← he, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have h3 : ∀ b, e.app (projectiveSpaceCoordinateOpen ℂ N j) ((ProjectiveSpace ℂ N).presheaf.map
        (homOfLE (le_top : projectiveSpaceCoordinateOpen ℂ N j ≤ ⊤)).op b) =
        X.X.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (e.appTop b) := by
      intro b
      rw [← ConcreteCategory.comp_apply, Scheme.Hom.naturality, ConcreteCategory.comp_apply]
      rfl
    change X.X.left.presheaf.germ W _ hu (e.app _ (aw (algebraMap ℂ _ c))) = _
    rw [h1, h2, h3, TopCat.Presheaf.germ_res_apply]
  have hφ : ∀ r, D (φ r) = 0 := by
    intro r
    have hr : r ∈ Algebra.adjoin ℂ (Set.range (ProjSpace.ratio ℂ N j)) := by
      rw [ProjSpace.adjoin_range_ratio]
      trivial
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hgen i
    | algebraMap c =>
      rw [halg]
      exact D.map_algebraMap c
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy =>
      rw [map_mul, Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have hDp : IsAffineOpen (projectiveSpaceCoordinateOpen ℂ N j) :=
    Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X j) (projectiveSpace_X_mem ℂ N j) Nat.one_pos
  have hsec : ∀ a : Γ(X.X.left, W), D (X.X.left.presheaf.germ W _ hu a) = 0 := by
    intro a
    obtain ⟨b, rfl⟩ := e.app_surjective _ hDp a
    obtain ⟨r, rfl⟩ := (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X j) (projectiveSpace_X_mem ℂ N j)
      Nat.one_pos).commRingCatIsoToRingEquiv.surjective b
    exact hφ r
  have hWaff : IsAffineOpen W := hDp.preimage e
  let y : W := ⟨_, hu⟩
  let _ : Algebra Γ(X.X.left, W)
      (X.X.left.presheaf.stalk (o.left (IsLocalRing.closedPoint ℂ))) :=
    (X.X.left.presheaf.germ W _ hu).hom.toAlgebra
  have hloc : IsLocalization.AtPrime
      (X.X.left.presheaf.stalk (o.left (IsLocalRing.closedPoint ℂ)))
      (hWaff.primeIdealOf y).asIdeal :=
    hWaff.isLocalization_stalk y
  have hzero : D = 0 := by
    refine Derivation.ext fun s => ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective
      (hWaff.primeIdealOf y).asIdeal.primeCompl s
    have hspec := IsLocalization.mk'_spec
      (X.X.left.presheaf.stalk (o.left (IsLocalRing.closedPoint ℂ))) a b
    have h1 := congrArg D hspec
    have ha : D (algebraMap Γ(X.X.left, W)
        (X.X.left.presheaf.stalk (o.left (IsLocalRing.closedPoint ℂ))) a) = 0 :=
      hsec a
    have hb : D (algebraMap Γ(X.X.left, W)
        (X.X.left.presheaf.stalk (o.left (IsLocalRing.closedPoint ℂ)))
        (b : Γ(X.X.left, W))) = 0 := hsec b
    rw [Derivation.leibniz, hb, ha, smul_zero, zero_add, Algebra.smul_def, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 ((IsLocalization.map_units _ b).map
        (algebraMap (X.X.left.presheaf.stalk (o.left (IsLocalRing.closedPoint ℂ))) ℂ)).ne_zero
    · rw [h1, Derivation.zero_apply]
  exact (tangentSpaceAtPointDerivationEquiv X.X o).map_eq_zero_iff.mp hzero

variable (E : ComplexExponential X)

/-- Near a point of the chart `j`, the exponential stays in the chart. -/
theorem eventually_exp_mem_chart {x : Fin E.dimension → ℂ} {j : Fin (N + 1)}
    (hx : E.exp x ∈ (ratioSystem e he).chart j) :
    ∀ᶠ w in 𝓝 x, E.exp w ∈ (ratioSystem e he).chart j :=
  E.quotient.continuous.continuousAt.preimage_mem_nhds ((isOpen_chart e he j).mem_nhds hx)

/-- Near a point of the chart `j`, the ratio coordinates along the exponential are local
values of the pulled-back ratio sections. -/
theorem ratio_exp_eventuallyEq {x : Fin E.dimension → ℂ} {j : Fin (N + 1)} (i : Fin (N + 1))
    (hx : E.exp x ∈ (ratioSystem e he).chart j) :
    (fun w => (ratioSystem e he).ratio j i (E.exp w)) =ᶠ[𝓝 x]
      fun w => complexLocalValue X (E.exp w) (e ⁻¹ᵁ projectiveSpaceCoordinateOpen ℂ N j)
        (ratioSection e j i) :=
  (eventually_exp_mem_chart e he E hx).mono fun _ hw => ratio_eq_complexLocalValue e he _ j i hw

/-- The ratio coordinates are holomorphic along the exponential. -/
theorem analyticAt_ratio_exp {x : Fin E.dimension → ℂ} {j : Fin (N + 1)} (i : Fin (N + 1))
    (hx : E.exp x ∈ (ratioSystem e he).chart j) :
    AnalyticAt ℂ (fun w => (ratioSystem e he).ratio j i (E.exp w)) x :=
  (E.analyticAt x _ (ratioSection e j i) ((mem_chart_iff e he _ j).mp hx)).congr
    (ratio_exp_eventuallyEq e he E i hx).symm

/-- At the origin, the differential of a ratio coordinate along the exponential is the
algebraic tangent value of the pulled-back ratio section. -/
theorem fderiv_ratio_exp {j : Fin (N + 1)} (i : Fin (N + 1))
    (hu : (1 : GroupScheme.rationalPoints X.toGrp).left (IsLocalRing.closedPoint ℂ) ∈
      e ⁻¹ᵁ projectiveSpaceCoordinateOpen ℂ N j) (v : Fin E.dimension → ℂ) :
    fderiv ℂ (fun w => (ratioSystem e he).ratio j i (E.exp w)) 0 v =
      complexTangentValue X (E.coordinates v) _ hu (ratioSection e j i) := by
  have h0 : E.exp 0 ∈ (ratioSystem e he).chart j :=
    (mem_chart_iff e he _ j).mpr (E.exp_zero_mem _ hu)
  rw [(ratio_exp_eventuallyEq e he E i h0).fderiv_eq]
  exact E.fderiv_localValue_apply _ hu _ v

/-- **No common kernel.** For a closed immersion, the differentials at the origin of the
ratio coordinates along the exponential have no common nonzero kernel vector. -/
theorem eq_zero_of_fderiv_ratio_exp [IsClosedImmersion e] {j : Fin (N + 1)}
    (hu : (1 : GroupScheme.rationalPoints X.toGrp).left (IsLocalRing.closedPoint ℂ) ∈
      e ⁻¹ᵁ projectiveSpaceCoordinateOpen ℂ N j) (v : Fin E.dimension → ℂ)
    (hv : ∀ i, fderiv ℂ (fun w => (ratioSystem e he).ratio j i (E.exp w)) 0 v = 0) :
    v = 0 := by
  have ht := eq_zero_of_tangentValue_ratioSection e he (E.coordinates v) j hu fun i => by
    rw [← fderiv_ratio_exp e he E i hu v]
    exact hv i
  exact E.coordinates.map_eq_zero_iff.mp ht

section Transfer

variable {Y : AbelianScheme ComplexBase} (J : Y ⟶ X)

include he in
theorem hom_comp_toSpec : (hom J ≫ e) ≫ projectiveSpaceToSpec ℂ N = Y.X.hom := by
  rw [Category.assoc, he]
  exact Over.w (groupHom J).hom.hom

theorem pointImage_complexPointMap (p : ComplexPoints Y) :
    pointImage e (complexPointMap J p) = pointImage (hom J ≫ e) p := by
  change (p.toMul.left ≫ (groupHom J).hom.hom.left) ≫ e = p.toMul.left ≫ (hom J ≫ e)
  rw [Category.assoc]

theorem coords_complexPointMap (p : ComplexPoints Y) :
    coords e he (complexPointMap J p) = coords (hom J ≫ e) (hom_comp_toSpec e he J) p := by
  have key : ∀ (q q' : Spec (CommRingCat.of ℂ) ⟶ ProjectiveSpace ℂ N) (hqq : q = q')
      (hq : q ≫ projectiveSpaceToSpec ℂ N = 𝟙 _) (hq' : q' ≫ projectiveSpaceToSpec ℂ N = 𝟙 _),
      pointCoordinates N q hq = pointCoordinates N q' hq' := by
    rintro q _ rfl hq hq'
    rfl
  exact key _ _ (pointImage_complexPointMap e J p) _ _

/-- Ratio coordinates of the image of a point under a homomorphism are the ratio coordinates
of the point for the composite embedding. -/
theorem ratio_complexPointMap (j i : Fin (N + 1)) (p : ComplexPoints Y) :
    (ratioSystem e he).ratio j i (complexPointMap J p) =
      (ratioSystem (hom J ≫ e) (hom_comp_toSpec e he J)).ratio j i p := by
  change coords e he _ i / coords e he _ j = coords _ _ p i / coords _ _ p j
  rw [coords_complexPointMap]

theorem mem_chart_complexPointMap (j : Fin (N + 1)) (p : ComplexPoints Y) :
    complexPointMap J p ∈ (ratioSystem e he).chart j ↔
      p ∈ (ratioSystem (hom J ≫ e) (hom_comp_toSpec e he J)).chart j := by
  change coords e he _ j ≠ 0 ↔ coords _ _ p j ≠ 0
  rw [coords_complexPointMap]

end Transfer

end ComplexProjectiveRatios

end Langlands.AbelianScheme
