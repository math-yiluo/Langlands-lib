import Langlands.Endoscopy.Weighted.FacetFaceAverage
import Langlands.Endoscopy.Weighted.FacetWeightSplit
import Langlands.Endoscopy.Weighted.LeadingConvergence

/-! # The top term of the translated face weight

The splitting of the face weight `J.faceWeight` along the inner faces of
the parabolic, inserted into the normalized integral `Slice.integral` of
Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées*, §5.3(1)–(2). The term of the parabolic itself is the
orbital integral of the Levi at the averaged test (`integral_eq_value_add`);
the terms of the inner faces are `Slice.innerTerm`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open ActionOrbital
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

attribute [local instance] lieSpaceTop

namespace Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {s : Transport T k}
  {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}

private local instance pt {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    MeasurableSpace (rationalPoints G) := borel _
private local instance bs {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance tg {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance qm {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (H : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient H) := borel _
private local instance qb {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (H : Subgroup (rationalPoints G)) :
    BorelSpace (LeftQuotient H) := ⟨rfl⟩
private local instance rm (S T : Set D.I) : MeasurableSpace (t.relative e S T) := borel _
private local instance rb (S T : Set D.I) : BorelSpace (t.relative e S T) := ⟨rfl⟩

section Heights

variable (J : Y.Parabolic T q)

omit [FiniteDimensional ℝ V] in
/-- A left factor from the Levi translates the height by its valuation height. -/
theorem heightVector_mul_levi (n : rationalPoints J.L.G) (g : rationalPoints Y.C.G) :
    J.heightVector (rationalPoints.map J.l n * g) =
      (LinearEquiv.ofBijective (J.L.eval t e) J.height).symm (valuationHeight J.L.G n) +
        J.heightVector g := by
  unfold heightVector
  rw [LocalParabolic.height_mul, map_add]

omit [FiniteDimensional ℝ V] in
/-- The height is invariant under right multiplication by the base compact. -/
theorem heightVector_mul_integral (g : rationalPoints Y.C.G) {x : rationalPoints Y.C.G}
    (hx : x ∈ Y.base.model.integralPoints) : J.heightVector (g * x) = J.heightVector g := by
  unfold heightVector
  rw [LocalParabolic.height_mul_of_mem_integralPoints _ _ hx]

omit [FiniteDimensional ℝ V] in
/-- A left factor from `M` cancels in a difference of heights. -/
theorem heightVector_sub_mul (m : rationalPoints Y.M.G) (g x : rationalPoints Y.C.G) :
    J.heightVector (rationalPoints.map Y.i m * g * x) -
        J.heightVector (rationalPoints.map Y.i m * g) =
      J.heightVector (g * x) - J.heightVector g := by
  have he : rationalPoints.map Y.i m = rationalPoints.map J.l (rationalPoints.map J.j m) := by
    rw [← J.inclusion]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [he, mul_assoc, heightVector_mul_levi, heightVector_mul_levi, add_sub_add_left_eq_sub]

end Heights

section Inner

variable (J : Y.Parabolic T q) {b : ℕ} {a : Fin b → InnerFace S T q}
  (Q' : ∀ j, Y.Parabolic (a j).levi (a j).roots)
  (z : RationalLie.Space Y.M.G) (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)

/-- The weight of the inner face `j` in the splitting of `J.faceWeight`, as a
function on the Levi quotient, for the translation `x`. -/
def innerWeight (j : Fin b) (x : rationalPoints Y.C.G) : LeftQuotient (J.centralizer z) → ℂ :=
  descend (J.centralizer z) (fun l => ((Q' j).faceWeight (rationalPoints.map J.l l) : ℂ) *
      (a j).kernel t e ((Q' j).heightVector (rationalPoints.map J.l l * x) -
        (Q' j).heightVector (rationalPoints.map J.l l))) (by
    intro h l
    obtain ⟨m, hm⟩ := hz h.property
    have he : rationalPoints.map J.l h.val = rationalPoints.map Y.i m := by
      rw [← hm, ← J.inclusion]
      simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    simp only [map_mul, he, faceWeight_mul, heightVector_sub_mul])

theorem innerWeight_mk (j : Fin b) (x : rationalPoints Y.C.G) (l : rationalPoints J.L.G) :
    J.innerWeight Q' z hz j x (Quotient.mk _ l) =
      ((Q' j).faceWeight (rationalPoints.map J.l l) : ℂ) *
        (a j).kernel t e ((Q' j).heightVector (rationalPoints.map J.l l * x) -
          (Q' j).heightVector (rationalPoints.map J.l l)) := rfl

/-- Right multiplication of the translation by the base compact does not
change the inner weight. -/
theorem innerWeight_eq_of_mem (j : Fin b) {x y : rationalPoints Y.C.G}
    (h : x⁻¹ * y ∈ Y.base.model.integralPoints) :
    J.innerWeight Q' z hz j y = J.innerWeight Q' z hz j x := by
  funext p
  induction p using Quotient.inductionOn with
  | h l =>
    rw [innerWeight_mk, innerWeight_mk]
    have hy : rationalPoints.map J.l l * y = rationalPoints.map J.l l * x * (x⁻¹ * y) := by
      group
    rw [hy, heightVector_mul_integral _ _ h]

/-- The inner weight is invariant under right translation by an open
subgroup of the Levi, so it is locally constant on the Levi quotient. -/
theorem locallyConstant_innerWeight (j : Fin b) (x : rationalPoints Y.C.G) :
    IsLocallyConstant (J.innerWeight Q' z hz j x) := by
  let K₀ := Y.base.model.integralPoints
  let K : Subgroup (rationalPoints J.L.G) :=
    (K₀ ⊓ K₀.comap (MulAut.conj x⁻¹).toMonoidHom).comap (rationalPoints.map J.l)
  have hK : IsOpen (K : Set (rationalPoints J.L.G)) := by
    have h₀ : IsOpen (K₀ : Set (rationalPoints Y.C.G)) :=
      Y.base.model.isOpen_integralPoints_localField
    have hl : Continuous (rationalPoints.map J.l) := continuous_rationalPointMap F J.l.hom.hom
    have hconj : Continuous ((MulAut.conj x⁻¹).toMonoidHom) := by
      have he : ⇑((MulAut.conj x⁻¹).toMonoidHom) = fun g => x⁻¹ * g * x⁻¹⁻¹ := by
        funext g
        simp
      rw [he]
      exact (continuous_const.mul continuous_id).mul continuous_const
    rw [Subgroup.coe_comap, Subgroup.coe_inf, Subgroup.coe_comap]
    exact (h₀.inter (h₀.preimage hconj)).preimage hl
  apply locallyConstant_of_open_right _ hK
  intro g c hc
  rw [Subgroup.mem_comap, Subgroup.mem_inf, Subgroup.mem_comap] at hc
  obtain ⟨hc₁, hc₂⟩ := hc
  have hc₃ : x⁻¹ * rationalPoints.map J.l c * x ∈ K₀ := by simpa using hc₂
  rw [innerWeight_mk, innerWeight_mk, map_mul]
  have h₁ : rationalPoints.map J.l g * rationalPoints.map J.l c * x =
      rationalPoints.map J.l g * x * (x⁻¹ * rationalPoints.map J.l c * x) := by group
  rw [faceWeight_integral _ _ hc₁, heightVector_mul_integral _ _ hc₁, h₁,
    heightVector_mul_integral _ _ hc₃]

end Inner

private theorem lieSpace_properties {R' : Set D.I} (C : Chart R' P) :
    T2Space (RationalLie.Space C.G) ∧ LocallyCompactSpace (RationalLie.Space C.G) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (RationalLie.Space C.G) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F (RationalLie.Space C.G)
  have := IsModuleTopology.toContinuousSMul F (RationalLie.Space C.G)
  let b := Lie.coordinateEquiv (Lie.finiteCoordinates C.G) F
  let e₀ : RationalLie.Space C.G ≃ₜ (Fin _ → F) :=
    { b.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.symm.toLinearMap }
  exact ⟨e₀.isEmbedding.t2Space, e₀.isOpenEmbedding.locallyCompactSpace⟩

omit [FiniteDimensional ℝ V] in
/-- A function which is locally constant on the compact open subgroup of `U`
is integrable on it. -/
theorem integrableOn_compact_of_locallyConstant (U : Y.At Z) {f : rationalPoints Y.C.G → ℂ}
    (hf : IsLocallyConstant fun x : U.compact.K => f x.val) :
    IntegrableOn f (U.compact.K : Set (rationalPoints Y.C.G))
      (RationalLie.groupHaar Y.base.model) :=
  ContinuousOn.integrableOn_compact' U.compact.isCompact U.compact.isOpen.measurableSet
    (continuousOn_iff_continuous_domRestrict.mpr hf.continuous)

namespace Slice

variable {J : Y.Parabolic T q} (L : J.Slice s v d)

variable (z : RationalLie.Space Y.M.G) (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)
  (m : OrbitMeasure J.model (J.point z))

theorem value_eq (φ : s.grade v d → ℂ) :
    L.value z hz m φ = (lieDiscriminantFactor F (J.point z) : ℂ) *
      ∫ p, (arthurWeight volume
          (L.parabolics.vertices (Y.M.project t e Y.height T) (J.centralizer z) hz p) : ℂ) *
        orbitFunction (rationalPoints J.L.G) (J.point z) (L.b.inflate L.range_eq φ) p ∂m.ν :=
  rfl

theorem shifted_eq (x : rationalPoints Y.C.G) (φ : s.grade v d → ℂ) :
    L.shifted z hz m x φ = (lieDiscriminantFactor F (J.point z) : ℂ) *
      ∫ p, (arthurWeight volume (J.vertices z hz x p) : ℂ) *
        orbitFunction (rationalPoints J.L.G) (J.point z) (L.b.inflate L.range_eq φ) p ∂m.ν :=
  rfl

/-- The untranslated face weight on the Levi quotient is the weight of the
parabolics of the Levi. -/
theorem weight_one_eq
    (hL : ∀ g : rationalPoints J.L.G, J.faceWeight (rationalPoints.map J.l g) =
      arthurWeight volume (L.parabolics.vertex (Y.M.project t e Y.height T) g))
    (p : LeftQuotient (J.centralizer z)) :
    arthurWeight volume (J.vertices z hz 1 p) =
      arthurWeight volume
        (L.parabolics.vertices (Y.M.project t e Y.height T) (J.centralizer z) hz p) := by
  induction p using Quotient.inductionOn with
  | h l =>
    rw [LocalParabolics.weight_vertices, ← hL l]
    change J.faceWeight (rationalPoints.map J.l l * 1) = _
    rw [mul_one]

variable {b : ℕ} {a : Fin b → InnerFace S T q} (Q' : ∀ j, Y.Parabolic (a j).levi (a j).roots)

/-- The splitting of the translated face weight on the Levi quotient. -/
theorem weight_split (hS : J.Splits Q')
    (hL : ∀ g : rationalPoints J.L.G, J.faceWeight (rationalPoints.map J.l g) =
      arthurWeight volume (L.parabolics.vertex (Y.M.project t e Y.height T) g))
    (x : rationalPoints Y.C.G)
    (p : LeftQuotient (J.centralizer z)) :
    (arthurWeight volume (J.vertices z hz x p) : ℂ) =
      (arthurWeight volume
          (L.parabolics.vertices (Y.M.project t e Y.height T) (J.centralizer z) hz p) : ℂ) +
        ∑ j, J.innerWeight Q' z hz j x p := by
  rw [← L.weight_one_eq z hz hL p]
  induction p using Quotient.inductionOn with
  | h l =>
    change (J.faceWeight (rationalPoints.map J.l l * x) : ℂ) =
      (J.faceWeight (rationalPoints.map J.l l * 1) : ℂ) + _
    rw [mul_one, hS]
    rfl

theorem locallyConstant_valueWeight :
    IsLocallyConstant (fun p : LeftQuotient (J.centralizer z) =>
      (arthurWeight volume
        (L.parabolics.vertices (Y.M.project t e Y.height T) (J.centralizer z) hz p) : ℂ)) := by
  apply locallyConstant_of_open_right _ (K := J.model.integralPoints)
    J.model.isOpen_integralPoints_localField
  intro g c hc
  rw [LocalParabolics.weight_vertices, LocalParabolics.weight_vertices]
  congr 2
  funext n
  unfold LocalParabolics.vertex
  rw [LocalParabolic.height_mul_of_mem_integralPoints _ _ hc]

omit [FiniteDimensional ℝ V] in
/-- On a closed orbit, a locally constant weight can be inserted into the
orbital integral of an inflated test. -/
theorem integrable_test (hc : IsClosed (orbit (rationalPoints J.L.G) (J.point z)))
    (w : LeftQuotient (J.centralizer z) → ℂ) (hw : IsLocallyConstant w) (φ : s.grade v d → ℂ) :
    Integrable (fun p => w p *
      orbitFunction (rationalPoints J.L.G) (J.point z) (L.b.inflate L.range_eq φ) p) m.ν := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have := rationalPoint_t2Space F J.L.G
  have := rationalPoint_locallyCompactSpace F J.L.G
  have := rationalPoint_secondCountableTopology F J.L.G
  have := leftQuotient_locallyCompactSpace (J.centralizer z)
  have := m.compatible.regular
  have := (lieSpace_properties J.L).1
  have := (lieSpace_properties J.L).2
  have := RationalLie.adjoint_continuous J.L.G
  have he := RationalLie.closedOrbitEmbedding _ (J.point z) hc
  let f := L.b.inflate L.range_eq φ
  have hcomp : orbitFunction (rationalPoints J.L.G) (J.point z) f =
      f ∘ orbitFunction (rationalPoints J.L.G) (J.point z) id := by
    funext p
    induction p using Quotient.inductionOn with | h g => rfl
  have hf : Continuous f := (L.b.locallyConstant_inflate L.range_eq φ).continuous
  have ha : Continuous (fun p => w p * orbitFunction (rationalPoints J.L.G) (J.point z) f p) := by
    rw [hcomp]
    exact hw.continuous.mul (hf.comp he.continuous)
  refine ha.integrable_of_hasCompactSupport ?_
  have hk := (latticeTopology L.b v d).2.1
  refine (he.isCompact_preimage hk).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (hk.isClosed.preimage he.continuous))
  intro p hp
  by_contra h
  apply hp
  have h₀ : f (orbitFunction (rationalPoints J.L.G) (J.point z) id p) = 0 := dite_eq_right h
  show w p * orbitFunction (rationalPoints J.L.G) (J.point z) f p = 0
  rw [hcomp, Function.comp_apply, h₀, mul_zero]

/-- The term of the inner face `j` in the translated orbital integral. -/
def innerShifted (j : Fin b) (x : rationalPoints Y.C.G) (φ : s.grade v d → ℂ) : ℂ :=
  (lieDiscriminantFactor F (J.point z) : ℂ) *
    ∫ p, J.innerWeight Q' z hz j x p *
      orbitFunction (rationalPoints J.L.G) (J.point z) (L.b.inflate L.range_eq φ) p ∂m.ν

/-- On a closed orbit, the translated orbital integral is the untranslated
one plus the terms of the inner faces. -/
theorem shifted_eq_value_add (hc : IsClosed (orbit (rationalPoints J.L.G) (J.point z)))
    (hS : J.Splits Q')
    (hL : ∀ g : rationalPoints J.L.G, J.faceWeight (rationalPoints.map J.l g) =
      arthurWeight volume (L.parabolics.vertex (Y.M.project t e Y.height T) g))
    (x : rationalPoints Y.C.G) (φ : s.grade v d → ℂ) :
    L.shifted z hz m x φ = L.value z hz m φ + ∑ j, L.innerShifted z hz m Q' j x φ := by
  have hw := fun j => L.integrable_test z m hc _ (J.locallyConstant_innerWeight Q' z hz j x) φ
  rw [shifted_eq, value_eq]
  unfold innerShifted
  rw [← Finset.mul_sum, ← mul_add, ← integral_finsetSum _ fun j _ => hw j,
    ← integral_add (L.integrable_test z m hc _ (L.locallyConstant_valueWeight z hz) φ)
      (integrable_finsetSum _ fun j _ => hw j)]
  congr 1
  congr 1
  funext p
  rw [L.weight_split z hz Q' hS hL x p, add_mul, Finset.sum_mul]

omit [FiniteDimensional ℝ V] in
/-- The inflation of a test on the grade is linear in the test. -/
theorem inflate_eq_sum [Fintype (s.grade v d)] [DecidableEq (s.grade v d)]
    (φ : s.grade v d → ℂ) (X : RationalLie.Space J.L.G) :
    L.b.inflate L.range_eq φ X = ∑ c, φ c * L.b.inflate L.range_eq (Pi.single c 1) X := by
  unfold Chart.Coordinates.inflate
  split_ifs with hx
  · simp [Pi.single_apply]
  · simp

/-- On a closed orbit, the orbital integral of the Levi is linear in the test. -/
theorem value_eq_sum [Fintype (s.grade v d)] [DecidableEq (s.grade v d)]
    (hc : IsClosed (orbit (rationalPoints J.L.G) (J.point z))) (φ : s.grade v d → ℂ) :
    L.value z hz m φ = ∑ c, φ c * L.value z hz m (Pi.single c 1) := by
  have hcomp : ∀ f : RationalLie.Space J.L.G → ℂ,
      orbitFunction (rationalPoints J.L.G) (J.point z) f =
        f ∘ orbitFunction (rationalPoints J.L.G) (J.point z) id := by
    intro f
    funext p
    induction p using Quotient.inductionOn with | h g => rfl
  have hp : ∀ p, orbitFunction (rationalPoints J.L.G) (J.point z) (L.b.inflate L.range_eq φ) p =
      ∑ c, φ c * orbitFunction (rationalPoints J.L.G) (J.point z)
        (L.b.inflate L.range_eq (Pi.single c 1)) p := by
    intro p
    have h₁ := congrFun (hcomp (L.b.inflate L.range_eq φ)) p
    have h₂ := fun c : s.grade v d => congrFun (hcomp (L.b.inflate L.range_eq (Pi.single c 1))) p
    simp only [Function.comp_apply] at h₁ h₂
    rw [h₁, L.inflate_eq_sum φ]
    simp only [h₂]
  have hi := fun c : s.grade v d =>
    L.integrable_test z m hc _ (L.locallyConstant_valueWeight z hz) (Pi.single c 1)
  rw [value_eq]
  simp only [value_eq]
  have he : ∀ p, (arthurWeight volume
        (L.parabolics.vertices (Y.M.project t e Y.height T) (J.centralizer z) hz p) : ℂ) *
      orbitFunction (rationalPoints J.L.G) (J.point z) (L.b.inflate L.range_eq φ) p =
      ∑ c, φ c * ((arthurWeight volume
        (L.parabolics.vertices (Y.M.project t e Y.height T) (J.centralizer z) hz p) : ℂ) *
          orbitFunction (rationalPoints J.L.G) (J.point z)
            (L.b.inflate L.range_eq (Pi.single c 1)) p) := by
    intro p
    rw [hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp only [he]
  rw [integral_finsetSum _ fun c _ => (hi c).const_mul (φ c), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul]
  ring

/-- The average over the compact open subgroup of `U` of the term of the
inner face `j`, the test varying with the translation. -/
def innerTerm (U : Y.At Z) (i : U.Inclusion U₀)
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ) (j : Fin b) : ℂ := by
  classical
  exact U.volume⁻¹ • (∫ x in (U.compact.K : Set (rationalPoints Y.C.G)),
    if hx : x ∈ U.compact.K then
      L.innerShifted z hz m Q' j x (ψ (J.heightVector x) (i.action d ⟨x, hx⟩))
    else 0 ∂(RationalLie.groupHaar Y.base.model))

/-- The top-term identity: on a closed orbit, the normalized integral of
§5.3(ii) is the orbital integral of the Levi at the averaged test plus the
averaged terms of the inner faces. -/
theorem integral_eq_value_add (hd : Finite (s.grade v d))
    (hc : IsClosed (orbit (rationalPoints J.L.G) (J.point z))) (hS : J.Splits Q')
    (hL : ∀ g : rationalPoints J.L.G, J.faceWeight (rationalPoints.map J.l g) =
      arthurWeight volume (L.parabolics.vertex (Y.M.project t e Y.height T) g))
    (U : Y.At Z) (i : U.Inclusion U₀)
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ) :
    L.integral z hz m U i ψ =
      L.value z hz m (J.meanTest U i ψ) + ∑ j, L.innerTerm z hz m Q' U i ψ j := by
  classical
  have := Fintype.ofFinite (s.grade v d)
  have hKm : MeasurableSet (U.compact.K : Set (rationalPoints Y.C.G)) :=
    U.compact.isOpen.measurableSet
  let f : s.grade v d → rationalPoints Y.C.G → ℂ := fun c x =>
    if hx : x ∈ U.compact.K then ψ (J.heightVector x) (i.action d ⟨x, hx⟩) c else 0
  let g : Fin b → rationalPoints Y.C.G → ℂ := fun j x =>
    if hx : x ∈ U.compact.K then
      L.innerShifted z hz m Q' j x (ψ (J.heightVector x) (i.action d ⟨x, hx⟩)) else 0
  have hf : ∀ c, IntegrableOn (f c) U.compact.K (RationalLie.groupHaar Y.base.model) := by
    intro c
    apply integrableOn_compact_of_locallyConstant U
    have he : (fun x : U.compact.K => f c x.val) =
        (fun a : t.flat e T × Equiv.Perm (t₀.grade v d) => ψ a.1 a.2 c) ∘ J.label U i d := by
      funext x
      exact dite_eq_left x.2
    rw [he]
    exact (J.locallyConstant_label U i d).comp _
  have hg : ∀ j, IntegrableOn (g j) U.compact.K (RationalLie.groupHaar Y.base.model) := by
    intro j
    apply integrableOn_compact_of_locallyConstant U
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have hn : ∀ᶠ y in nhds x, x.val⁻¹ * y.val ∈ Y.base.model.integralPoints := by
      have ho : IsOpen (Y.base.model.integralPoints : Set (rationalPoints Y.C.G)) :=
        Y.base.model.isOpen_integralPoints_localField
      have hcont : Continuous (fun y : U.compact.K => x.val⁻¹ * y.val) :=
        continuous_const.mul continuous_subtype_val
      exact hcont.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simp))
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (J.locallyConstant_label U i d) x, hn] with y hy hk
    simp only [g, dite_eq_left y.2, dite_eq_left x.2]
    change L.innerShifted z hz m Q' j y.val (ψ (J.label U i d y).1 (J.label U i d y).2) =
      L.innerShifted z hz m Q' j x.val (ψ (J.label U i d x).1 (J.label U i d x).2)
    rw [hy]
    unfold innerShifted
    rw [J.innerWeight_eq_of_mem Q' z hz j hk]
  have h₁ : L.integral z hz m U i ψ =
      U.volume⁻¹ • ∫ x in (U.compact.K : Set (rationalPoints Y.C.G)),
        (∑ c, f c x * L.value z hz m (Pi.single c 1) + ∑ j, g j x)
          ∂(RationalLie.groupHaar Y.base.model) := by
    unfold integral
    congr 1
    apply setIntegral_congr_fun hKm
    intro x hx
    have hx' : x ∈ U.compact.K := hx
    simp only [f, g, dite_eq_left hx']
    rw [L.shifted_eq_value_add z hz m Q' hc hS hL x, L.value_eq_sum z hz m hc (ψ _ _)]
  have hf' := fun c => (hf c).mul_const (L.value z hz m (Pi.single c 1))
  rw [h₁, integral_add (integrable_finsetSum _ fun c _ => hf' c)
      (integrable_finsetSum _ fun j _ => hg j),
    integral_finsetSum _ fun c _ => hf' c, integral_finsetSum _ fun j _ => hg j,
    smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · rw [L.value_eq_sum z hz m hc (J.meanTest U i ψ)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_mul_const, ← smul_mul_assoc]
    congr 1
    exact J.integral_mean U i d (fun H σ => ψ H σ c) (f c) (fun x => dite_eq_left x.2)

end Slice

end Inherited.Parabolic

end Langlands.Endoscopy.Weighted.Facet
