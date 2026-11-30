import Langlands.Geometry.Building.MultipliableRootBlockLie
import Langlands.GroupScheme.Rational.RootHeisenbergChartLie
import Langlands.GroupScheme.Rational.RootHeisenbergUnramifiedDescent

/-! # Chart point-to-Lie maps of multipliable roots

Let `a` be a relative root of `P` with `2a` a relative root, `U = U_a` its chosen root group and
`U₂ = U_{2a}`. A chart for `a` is a Heisenberg normal form of `U` with natural vector
coordinates on `U / U₂` and the weight coordinates of `U₂` used by `doubleRootPointLie`, in which
the cocycle is bilinear. Its point-to-Lie map `θV` sends `j(u)` to the image under `dj` of the tangent
vector with chart coordinates `(x(u), 0)`, `x(u)` the vector chart coordinate of `u`. This module
proves that `θV` is a point-to-Lie map of the quotient (`IsQuotientPointLie`) and that the Lie
lattice of the root model `𝒰_ψ` is `θV(U_ψ) + θW(U_ψ ∩ U_{2a}(F))` as soon as the integral points
of `𝒰_ψ` over the integers of `F^ur` are those of the model of adapted chart data.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.LocalGalois.Separable Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom] in
theorem rationalPoints_map_comp' {H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of F))}
    (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃) (x : rationalPoints H₁) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

/-- The weight coordinates of the chosen root group of `2a`, used by `doubleRootPointLie`. -/
abbrev doubleRootCoordinates (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i) :=
  P.rootGroupWeightCoordinates (P.doubleRelativeRoot α h2a)
    (P.hasNoHigherRoots_doubleRelativeRoot hP α h2a)

/-- **A chart of a multipliable root.** A Heisenberg normal form of the chosen root group of
`a`, natural vector coordinates on the quotient by the chosen root group of `2a`, and a cocycle
bilinear in these coordinates and the weight coordinates of the root group of `2a`. -/
structure MultipliableRootChart (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i) where
  /-- The Heisenberg normal form. -/
  N : HeisenbergNormalForm (P.rootQuotientDatum hP α h2a)
  /-- The dimension of the quotient. -/
  d : ℕ
  /-- Natural vector coordinates on the quotient. -/
  e : ∀ T : Over (Spec (CommRingCat.of F)),
    (T ⟶ (P.rootQuotientDatum hP α h2a).V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤))
  he : IsNaturalVectorCoordinates e
  hb : IsBilinearVectorPairing e (P.doubleRootCoordinates hP α h2a).2.1 N.cocycle

namespace MultipliableRootChart

variable {P} {hP : P.SatisfiesApartmentAxioms} {α : relativeRoots P.i}
  {h2a : 2 • α.1 ∈ relativeRoots P.i} (Ch : P.MultipliableRootChart hP α h2a)

/-- The tangent vector of the root group with chart coordinates `(v, c)`. -/
def lie (v : Fin Ch.d → F) (c : Fin (P.doubleRootCoordinates hP α h2a).1 → F) :
    GenericLie 𝒪[F] (P.rootGroupScheme α) :=
  HeisenbergNormalForm.lieOf Ch.he (P.doubleRootCoordinates hP α h2a).2.2.1 Ch.hb 𝒪[F] v c

/-- The vector chart coordinates of a rational point of the root group. -/
def vec (u : rationalPoints (P.rootGroupScheme α)) : Fin Ch.d → F :=
  HeisenbergNormalForm.ratVec Ch.he (P.doubleRootCoordinates hP α h2a).2.2.1 Ch.hb u

/-- The central chart coordinates of a rational point of the root group. -/
def center (u : rationalPoints (P.rootGroupScheme α)) :
    Fin (P.doubleRootCoordinates hP α h2a).1 → F :=
  HeisenbergNormalForm.ratCenter Ch.he (P.doubleRootCoordinates hP α h2a).2.2.1 Ch.hb u

/-- **The chart point-to-Lie map of the quotient.** -/
def quotientPointLie (g : rationalPoints G) : GenericLie 𝒪[F] G := by
  classical
  exact if h : ∃ u : rationalPoints (P.rootGroupScheme α),
      rationalPoints.map (P.rootGroupInclusion α) u = g then
    GenericLie.map 𝒪[F] (P.rootGroupInclusion α) (Ch.lie (Ch.vec h.choose) 0)
  else 0

theorem quotientPointLie_map (u : rationalPoints (P.rootGroupScheme α)) :
    Ch.quotientPointLie (rationalPoints.map (P.rootGroupInclusion α) u) =
      GenericLie.map 𝒪[F] (P.rootGroupInclusion α) (Ch.lie (Ch.vec u) 0) := by
  have h : ∃ u' : rationalPoints (P.rootGroupScheme α),
      rationalPoints.map (P.rootGroupInclusion α) u' =
        rationalPoints.map (P.rootGroupInclusion α) u := ⟨u, rfl⟩
  rw [quotientPointLie, dite_eq_left h,
    P.rationalPoints_map_rootGroupInclusion_injective α h.choose_spec]

theorem lieVec_lie (v : Fin Ch.d → F) (c : Fin (P.doubleRootCoordinates hP α h2a).1 → F) :
    HeisenbergNormalForm.lieVec Ch.he (P.doubleRootCoordinates hP α h2a).2.2.1 Ch.hb
      (Ch.lie v c) = v :=
  HeisenbergNormalForm.lieVec_lieOf Ch.he _ Ch.hb 𝒪[F] v c

theorem lieCenter_lie (v : Fin Ch.d → F) (c : Fin (P.doubleRootCoordinates hP α h2a).1 → F) :
    HeisenbergNormalForm.lieCenter Ch.he (P.doubleRootCoordinates hP α h2a).2.2.1 Ch.hb
      (Ch.lie v c) = c :=
  HeisenbergNormalForm.lieCenter_lieOf Ch.he _ Ch.hb 𝒪[F] v c

theorem lie_add (v v' : Fin Ch.d → F) (c c' : Fin (P.doubleRootCoordinates hP α h2a).1 → F) :
    Ch.lie (v + v') (c + c') = Ch.lie v c + Ch.lie v' c' :=
  HeisenbergNormalForm.lieOf_add Ch.he (P.doubleRootCoordinates hP α h2a).2.2.1 Ch.hb 𝒪[F]
    v v' c c'

/-- The tangent vector with vanishing chart coordinates. -/
theorem lie_zero : Ch.lie 0 0 = 0 := by
  have h := Ch.lie_add (0 : Fin Ch.d → F) 0 0 0
  rw [add_zero, add_zero] at h
  exact left_eq_add.mp h

theorem lie_eq_lie_iff {v v' : Fin Ch.d → F} {c c' : Fin (P.doubleRootCoordinates hP α h2a).1 → F} :
    Ch.lie v c = Ch.lie v' c' ↔ v = v' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨(Ch.lieVec_lie v c).symm.trans ((congrArg _ h).trans (Ch.lieVec_lie v' c')),
      (Ch.lieCenter_lie v c).symm.trans ((congrArg _ h).trans (Ch.lieCenter_lie v' c'))⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem lie_eq_zero_iff (v : Fin Ch.d → F) : Ch.lie v 0 = 0 ↔ v = 0 := by
  rw [← Ch.lie_zero, Ch.lie_eq_lie_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

theorem vec_mul (u u' : rationalPoints (P.rootGroupScheme α)) :
    Ch.vec (u * u') = Ch.vec u + Ch.vec u' :=
  HeisenbergNormalForm.ratVec_mul Ch.he (P.doubleRootCoordinates hP α h2a).2.2.1 Ch.hb u u'

/-- A rational point of the root group maps into `U_{2a}(F)` exactly when its vector chart
coordinates vanish. -/
theorem map_mem_double_iff (u : rationalPoints (P.rootGroupScheme α)) :
    rationalPoints.map (P.rootGroupInclusion α) u ∈ rootGroupPoints P.i (2 • α.1) ↔
      Ch.vec u = 0 := by
  rw [← P.rationalPoints_map_q_eq_one_iff hP α h2a u, rationalPoints.map_apply]
  exact (HeisenbergNormalForm.ratVec_eq_zero_iff Ch.he (P.doubleRootCoordinates hP α h2a).2.2.1
    Ch.hb u).symm

theorem inclusion_comp : Ch.N.inclusion ≫ P.rootGroupInclusion α =
    P.rootGroupInclusion (P.doubleRelativeRoot α h2a) := by
  apply Grp.hom_ext
  exact Ch.N.inclusion_comp_hom

/-- The differential of the root group of `2a` factors through the inclusion of the normal
form. -/
theorem map_doubleRoot (Z : GenericLie 𝒪[F] (P.rootGroupScheme (P.doubleRelativeRoot α h2a))) :
    GenericLie.map 𝒪[F] (P.rootGroupInclusion (P.doubleRelativeRoot α h2a)) Z =
      GenericLie.map 𝒪[F] (P.rootGroupInclusion α) (GenericLie.map 𝒪[F] Ch.N.inclusion Z) := by
  rw [← GenericLie.map_comp, Ch.inclusion_comp]

/-- The point-to-Lie vector of a point of the root group of `2a`, carried into the root group of
`a`, has chart coordinates `(0, w)`. -/
theorem map_inclusion_rootGroupPointLie
    (w : rationalPoints (P.rootGroupScheme (P.doubleRelativeRoot α h2a))) :
    GenericLie.map 𝒪[F] Ch.N.inclusion (P.rootGroupPointLie (P.doubleRelativeRoot α h2a)
        (P.hasNoHigherRoots_doubleRelativeRoot hP α h2a) (Additive.ofMul w)) =
      Ch.lie 0 (RelativeRoot.rationalCoordinateVector (P.doubleRootCoordinates hP α h2a).2.1 w) := by
  apply HeisenbergNormalForm.lie_ext Ch.he (P.doubleRootCoordinates hP α h2a).2.2.1 Ch.hb
  · exact (HeisenbergNormalForm.lieVec_map_inclusion Ch.he _ Ch.hb _).trans
      (Ch.lieVec_lie 0 _).symm
  · refine (HeisenbergNormalForm.lieCenter_map_inclusion Ch.he _ Ch.hb _).trans ?_
    refine Eq.trans ?_ (Ch.lieCenter_lie 0 _).symm
    exact vectorLieCoordinates_vectorPointLieEquiv_rationalAffinePointsEquiv
      (P.doubleRootCoordinates hP α h2a).2.2.1 w

theorem map_inclusion (w : rationalPoints (P.rootGroupScheme (P.doubleRelativeRoot α h2a))) :
    rationalPoints.map (P.rootGroupInclusion α) (rationalPoints.map Ch.N.inclusion w) =
      rationalPoints.map (P.rootGroupInclusion (P.doubleRelativeRoot α h2a)) w :=
  (rationalPoints_map_comp' _ _ w).symm.trans
    (congrArg (fun f => rationalPoints.map f w) Ch.inclusion_comp)

/-- `θW` in chart coordinates. -/
theorem doubleRootPointLie_map_inclusion
    (w : rationalPoints (P.rootGroupScheme (P.doubleRelativeRoot α h2a))) :
    P.doubleRootPointLie hP α h2a (rationalPoints.map (P.rootGroupInclusion α)
        (rationalPoints.map Ch.N.inclusion w)) =
      GenericLie.map 𝒪[F] (P.rootGroupInclusion α)
        (Ch.lie 0 (RelativeRoot.rationalCoordinateVector
          (P.doubleRootCoordinates hP α h2a).2.1 w)) := by
  rw [Ch.map_inclusion]
  change P.rootPointLie (P.doubleRelativeRoot α h2a) (P.hasNoHigherRoots_doubleRelativeRoot hP α h2a)
    (rationalPoints.map (P.rootGroupInclusion (P.doubleRelativeRoot α h2a)) w) = _
  rw [P.rootPointLie_map, Ch.map_doubleRoot, Ch.map_inclusion_rootGroupPointLie]

/-- **The chart point-to-Lie map is a point-to-Lie map of the quotient.** -/
theorem isQuotientPointLie : P.IsQuotientPointLie hP α h2a Ch.quotientPointLie where
  map_mul := by
    intro g h hg hh
    obtain ⟨u, rfl⟩ := (P.mem_rootGroupPoints_iff_exists α g).1 hg
    obtain ⟨u', rfl⟩ := (P.mem_rootGroupPoints_iff_exists α h).1 hh
    rw [← map_mul, Ch.quotientPointLie_map, Ch.quotientPointLie_map, Ch.quotientPointLie_map,
      ← map_add, Ch.vec_mul]
    congr 1
    have h := Ch.lie_add (Ch.vec u) (Ch.vec u') 0 0
    rwa [add_zero] at h
  eq_zero_iff := by
    intro g hg
    obtain ⟨u, rfl⟩ := (P.mem_rootGroupPoints_iff_exists α g).1 hg
    rw [Ch.quotientPointLie_map, Ch.map_mem_double_iff, ← Ch.lie_eq_zero_iff]
    constructor
    · intro h
      exact P.genericLie_map_rootGroupInclusion_injective α (h.trans (map_zero _).symm)
    · intro h
      rw [h, map_zero]
  disjoint := by
    intro g w hg hw hsum
    obtain ⟨u, rfl⟩ := (P.mem_rootGroupPoints_iff_exists α g).1 hg
    obtain ⟨w', rfl⟩ := (P.mem_rootGroupPoints_iff_exists (P.doubleRelativeRoot α h2a) w).1 hw
    rw [← Ch.map_inclusion, Ch.doubleRootPointLie_map_inclusion] at hsum ⊢
    rw [Ch.quotientPointLie_map, ← map_add, ← Ch.lie_add, zero_add, add_zero] at hsum
    have h0 := P.genericLie_map_rootGroupInclusion_injective α (hsum.trans (map_zero _).symm)
    rw [← Ch.lie_zero, Ch.lie_eq_lie_iff] at h0
    rw [h0.2, Ch.lie_zero, map_zero]

theorem center_inclusion (w : rationalPoints (P.rootGroupScheme (P.doubleRelativeRoot α h2a))) :
    Ch.center (rationalPoints.map Ch.N.inclusion w) =
      RelativeRoot.rationalCoordinateVector (P.doubleRootCoordinates hP α h2a).2.1 w :=
  HeisenbergNormalForm.ratCenter_inclusion Ch.he _ Ch.hb w

/-- Rational points of the root group mapping into `U_{2a}(F)` come from the root group of
`2a` through the inclusion of the normal form. -/
theorem exists_eq_inclusion {u : rationalPoints (P.rootGroupScheme α)}
    (hu : rationalPoints.map (P.rootGroupInclusion α) u ∈ rootGroupPoints P.i (2 • α.1)) :
    ∃ w : rationalPoints (P.rootGroupScheme (P.doubleRelativeRoot α h2a)),
      u = rationalPoints.map Ch.N.inclusion w := by
  obtain ⟨w, hw⟩ := (P.mem_rootGroupPoints_iff_exists (P.doubleRelativeRoot α h2a) _).1 hu
  exact ⟨w, (P.rationalPoints_map_rootGroupInclusion_injective α
    ((Ch.map_inclusion w).trans hw)).symm⟩

end MultipliableRootChart

section Reduction

local instance chartLieIntegerAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance chartLieIntegerTower :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

variable {P} (hU : AffineRootGroupModelStatement.{u}) {hP : P.SatisfiesApartmentAxioms}
  (ψ : P.affineRoots) {h2a : 2 • (P.affineRootDerivative ψ).1 ∈ relativeRoots P.i}
  (Ch : P.MultipliableRootChart hP (P.affineRootDerivative ψ) h2a)

set_option maxHeartbeats 1600000 in
/-- **The Lie lattice of a multipliable root model from adapted chart data.** If the integral
points of the root model `𝒰_ψ` over the integers of `F^ur` are those of the model of adapted
chart data `D` for a chart of the derivative `a` of `ψ`, the Lie lattice of `𝒰_ψ` is
`θV(U_ψ) + θW(U_ψ ∩ U_{2a}(F))` for the chart point-to-Lie map `θV`. -/
theorem affineRootModelLie_iff_of_integralPoints_eq
    (D : Ch.N.AdaptedChart Ch.e (P.doubleRootCoordinates hP _ h2a).2.1 (fixedFieldIntegers F)
      (inertiaFixedField F))
    (hpts : (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints =
      (D.model Ch.he (P.doubleRootCoordinates hP _ h2a).2.2.1 Ch.hb).integralPoints)
    (X : GenericLie 𝒪[F] G) :
    X ∈ P.affineRootModelLie hU hP ψ ↔
      ∃ g ∈ P.affineRootGroup (P.affineRootDerivative ψ) ψ.1,
        ∃ w ∈ P.affineRootGroup (P.affineRootDerivative ψ) ψ.1,
          w ∈ rootGroupPoints P.i (2 • (P.affineRootDerivative ψ).1) ∧
            Ch.quotientPointLie g + P.doubleRootPointLie hP _ h2a w = X := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have : LocallyOfFiniteType (P.rootGroupScheme (P.affineRootDerivative ψ)).X.hom :=
    (P.rootGroupInclusion_isClosedSubgroup _).locallyOfFiniteType
  have hint := IntegralModel.unramifiedIntegerRange_intersection (F := F)
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  have hM := P.affineRootModel_isSmooth hU hP ψ
  have hpts' : ((P.affineRootModel hU hP ψ).baseChange (fixedFieldIntegers F)
      (inertiaFixedField F)).integralPoints =
      (D.model Ch.he (P.doubleRootCoordinates hP _ h2a).2.2.1 Ch.hb).integralPoints := hpts
  have hpoints := P.affineRootModel_integralPoints hU hP ψ
  constructor
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨a, b, ha, hb'⟩ := (HeisenbergNormalForm.mem_lieLattice_iff_lieVec Ch.he
      (P.doubleRootCoordinates hP _ h2a).2.2.1 Ch.hb (fixedFieldIntegers F) (inertiaFixedField F)
      hint hext (P.affineRootModel hU hP ψ) hM D hpts' Y).1 hY
    obtain ⟨u, hu, hux⟩ := HeisenbergNormalForm.exists_mem_integralPoints_ratVec_eq Ch.he
      (P.doubleRootCoordinates hP _ h2a).2.2.1 Ch.hb (P.affineRootModel hU hP ψ) D hpts _ a ha
    obtain ⟨w0, hw0v, hw0c⟩ := HeisenbergNormalForm.exists_ratVec_ratCenter Ch.he
      (P.doubleRootCoordinates hP _ h2a).2.2.1 Ch.hb (0 : Fin Ch.d → F)
      (HeisenbergNormalForm.lieCenter Ch.he (P.doubleRootCoordinates hP _ h2a).2.2.1 Ch.hb Y)
    have hw0 : w0 ∈ (P.affineRootModel hU hP ψ).integralPoints :=
      (HeisenbergNormalForm.mem_integralPoints_iff_ratCenter_of_ratVec_eq_zero Ch.he
        (P.doubleRootCoordinates hP _ h2a).2.2.1 Ch.hb (fixedFieldIntegers F)
        (inertiaFixedField F) hint (P.affineRootModel hU hP ψ) D hpts' w0 hw0v).2
          ⟨b, by rw [hw0c]; exact hb'⟩
    have hw0q := (Ch.map_mem_double_iff w0).2 hw0v
    obtain ⟨w', rfl⟩ := Ch.exists_eq_inclusion hw0q
    refine ⟨_, by rw [← hpoints]; exact ⟨u, hu, rfl⟩, _, by rw [← hpoints]; exact ⟨_, hw0, rfl⟩,
      hw0q, ?_⟩
    rw [Ch.quotientPointLie_map, Ch.doubleRootPointLie_map_inclusion, ← map_add, ← Ch.lie_add,
      add_zero, zero_add]
    congr 1
    have hc : RelativeRoot.rationalCoordinateVector
        (P.doubleRootCoordinates hP _ h2a).2.1 w' =
        HeisenbergNormalForm.lieCenter Ch.he (P.doubleRootCoordinates hP _ h2a).2.2.1 Ch.hb Y :=
      (Ch.center_inclusion w').symm.trans hw0c
    change Ch.lie (HeisenbergNormalForm.ratVec Ch.he _ Ch.hb u) _ = Y
    rw [hux, hc]
    exact HeisenbergNormalForm.lieOf_lieVec_lieCenter Ch.he _ Ch.hb Y
  · rintro ⟨g, hg, w, hw, hw2, rfl⟩
    rw [← hpoints] at hg hw
    obtain ⟨u, hu, rfl⟩ := hg
    obtain ⟨w0, hw0, rfl⟩ := hw
    have hw0v := (Ch.map_mem_double_iff w0).1 hw2
    obtain ⟨w', rfl⟩ := Ch.exists_eq_inclusion hw2
    obtain ⟨a, b0, ha, -⟩ := (HeisenbergNormalForm.mem_integralPoints_iff_ratVec Ch.he
      (P.doubleRootCoordinates hP _ h2a).2.2.1 Ch.hb (fixedFieldIntegers F) (inertiaFixedField F)
      hint (P.affineRootModel hU hP ψ) D hpts' u).1 hu
    obtain ⟨b, hb'⟩ := (HeisenbergNormalForm.mem_integralPoints_iff_ratCenter_of_ratVec_eq_zero
      Ch.he (P.doubleRootCoordinates hP _ h2a).2.2.1 Ch.hb (fixedFieldIntegers F)
      (inertiaFixedField F) hint (P.affineRootModel hU hP ψ) D hpts' _ hw0v).1 hw0
    refine ⟨Ch.lie (Ch.vec u) (Ch.center (rationalPoints.map Ch.N.inclusion w')),
      (HeisenbergNormalForm.mem_lieLattice_iff_lieVec Ch.he
        (P.doubleRootCoordinates hP _ h2a).2.2.1 Ch.hb (fixedFieldIntegers F)
        (inertiaFixedField F) hint hext (P.affineRootModel hU hP ψ) hM D hpts' _).2
          ⟨a, b, ?_, ?_⟩, ?_⟩
    · rw [Ch.lieVec_lie]
      exact ha
    · rw [Ch.lieCenter_lie]
      exact hb'
    · rw [Ch.quotientPointLie_map, Ch.doubleRootPointLie_map_inclusion, ← map_add, ← Ch.lie_add,
        add_zero, zero_add, Ch.center_inclusion]

variable (P) in
/-- **Charts with adapted integral points.** A chart of the multipliable root `a` such that,
for every affine root `ψ` with derivative `a`, the integral points of the root model `𝒰_ψ`
over the integers of `F^ur` are those of the model of adapted chart data for the chart. -/
def HasAdaptedIntegralPoints {α : relativeRoots P.i} {h2a : 2 • α.1 ∈ relativeRoots P.i}
    (Ch : P.MultipliableRootChart hP α h2a) : Prop :=
  ∀ (ψ : P.affineRoots) (h : P.affineRootDerivative ψ = α),
    ∃ D : Ch.N.AdaptedChart Ch.e (P.doubleRootCoordinates hP α h2a).2.1 (fixedFieldIntegers F)
        (inertiaFixedField F),
      (h ▸ P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints =
        (D.model Ch.he (P.doubleRootCoordinates hP α h2a).2.2.1 Ch.hb).integralPoints

variable (P) in
/-- A chart with adapted integral points gives the Lie lattices of all multipliable root models
of its root. -/
theorem multipliableRootModelLieImage_of_hasAdaptedIntegralPoints {α : relativeRoots P.i}
    {h2a : 2 • α.1 ∈ relativeRoots P.i} (Ch : P.MultipliableRootChart hP α h2a)
    (hCh : P.HasAdaptedIntegralPoints hU Ch) :
    P.MultipliableRootModelLieImage hU hP α h2a Ch.quotientPointLie := by
  intro ψ hψ X
  have h := (P.eq_affineRootDerivative ψ hψ).symm
  obtain ⟨D, hD⟩ := hCh ψ h
  subst h
  exact affineRootModelLie_iff_of_integralPoints_eq hU ψ Ch D hD X

end Reduction

end ParahoricBuildingData

/-- **Existence of charts with adapted integral points** for every multipliable relative root
of every `P` satisfying the apartment axioms. This is an internal intermediate statement;
compare the integral models of the root groups of multipliable roots in KP §C.4 and §C.5. -/
def MultipliableRootAdaptedChartStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hU : AffineRootGroupModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i),
    ∃ Ch : P.MultipliableRootChart hP α h2a, P.HasAdaptedIntegralPoints hU Ch

/-- The Lie lattices of the multipliable root models from charts with adapted integral
points. -/
theorem multipliableRootModelLieImageStatement_of_adaptedChart
    (h : MultipliableRootAdaptedChartStatement.{u}) : MultipliableRootModelLieImageStatement.{u} := by
  intro F _ _ _ _ G _ P hU hP α h2a
  obtain ⟨Ch, hCh⟩ := h F G P hU hP α h2a
  exact ⟨Ch.quotientPointLie, Ch.isQuotientPointLie,
    P.multipliableRootModelLieImage_of_hasAdaptedIntegralPoints hU Ch hCh⟩

/-- **The multipliable root-block isomorphism from charts with adapted integral points.** -/
theorem multipliableRootBlockIsomorphism_of_adaptedChart
    (hfix : UnramifiedRootFiberOneStabilizerStatement.{u})
    (h : MultipliableRootAdaptedChartStatement.{u}) :
    MultipliableRootBlockIsomorphismStatement.{u} :=
  multipliableRootBlockIsomorphism_of_rootModelLie hfix
    (multipliableRootModelLieImageStatement_of_adaptedChart h)

end Langlands.Geometry.Building
